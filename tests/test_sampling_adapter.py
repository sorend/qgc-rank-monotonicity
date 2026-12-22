"""Recovery, tamper and scientific-guard tests for the ``sampling`` adapter on the real coordinator.

``sampling-fixture`` (capped) runs without a gate; the real research kind runs under a *fabricated* gate
(plumbing only).  Fault injection monkeypatches code or a child process.
"""
import json
import signal
import sqlite3

import pytest

from fuzzy_closeness import adapters, pilot, runner, sampling as S
from test_adapters import all_units, write_gate
from test_enumeration_adapter import child, failed_reasons, rewrite, unit_row
from test_runner_adapters import attempts_over_one, canon, pause_after, spawn, wait_for, write_config

P2 = {'quantifier': {'family': 'power', 'p': '2'}, 'discount': {'family': 'harmonic'}}
HALF = {'quantifier': {'family': 'power', 'p': '1/2'}, 'discount': {'family': 'exponential', 'delta': '1/2'}}
P1 = {'quantifier': {'family': 'power', 'p': '1'}, 'discount': {'family': 'harmonic'}}
STEP = {'quantifier': {'family': 'step', 'threshold': '1/2'}, 'discount': {'family': 'harmonic'}}
RAMP = {'quantifier': {'family': 'ramp', 'threshold': '3/10'}, 'discount': {'family': 'harmonic'}}

SAMPLE = {'master_seed': 3, 'settings': [P2, HALF], 'batch_size': 2, 'designs': [
    {'model': 'er_directed', 'n': [5, 6], 'params': {'p': ['1/4']}, 'graphs': 3},
    {'model': 'ba', 'n': [6], 'params': {'m': [2]}, 'policies': ['reciprocal', 'undirected'], 'graphs': 2}]}
SAMPLE_UNITS = 12  # six batches, two settings
BEYOND = {'master_seed': 3, 'settings': [P2, HALF, P1, STEP, RAMP], 'batch_size': 3, 'designs': [
    {'model': 'er_directed', 'n': [8, 14], 'params': {'p': ['1/5']}, 'graphs': 3},
    {'model': 'rgg', 'n': [10], 'params': {'radius': ['1/3']}, 'policies': ['random_orientation', 'undirected'],
     'graphs': 3}]}
BEYOND_UNITS = 20  # four batches, five settings

KILL_AT = ('real = a.SamplingAdapter.run_unit\ncalls = [0]\n'
           'def run_unit(self, unit, hooks):\n    out = real(self, unit, hooks)\n    calls[0] += 1\n'
           '    if calls[0] == {k}:\n        os.kill(os.getpid(), signal.SIGKILL)\n    return out\n'
           'a.SamplingAdapter.run_unit = run_unit\n')


@pytest.fixture(scope='module')
def baseline(tmp_path_factory):
    path = runner.create_run(tmp_path_factory.mktemp('sample-baseline'), 'base', 'sampling-fixture', SAMPLE)
    runner.execute(path)
    assert runner.status(path)['counts'] == {'done': SAMPLE_UNITS} or runner.status(path)['produced'] == SAMPLE_UNITS
    return canon(path)


def finished(tmp_path, name, cfg=SAMPLE, kind='sampling-fixture'):
    path = runner.create_run(tmp_path, name, kind, cfg)
    runner.execute(path)
    assert runner.validate(path)['passed']
    return path


# --- registration, plan, inputs -----------------------------------------------------------------------------

def test_fixture_caps_and_research_admission(tmp_path, monkeypatch):
    for change in ({'settings': [P2, HALF, P1, STEP, RAMP]}, {'max_witnesses': 6}, {'designs': [
            {'model': 'er_directed', 'n': [13], 'params': {'p': ['1/4']}, 'graphs': 1}]}, {'designs': [
            {'model': 'er_directed', 'n': [5], 'params': {'p': ['1/4']}, 'graphs': 21}]}):
        with pytest.raises(ValueError, match='cap|witness'):
            runner.create_run(tmp_path / 'runs', 'cap', 'sampling-fixture', {**SAMPLE, **change})
    assert not (tmp_path / 'runs').exists()
    monkeypatch.setattr(adapters, 'GATE_DIR', tmp_path / 'no-gate')
    with pytest.raises(runner.AdmissionRefused):
        runner.create_run(tmp_path / 'runs', 'real', 'sampling', SAMPLE)


def test_plan_is_frozen_deterministic_and_units_are_order_independent(tmp_path):
    a, b = adapters.SamplingFixture(), adapters.SamplingFixture()
    plan = a.describe(SAMPLE)
    assert plan.total == SAMPLE_UNITS and plan.initial_rng is None and plan.allow_unresolved
    assert b.describe(plan.config).as_dict() == plan.as_dict()
    units = all_units(a, plan)
    assert [u.key for u in units] == [u.key for u in all_units(b, plan)] and len({u.key for u in units}) == SAMPLE_UNITS
    batches = len(a._batches)
    backwards = {pos: a._batch_bytes(pos) for pos in reversed(range(batches))}
    for pos in range(batches):  # persisted bytes of every batch do not depend on the order batches are generated
        assert backwards[pos] == units[pos * 2].inputs[0].data == units[pos * 2 + 1].inputs[0].data
    with pytest.raises(RuntimeError, match='not bound'):
        adapters.SamplingFixture().produce({'pos': 0}, None)
    other = all_units(adapters.SamplingFixture(), adapters.SamplingFixture().describe({**SAMPLE, 'master_seed': 4}))
    assert [u.inputs[0].data for u in other] != [u.inputs[0].data for u in units]


def test_every_graph_is_persisted_with_its_seed_and_parameters_before_any_evaluation(tmp_path):
    path = finished(tmp_path, 'persisted')
    with runner.connection(path / 'state.sqlite', True) as db:
        refs = {json.loads(r[0])[0]['sha256'] for r in db.execute('select inputs from units')}
    assert len(refs) == 6
    seen = 0
    for sha in refs:
        batch = S.batch_payload((path / 'inputs' / f'{sha}.json').read_bytes())
        for entry in batch['graphs']:
            assert entry['seed'] == pilot.derive_seed(3, pilot.canonical_json(entry['spec']))
            assert entry['graph'] == S.generate(entry['spec'], 3)[0] and entry['spec']['generator'] == S.GENERATOR
            seen += 1
    assert seen == S.count_specs(adapters.SamplingFixture().describe(SAMPLE).config)


def test_fixture_run_completes_validates_and_keeps_per_graph_results(tmp_path):
    path = runner.create_run(tmp_path, 'full', 'sampling-fixture', SAMPLE)
    runner.execute(path)
    report = runner.validate(path, write_report=True)
    notes = report['adapter_validation']['notes']
    assert report['passed'] and notes['units_reevaluated'] == SAMPLE_UNITS and notes['batches_regenerated'] == 6
    assert notes['graphs'] == 10 and runner.status(path)['state'] == 'complete'
    with runner.connection(path / 'state.sqlite', True) as db:
        results = [json.loads(r[0]) for r in db.execute('select result from units')]
    assert sum(r['graphs'] for r in results) == 10 * 2 and all(len(r['graph_results']) == r['graphs'] for r in results)
    kinds = {g['result']['class'] if 'class' in g['result'] else 'directed' for r in results for g in r['graph_results']}
    assert kinds == {'directed', 'undirected_sample'}


# --- baseline vs restart --------------------------------------------------------------------------------------

def test_sigkill_after_committed_units_resume_equals_uninterrupted(tmp_path, baseline):
    path = runner.create_run(tmp_path, 'killed', 'sampling-fixture', SAMPLE)
    child(path, KILL_AT.format(k=5), expect=-signal.SIGKILL)
    assert runner.status(path)['state'] == 'stale/unknown'
    runner.execute(path)
    assert canon(path) == baseline and attempts_over_one(path) <= 1
    assert runner.validate(path)['passed']


def test_pause_and_resume_at_unit_boundary_equals_uninterrupted(tmp_path, monkeypatch, baseline):
    path = runner.create_run(tmp_path, 'paused', 'sampling-fixture', SAMPLE)
    with monkeypatch.context() as m:
        pause_after(m, path, 5, adapters.SamplingAdapter)
        runner.execute(path)
    assert runner.status(path)['state'] == 'paused'
    runner.execute(path)
    assert canon(path) == baseline and attempts_over_one(path) == 0


def test_a_real_cli_process_killed_mid_run_resumes_to_the_uninterrupted_result(tmp_path, baseline):
    cfg = write_config(tmp_path, SAMPLE)
    root = tmp_path / 'runs'
    proc = spawn(root, 'start', '--run-id', 'cli', '--kind', 'sampling-fixture', '--config', cfg, '--unit-delay', '.08')
    path = root / 'cli'
    try:
        wait_for(path, lambda s: s['counts'].get('done', 0) >= 4 and s['counts'].get('running') == 1)
        proc.kill()
        proc.wait(timeout=5)
        runner.execute(path)
        assert canon(path) == baseline and attempts_over_one(path) <= 1
        assert runner.validate(path, write_report=True)['passed']
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


@pytest.mark.parametrize('patch', [
    "real = r.os.link\ncalls = [0]\n"
    "def link(src, dst, *x, **k):\n    if '/inputs/' in str(dst):\n        calls[0] += 1\n"
    "        if calls[0] == 3: os._exit(99)\n    return real(src, dst, *x, **k)\nr.os.link = link\n",
    "real = r.sync_directory\ncalls = [0]\n"
    "def sd(p):\n    real(p)\n    if str(p).endswith('/inputs'):\n        calls[0] += 1\n"
    "        if calls[0] == 5: os._exit(99)\nr.sync_directory = sd\n",  # two settings per batch: two syncs each
], ids=['before-rename', 'renamed-before-commit'])
def test_kill_during_batch_publication_never_evaluates_without_a_durable_batch(tmp_path, baseline, patch):
    path = runner.create_run(tmp_path, 'graph', 'sampling-fixture', SAMPLE)
    child(path, patch)
    assert runner.status(path)['state'] == 'stale/unknown'
    runner.inspect(path)
    with runner.connection(path / 'state.sqlite', True) as db:
        done, produced = (db.execute(f'select count(*) from units{w}').fetchone()[0]
                          for w in (" where state='done'", ''))
        starts = db.execute("select count(*) from events where kind='unit-start'").fetchone()[0]
    assert done == produced == starts == 4 and attempts_over_one(path) == 0  # nothing of the third batch ran
    runner.execute(path)
    assert canon(path) == baseline and not [p for p in (path / 'inputs').iterdir() if p.name.startswith('.')]
    assert runner.validate(path)['passed']


@pytest.mark.parametrize('patch', [
    "real = r.publish\ncalls = [0]\n"
    "def publish(path, data, limit=None):\n    real(path, data, limit)\n"
    "    if str(path).endswith('.result.json'):\n        calls[0] += 1\n        if calls[0] == 3: os._exit(99)\n"
    "r.publish = publish\n",
    "orig = r.connection\n"
    "def connection(path, readonly=False):\n    db = orig(path, readonly)\n"
    "    if not readonly: db.execute('pragma cache_size=2')\n    return db\n"
    "r.connection = connection\nreal = r.event\ncalls = [0]\n"
    "def event(db, kind, detail=''):\n    real(db, kind, detail)\n"
    "    if kind == 'unit-done':\n        calls[0] += 1\n        if calls[0] == 3: os._exit(99)\n"
    "r.event = event\n",
], ids=['after-artifact-before-commit', 'inside-result-transaction'])
def test_kill_during_result_commit_loses_and_duplicates_nothing(tmp_path, baseline, patch):
    path = runner.create_run(tmp_path, 'commit', 'sampling-fixture', SAMPLE)
    child(path, patch)
    if 'cache_size' in patch:
        with pytest.raises(sqlite3.OperationalError, match='readonly'):
            with runner.connection(path / 'state.sqlite', True) as db:
                db.execute('select count(*) from units').fetchone()
    runner.execute(path)
    assert canon(path) == baseline and attempts_over_one(path) == 1
    assert runner.validate(path)['passed']


def test_producer_crash_neither_skips_nor_duplicates_batches(tmp_path, baseline):
    path = runner.create_run(tmp_path, 'prod', 'sampling-fixture', SAMPLE)
    child(path, ("real = r.event\ncalls = [0]\n"
                 "def event(db, kind, detail=''):\n    real(db, kind, detail)\n"
                 "    if kind == 'produce':\n        calls[0] += 1\n        if calls[0] == 3: os._exit(99)\n"
                 "r.event = event\n"))
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute('select count(*) from units').fetchone()[0] == 4
    runner.execute(path)
    assert canon(path) == baseline and runner.validate(path)['passed']


# --- tamper detection -----------------------------------------------------------------------------------------------

def test_a_corrupt_missing_or_swapped_batch_is_refused_without_state_change(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'inputs', 'sampling-fixture', SAMPLE)
    with monkeypatch.context() as m:
        pause_after(m, path, 3, adapters.SamplingAdapter)
        runner.execute(path)
    files = sorted((path / 'inputs').iterdir())
    original = files[0].read_bytes()
    before = (path / 'state.sqlite').read_bytes()
    for mutate in (lambda f: f.write_bytes(original.replace(b'"n":5', b'"n":9', 1)), lambda f: f.write_bytes(b''),
                   lambda f: f.unlink(), lambda f: f.write_bytes(files[1].read_bytes())):
        mutate(files[0])
        with pytest.raises(RuntimeError):
            runner.execute(path)
        assert (path / 'state.sqlite').read_bytes() == before
        files[0].write_bytes(original)
    runner.execute(path)
    assert runner.validate(path)['passed']


def test_a_coherently_rewritten_result_is_caught_by_recomputation(tmp_path):
    path = finished(tmp_path, 'forged')

    def mutate(result):
        tally = result['graph_results'][0]['result']['diagnostics']['reversal']
        tally['true'] += 1
        tally['false'] -= 1
    rewrite(path, 3, mutate)
    runner.inspect(path)
    report = runner.validate(path)
    assert not report['passed'] and any('independent re-evaluation' in e for e in report['errors'])
    assert not runner.validate(path, write_report=True)['passed']
    assert runner.status(path)['state'] == 'finished-unvalidated'


def test_a_coherently_substituted_batch_is_caught_because_it_is_regenerated_from_its_specs(tmp_path):
    """A forger replaces a persisted batch (and every reference) by another valid batch and re-evaluates it."""
    import hashlib
    path = finished(tmp_path, 'swap')
    seq, payload = unit_row(path, "json_extract(payload,'$.batch_index')=2 and json_extract(payload,'$.setting.id')='Q=power:2;g=harmonic'")
    cfg = adapters.SamplingFixture().describe(SAMPLE).config
    specs = list(S.iter_batches(cfg))[2]
    forged = S.build_batch(specs, 4)  # same specs, another master seed: a different, perfectly valid batch
    sha = hashlib.sha256(forged).hexdigest()
    (path / 'inputs' / f'{sha}.json').write_bytes(forged)
    result = S.evaluate_batch(S.batch_payload(forged), payload['setting'], max_witnesses=cfg['max_witnesses'])
    with runner.connection(path / 'state.sqlite') as db:
        row = db.execute('select inputs,payload from units where seq=?', (seq,)).fetchone()
        refs = json.loads(row['inputs'])
        refs[0].update(sha256=sha, size=len(forged), path=f'inputs/{sha}.json')
        new_payload = {**json.loads(row['payload']), 'batch_key': sha}
        with db:
            db.execute('update units set inputs=?, payload=?, payload_sha256=? where seq=?',
                       (runner.canonical(refs), runner.canonical(new_payload),
                        hashlib.sha256(runner.canonical(new_payload).encode()).hexdigest(), seq))
    rewrite(path, seq, lambda r: r.clear() or r.update(result))
    report = runner.validate(path)
    assert not report['passed']


# --- scientific guards ----------------------------------------------------------------------------------------------

def test_a_theorem_violation_fails_the_unit_and_the_run_loudly(tmp_path, monkeypatch):
    real = pilot._theorem_check
    monkeypatch.setattr(pilot, '_theorem_check', lambda r, d, w: {
        **real(r, d, w), 'status': 'VIOLATION', 'rank_axiom_failures': 1, 'gain_dominance_failures': 0})
    path = runner.create_run(tmp_path, 'viol', 'sampling-fixture', {**SAMPLE, 'settings': [P1]})
    with pytest.warns(pilot.TheoremViolationWarning):
        runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'finished-unvalidated' and status['outcomes']['failed'] > 0
    assert any('THEOREM VIOLATION' in r for r in failed_reasons(path))
    report = runner.validate(path)
    assert not report['passed'] and report['adapter_validation']['notes']['theorem_violations'] > 0
    assert not runner.validate(path, write_report=True)['passed']


def test_unresolved_units_are_counted_and_allowed(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'unres', 'sampling-fixture', {**SAMPLE, 'settings': [
        {'quantifier': {'family': 'power', 'p': '1/10'}, 'discount': {'family': 'exponential', 'delta': '3/4'}}],
        'designs': [{'model': 'er_directed', 'n': [10, 12], 'params': {'p': ['1/4']}, 'graphs': 4}]})
    runner.execute(path)
    outcomes = runner.status(path)['outcomes']
    assert outcomes['failed'] == 0 and outcomes['done'] + outcomes['unresolved'] == 4
    report = runner.validate(path, write_report=True)
    assert report['passed'] and report['coverage']['unresolved'] == outcomes['unresolved']


# --- research registration ---------------------------------------------------------------------------------------------

def test_real_sampling_registration_runs_pauses_kills_and_validates(tmp_path, monkeypatch):
    gate = tmp_path / 'gate'
    monkeypatch.setattr(adapters, 'GATE_DIR', gate)
    with pytest.raises(runner.AdmissionRefused):
        runner.create_run(tmp_path / 'runs', 'real', 'sampling', BEYOND)
    with pytest.raises(ValueError, match='cap'):
        runner.create_run(tmp_path / 'runs', 'real', 'sampling-fixture', BEYOND)
    write_gate(gate, adapters.resolve('sampling'))
    a = runner.create_run(tmp_path / 'runs', 'a', 'sampling', BEYOND)
    manifest = json.loads((a / 'manifest.json').read_text())
    assert manifest['adapter']['kind'] == 'research' and manifest['plan']['total'] == BEYOND_UNITS
    runner.execute(a)
    outcomes = runner.status(a)['outcomes']
    assert outcomes['failed'] == 0 and outcomes['done'] + outcomes['unresolved'] == BEYOND_UNITS
    report = runner.validate(a, write_report=True)
    assert report['passed'] and report['adapter_validation']['notes']['units_reevaluated'] == BEYOND_UNITS
    assert runner.status(a)['state'] == 'complete'
    b = runner.create_run(tmp_path / 'runs', 'b', 'sampling', BEYOND)
    with monkeypatch.context() as m:
        pause_after(m, b, 8, adapters.SamplingAdapter)
        runner.execute(b)
    assert runner.status(b)['state'] == 'paused'
    runner.execute(b)
    assert canon(b) == canon(a) and runner.validate(b, write_report=True)['passed']
    c = runner.create_run(tmp_path / 'runs', 'c', 'sampling', BEYOND)
    child(c, KILL_AT.format(k=11), expect=-signal.SIGKILL, gate=gate)
    runner.execute(c)
    assert canon(c) == canon(a) and attempts_over_one(c) <= 1
    assert runner.validate(c, write_report=True)['passed']
