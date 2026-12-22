"""Recovery, tamper and scientific-guard tests for the ``enumeration`` adapter on the real coordinator.

The capped ``enumeration-fixture`` kind exercises the coordinator without a gate; the real research kind runs
under a *fabricated* gate (plumbing only, never ``research/gate``).  Fault injection monkeypatches code or a
child process.  Needs the nauty binaries; fails, never skips, without them.
"""
from fractions import Fraction
import hashlib
import json
import os
import shutil
import signal
import sqlite3
import subprocess
import sys

import pytest

from fuzzy_closeness import adapters, enumeration as E, nauty, runner
from test_adapters import all_units, write_gate
from test_runner_adapters import SRC, attempts_over_one, canon, pause_after, spawn, wait_for, write_config

P2 = {'quantifier': {'family': 'power', 'p': '2'}, 'discount': {'family': 'harmonic'}}
P1 = {'quantifier': {'family': 'power', 'p': '1'}, 'discount': {'family': 'exponential', 'delta': '1/2'}}
P2X = {'quantifier': {'family': 'power', 'p': '2'}, 'discount': {'family': 'exponential', 'delta': '1/2'}}
HALF = {'quantifier': {'family': 'power', 'p': '1/2'}, 'discount': {'family': 'harmonic'}}
STEP = {'quantifier': {'family': 'step', 'threshold': '1/2'}, 'discount': {'family': 'harmonic'}}

RANK = {'class': 'digraphs', 'mode': 'rank', 'n_min': 2, 'n_max': 4, 'settings': [P2, HALF], 'shards': {'4': 3}}
RANK_UNITS = 10  # five shards (n=2, n=3, three for n=4), two settings each
EXPR = {'class': 'undirected_all', 'mode': 'expressivity', 'n_min': 2, 'n_max': 5, 'settings': [P2X, STEP],
        'shards': {'default': 2}}
EXPR_UNITS = 16  # four orders x two shards x two settings
BEYOND_CAPS = {'class': 'digraphs', 'mode': 'rank', 'n_min': 2, 'n_max': 5, 'settings': [P2, HALF, P1, P2X, STEP],
               'shards': {'5': 2}}  # five settings: beyond the fixture's four
BEYOND_UNITS = 25


@pytest.fixture(scope='module')
def baselines(tmp_path_factory):
    out = {}
    for name, cfg in (('rank', RANK), ('expr', EXPR)):
        root = tmp_path_factory.mktemp(f'enum-baseline-{name}')
        path = runner.create_run(root, name, 'enumeration-fixture', cfg)
        runner.execute(path)
        out[name] = canon(path)
    return out


def child(path, patch, expect=99, gate=None):
    prefix = f'a.GATE_DIR = __import__("pathlib").Path({str(gate)!r})\n' if gate else ''
    code = ('import os,sys,signal\nfrom fuzzy_closeness import runner as r, adapters as a, enumeration as e\n'
            + prefix + patch + '\nr.execute(sys.argv[1])\n')
    proc = subprocess.run([sys.executable, '-c', code, str(path)], env={**os.environ, 'PYTHONPATH': str(SRC)},
                          capture_output=True, text=True, timeout=300)
    assert proc.returncode == expect, proc.stderr
    return proc


KILL_AT = ('real = a.EnumerationAdapter.run_unit\ncalls = [0]\n'
           'def run_unit(self, unit, hooks):\n    out = real(self, unit, hooks)\n    calls[0] += 1\n'
           '    if calls[0] == {k}:\n        os.kill(os.getpid(), signal.SIGKILL)\n    return out\n'
           'a.EnumerationAdapter.run_unit = run_unit\n')


def rewrite(path, seq, mutate):
    """A forger with write access to the database and artifacts who keeps every hash coherent."""
    with runner.connection(path / 'state.sqlite') as db:
        row = db.execute('select id,result,artifacts from units where seq=?', (seq,)).fetchone()
        result = json.loads(row['result'])
        mutate(result)
        text = runner.canonical(result)
        digest = hashlib.sha256(text.encode()).hexdigest()
        refs = json.loads(row['artifacts'])
        for ref in refs:
            if ref['name'] == 'result.json':
                ref['sha256'], ref['size'] = digest, len(text)
        with db:
            db.execute('update units set result=?,result_sha256=?,artifacts=? where seq=?',
                       (text, digest, runner.canonical(refs), seq))
    (path / f"artifacts/{row['id']}.result.json").write_bytes(text.encode())


def finished(tmp_path, name, cfg, kind='enumeration-fixture'):
    path = runner.create_run(tmp_path, name, kind, cfg)
    runner.execute(path)
    assert runner.validate(path)['passed']
    return path


def unit_row(path, where):
    with runner.connection(path / 'state.sqlite', True) as db:
        row = db.execute(f'select seq,payload from units where {where} order by seq limit 1').fetchone()
    return row['seq'], json.loads(row['payload'])


def failed_reasons(path):
    with runner.connection(path / 'state.sqlite', True) as db:
        return [r[0] for r in db.execute("select reason from units where state='failed'")]


# --- registration, caps, plan ----------------------------------------------------------------------------------

def test_registrations_and_fixture_caps(tmp_path, monkeypatch):
    kinds = {k[0]: adapters.REGISTRY[k].admission for k in adapters.REGISTRY}
    assert kinds['enumeration'] == 'research' and kinds['enumeration-fixture'] == 'fixture'
    assert kinds['sampling'] == 'research' and kinds['sampling-fixture'] == 'fixture'
    for change in ({'n_max': 6}, {'settings': [P2, HALF, P1, P2X, STEP]}, {'shards': {'default': 5}},
                   {'max_witnesses': 11}):
        with pytest.raises(ValueError):
            runner.create_run(tmp_path / 'runs', 'cap', 'enumeration-fixture', {**RANK, **change})
    assert not (tmp_path / 'runs').exists()
    monkeypatch.setattr(adapters, 'GATE_DIR', tmp_path / 'no-gate')
    with pytest.raises(runner.AdmissionRefused):
        runner.create_run(tmp_path / 'runs', 'real', 'enumeration', RANK)
    assert not (tmp_path / 'runs').exists()


def test_plan_is_frozen_deterministic_and_records_the_tool(tmp_path):
    a, b = adapters.EnumerationFixture(), adapters.EnumerationFixture()
    plan = a.describe(RANK)
    assert plan.total == RANK_UNITS and plan.initial_rng is None and plan.allow_unresolved
    assert b.describe(plan.config).as_dict() == plan.as_dict()
    assert plan.versions['nauty'] == nauty.tool_identity()
    assert plan.versions['known_counts']['digraphs']['5'] == 9608
    keys = [u.key for u in all_units(a, plan)]
    assert len(keys) == len(set(keys)) == RANK_UNITS and keys == [u.key for u in all_units(b, plan)]
    with pytest.raises(RuntimeError, match='not bound'):
        adapters.EnumerationFixture().produce({'pos': 0}, None)
    path = runner.create_run(tmp_path, 'm', 'enumeration-fixture', RANK)
    manifest = json.loads((path / 'manifest.json').read_text())
    tool = nauty.tool_identity()
    assert manifest['input_hashes'] == {'nauty-geng': tool['geng_sha256'], 'nauty-directg': tool['directg_sha256']}
    assert manifest['plan']['versions']['nauty'] == tool and manifest['plan']['total'] == RANK_UNITS
    for rel in ('src/fuzzy_closeness/nauty.py', 'src/fuzzy_closeness/enumeration.py'):
        assert len(manifest['sources'][rel]) == 64


@pytest.mark.parametrize('name, cfg, units', [('rank', RANK, RANK_UNITS), ('expr', EXPR, EXPR_UNITS)])
def test_fixture_runs_complete_validate_and_count_every_graph(tmp_path, name, cfg, units):
    path = runner.create_run(tmp_path, name, 'enumeration-fixture', cfg)
    runner.execute(path)
    assert runner.status(path)['counts'] == {'done': units}
    report = runner.validate(path, write_report=True)
    notes = report['adapter_validation']['notes']
    assert report['passed'] and notes['recompute_mode'] == 'full' and notes['units_reevaluated'] == units
    sizes = nauty.KNOWN_COUNTS[cfg['class']]
    assert notes['graphs_by_n'] == {str(n): sizes[n] for n in range(2, cfg['n_max'] + 1)}
    assert runner.status(path)['state'] == 'complete'
    with runner.connection(path / 'state.sqlite', True) as db:  # the shard spec is the input: no per-graph files
        assert db.execute('select count(*) from units where inputs != ?', ('[]',)).fetchone()[0] == 0
    assert not list((path / 'inputs').iterdir())


# --- baseline vs restart ------------------------------------------------------------------------------------------

@pytest.mark.parametrize('name, cfg', [('rank', RANK), ('expr', EXPR)])
def test_sigkill_after_committed_units_resume_equals_uninterrupted(tmp_path, baselines, name, cfg):
    path = runner.create_run(tmp_path, 'killed', 'enumeration-fixture', cfg)
    child(path, KILL_AT.format(k=4), expect=-signal.SIGKILL)
    assert runner.status(path)['state'] == 'stale/unknown'
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute("select count(*) from units where state='done'").fetchone()[0] == 3  # the 4th was in flight
    runner.execute(path)
    assert canon(path) == baselines[name] and attempts_over_one(path) <= 1
    assert runner.validate(path)['passed']


@pytest.mark.parametrize('name, cfg', [('rank', RANK), ('expr', EXPR)])
def test_pause_and_resume_at_unit_boundary_equals_uninterrupted(tmp_path, monkeypatch, baselines, name, cfg):
    path = runner.create_run(tmp_path, 'paused', 'enumeration-fixture', cfg)
    with monkeypatch.context() as m:
        pause_after(m, path, 5, adapters.EnumerationAdapter)
        runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'paused' and 5 <= status['produced'] < status['total']
    runner.execute(path)
    assert canon(path) == baselines[name] and attempts_over_one(path) == 0


def test_a_real_cli_process_killed_mid_run_resumes_to_the_uninterrupted_result(tmp_path, baselines):
    cfg = write_config(tmp_path, RANK)
    root = tmp_path / 'runs'
    proc = spawn(root, 'start', '--run-id', 'cli', '--kind', 'enumeration-fixture', '--config', cfg,
                 '--unit-delay', '.08')
    path = root / 'cli'
    try:
        first = wait_for(path, lambda s: s['counts'].get('done', 0) >= 3 and s['counts'].get('running') == 1)
        assert first['total'] == RANK_UNITS
        proc.kill()
        proc.wait(timeout=5)
        runner.execute(path)
        assert canon(path) == baselines['rank'] and attempts_over_one(path) <= 1
        report = runner.validate(path, write_report=True)
        assert report['passed'] and report['coverage']['replay']['max_replays_per_unit'] <= 1
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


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
def test_kill_during_result_publication_or_commit_loses_and_duplicates_nothing(tmp_path, baselines, patch):
    path = runner.create_run(tmp_path, 'commit', 'enumeration-fixture', RANK)
    child(path, patch)
    if 'cache_size' in patch:  # a genuinely hot rollback journal: SQLite must recover before any read
        with pytest.raises(sqlite3.OperationalError, match='readonly'):
            with runner.connection(path / 'state.sqlite', True) as db:
                db.execute('select count(*) from units').fetchone()
    else:
        runner.inspect(path)
        with runner.connection(path / 'state.sqlite', True) as db:
            assert db.execute("select count(*) from units where state='done'").fetchone()[0] == 2
    runner.execute(path)
    assert canon(path) == baselines['rank'] and attempts_over_one(path) == 1
    assert not [p for p in (path / 'artifacts').iterdir() if p.name.startswith('.')]
    assert runner.validate(path)['passed']


@pytest.mark.parametrize('when', ['before-commit', 'inside-commit-transaction'])
def test_dynamic_producer_crash_neither_skips_nor_duplicates_shards(tmp_path, baselines, when):
    path = runner.create_run(tmp_path, 'prod', 'enumeration-fixture', RANK)
    if when == 'before-commit':
        patch = ("real = r.check_batch\ncalls = [0]\n"
                 "def cb(*x):\n    real(*x)\n    calls[0] += 1\n    if calls[0] == 3: os._exit(99)\n"
                 "r.check_batch = cb\n")
    else:
        patch = ("real = r.event\ncalls = [0]\n"
                 "def event(db, kind, detail=''):\n    real(db, kind, detail)\n"
                 "    if kind == 'produce':\n        calls[0] += 1\n        if calls[0] == 3: os._exit(99)\n"
                 "r.event = event\n")
    child(path, patch)
    with runner.connection(path / 'state.sqlite', True) as db:
        produced = db.execute('select count(*) from units').fetchone()[0]
    assert produced == 4  # the third shard's batch never committed; a shard's units commit atomically or not at all
    runner.execute(path)
    assert canon(path) == baselines['rank'] and runner.status(path)['produced'] == RANK_UNITS
    assert runner.validate(path)['passed']


# --- tool, identity and tamper detection -------------------------------------------------------------------------

def test_a_changed_nauty_binary_refuses_resume_and_a_missing_one_fails_clearly(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path / 'runs', 'tool', 'enumeration-fixture', RANK)
    with monkeypatch.context() as m:
        pause_after(m, path, 3, adapters.EnumerationAdapter)
        runner.execute(path)
    fake = tmp_path / 'nauty'
    fake.mkdir()
    for name in ('geng', 'directg'):
        shutil.copy2(nauty.binary(name), fake / name)
    with (fake / 'geng').open('ab') as f:
        f.write(b'\0')  # the same program with a different hash
    monkeypatch.setenv(nauty.NAUTY_DIR_ENV, str(fake))
    before = (path / 'state.sqlite').read_bytes()
    with pytest.raises(RuntimeError, match='differs|mismatch'):
        runner.execute(path)
    assert (path / 'state.sqlite').read_bytes() == before and runner.status(path)['state'] == 'paused'
    monkeypatch.setenv(nauty.NAUTY_DIR_ENV, str(tmp_path / 'absent'))
    with pytest.raises(nauty.NautyError, match='FCG_NAUTY_DIR'):
        runner.execute(path)
    with pytest.raises(nauty.NautyError, match='FCG_NAUTY_DIR'):
        runner.create_run(tmp_path / 'runs', 'none', 'enumeration-fixture', RANK)
    assert not (tmp_path / 'runs' / 'none').exists() and runner.status(path)['state'] == 'paused'
    monkeypatch.delenv(nauty.NAUTY_DIR_ENV)
    runner.execute(path)
    assert runner.validate(path)['passed']


def test_a_coherently_rewritten_tally_passes_integrity_but_not_recomputation(tmp_path):
    path = finished(tmp_path, 'forged', RANK)

    def mutate(result):
        result['diagnostics']['gain_dominance_failure']['true'] += 2
        result['diagnostics']['gain_dominance_failure']['false'] -= 2
    rewrite(path, 3, mutate)
    runner.inspect(path)  # every checksum and every count is coherent
    report = runner.validate(path)
    assert not report['passed'] and any('independent re-evaluation' in e for e in report['errors'])
    written = runner.validate(path, write_report=True)
    assert not written['passed'] and runner.status(path)['state'] == 'finished-unvalidated'


def test_a_coherently_rewritten_expressivity_class_count_is_caught(tmp_path):
    path = finished(tmp_path, 'forged-expr', EXPR)

    def mutate(result):
        result['classes']['free']['reproducible'] -= 1
        result['classes']['free']['separated'] += 1  # an uncertified "separation": the sums still agree
    rewrite(path, 12, mutate)
    runner.inspect(path)
    report = runner.validate(path)
    assert not report['passed'] and any('independent re-evaluation' in e for e in report['errors'])


def test_a_forged_witness_certificate_is_rejected_by_the_independent_verifier(tmp_path, monkeypatch):
    path = finished(tmp_path, 'wit', {**EXPR, 'settings': [P2X]})
    seq, payload = unit_row(path, "json_extract(payload,'$.n')=5")
    forged = {'class': 'free', 'graph_class': 'undirected_all', 'graph': 'Dhc', 'n': 5, 'size': 4,
              'setting_id': payload['setting']['id'], 'profiles': [[1, 1, 1, 1]] * 5, 'scores': ['0'] * 5,
              'rows': [{'vector': [1, 0, 0, 0], 'high': 0, 'low': 1}], 'lambda': ['1'], 'certificate': 'forged'}
    real = E.evaluate_shard

    def lying(p, **kw):  # the evaluator itself reports the forged witness, so recomputation agrees with the store
        out = real(p, **kw)
        if p['n'] == 5 and p['res'] == payload['res']:
            out['smallest_witness']['free'] = forged
        return out
    rewrite(path, seq, lambda r: r.__setitem__('smallest_witness', lying(payload)['smallest_witness']))
    monkeypatch.setattr(E, 'evaluate_shard', lying)
    report = runner.validate(path)
    assert not report['passed'] and any('witness verification failed' in e for e in report['errors'])


def test_a_coherently_wrong_graph_count_breaks_the_known_class_size(tmp_path):
    path = finished(tmp_path, 'count', RANK)
    seq, _ = unit_row(path, "json_extract(payload,'$.n')=4")

    def mutate(result):
        for field in ('generated', 'processed'):
            result['coverage'][field] += 1
        result['counts']['graphs'] += 1
    rewrite(path, seq, mutate)
    report = runner.validate(path)
    assert not report['passed'] and any('known class size' in e for e in report['errors'])


def test_a_missing_shard_never_lets_the_run_complete(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'short', 'enumeration-fixture', RANK)
    with monkeypatch.context() as m:
        pause_after(m, path, 4, adapters.EnumerationAdapter)
        runner.execute(path)
    report = runner.validate(path)
    assert not report['passed'] and 'source not exhausted' in report['errors']
    with pytest.raises(RuntimeError, match='finished-unvalidated'):
        runner.validate(path, write_report=True)


def test_recomputation_regenerates_the_shard_with_nauty(tmp_path, monkeypatch):
    path = finished(tmp_path, 'regen', RANK)
    real = nauty.ShardStream
    calls = []

    class Counting(real):
        def __iter__(self):
            calls.append(1)
            return super().__iter__()
    monkeypatch.setattr(nauty, 'ShardStream', Counting)
    assert runner.validate(path)['passed'] and len(calls) == RANK_UNITS

    class Short(real):
        def __iter__(self):
            graphs = list(super().__iter__())
            yield from graphs[:-1]
    monkeypatch.setattr(nauty, 'ShardStream', Short)
    report = runner.validate(path)
    assert not report['passed'] and any('re-evaluat' in e for e in report['errors'])


# --- scientific guards: loud failure -------------------------------------------------------------------------------

def test_a_theorem_violation_fails_the_unit_and_the_run_loudly(tmp_path, monkeypatch):
    real = E.RankAccumulator.__init__

    def init(self, *a, **k):
        real(self, *a, **k)
        self.regime = {'applies': True, 'quantifier_concave': True, 'discount_convex': True, 'reason': 'forced'}
    monkeypatch.setattr(E.RankAccumulator, '__init__', init)
    path = runner.create_run(tmp_path, 'viol', 'enumeration-fixture', {**RANK, 'settings': [P2]})
    runner.execute(path)  # r^2 is not concave, so the forced regime sees failures
    status = runner.status(path)
    assert status['state'] == 'finished-unvalidated' and status['outcomes']['failed'] > 0
    assert any('THEOREM VIOLATION' in r for r in failed_reasons(path))
    with runner.connection(path / 'state.sqlite', True) as db:
        result = json.loads(db.execute("select result from units where state='failed'").fetchone()[0])
    assert result['theorem_violation'] and result['theorem_check']['status'] == 'VIOLATION'
    report = runner.validate(path)
    assert not report['passed'] and report['adapter_validation']['notes']['theorem_violations'] > 0
    assert any('failed units' in e for e in report['errors'])
    assert not runner.validate(path, write_report=True)['passed']
    assert runner.status(path)['state'] == 'finished-unvalidated'
    runner.retry_failed(path)
    runner.execute(path)  # the violation is deterministic: it fails again, it is never converted into data
    assert runner.status(path)['outcomes']['failed'] > 0 and runner.status(path)['state'] == 'finished-unvalidated'


def test_a_violated_linear_control_fails_the_unit(tmp_path, monkeypatch):
    real = E.classify_system
    monkeypatch.setattr(E, 'classify_system', lambda m: {**real(m), 'free': ('separated', (Fraction(1),)),
                                                          'nonnegative': ('separated', (Fraction(1),))})
    path = runner.create_run(tmp_path, 'control', 'enumeration-fixture',
                             {**EXPR, 'n_max': 4, 'settings': [P1], 'shards': {'default': 1}})
    runner.execute(path)
    assert runner.status(path)['outcomes']['failed'] > 0
    assert any('LinearControlViolation' in r for r in failed_reasons(path))
    assert not runner.validate(path)['passed']


def test_the_linear_control_run_has_no_separations_through_the_coordinator(tmp_path):
    path = finished(tmp_path, 'linear', {**EXPR, 'n_max': 5, 'settings': [P1]})
    with runner.connection(path / 'state.sqlite', True) as db:
        for (text,) in db.execute('select result from units'):
            r = json.loads(text)
            assert r['linear_control'] and all(c['separated'] == 0 for c in r['classes'].values())


def test_unresolved_units_are_counted_allowed_and_never_a_negative_finding(tmp_path, monkeypatch):
    monkeypatch.setattr(E, 'unresolved_count', lambda result: 1 if result['n'] == 3 else 0)
    path = runner.create_run(tmp_path, 'unres', 'enumeration-fixture', RANK)
    runner.execute(path)
    assert runner.status(path)['outcomes'] == {'done': RANK_UNITS - 2, 'unresolved': 2, 'failed': 0}
    report = runner.validate(path, write_report=True)
    assert report['passed'] and report['coverage']['unresolved'] == 2 and 'never negative' in report['unresolved_policy']
    assert report['adapter_validation']['notes']['unresolved_units'] == 2


# --- the research registration through the coordinator (fabricated gate) -------------------------------------------

def test_real_enumeration_registration_runs_pauses_kills_and_validates(tmp_path, monkeypatch):
    gate = tmp_path / 'gate'
    monkeypatch.setattr(adapters, 'GATE_DIR', gate)
    with pytest.raises(runner.AdmissionRefused):
        runner.create_run(tmp_path / 'runs', 'real', 'enumeration', BEYOND_CAPS)
    with pytest.raises(ValueError, match='cap'):
        runner.create_run(tmp_path / 'runs', 'real', 'enumeration-fixture', BEYOND_CAPS)
    write_gate(gate, adapters.resolve('enumeration'))
    a = runner.create_run(tmp_path / 'runs', 'a', 'enumeration', BEYOND_CAPS)
    manifest = json.loads((a / 'manifest.json').read_text())
    assert manifest['adapter']['kind'] == 'research' and manifest['adapter']['caps'] is None
    assert manifest['plan']['total'] == BEYOND_UNITS and manifest['admission']['decision_id'] == 'fabricated-core'
    with pytest.raises(RuntimeError, match='fixture-only'):
        runner.create_run(tmp_path / 'runs', 'delay', 'enumeration', BEYOND_CAPS, unit_delay=0.1)
    runner.execute(a)
    outcomes = runner.status(a)['outcomes']
    assert outcomes['failed'] == 0 and outcomes['done'] + outcomes['unresolved'] == BEYOND_UNITS
    report = runner.validate(a, write_report=True)
    assert report['passed'] and report['adapter_validation']['notes']['units_reevaluated'] == BEYOND_UNITS
    assert runner.status(a)['state'] == 'complete'
    runner.inspect(a)
    b = runner.create_run(tmp_path / 'runs', 'b', 'enumeration', BEYOND_CAPS)  # pause in the middle, then resume
    with monkeypatch.context() as m:
        pause_after(m, b, 7, adapters.EnumerationAdapter)
        runner.execute(b)
    assert runner.status(b)['state'] == 'paused'
    runner.execute(b)
    assert canon(b) == canon(a) and runner.validate(b, write_report=True)['passed']
    c = runner.create_run(tmp_path / 'runs', 'c', 'enumeration', BEYOND_CAPS)  # SIGKILL, then resume
    child(c, KILL_AT.format(k=9), expect=-signal.SIGKILL, gate=gate)
    runner.execute(c)
    assert canon(c) == canon(a) and attempts_over_one(c) <= 1
    assert runner.validate(c, write_report=True)['passed']


def test_a_real_concave_run_records_zero_theorem_violations(tmp_path, monkeypatch):
    gate = tmp_path / 'gate'
    monkeypatch.setattr(adapters, 'GATE_DIR', gate)
    write_gate(gate, adapters.resolve('enumeration'))
    concave = {'class': 'digraphs', 'mode': 'rank', 'n_min': 2, 'n_max': 5, 'shards': {'5': 2}, 'settings': [
        {'quantifier': {'family': 'power', 'p': '1'}, 'discount': {'family': 'harmonic'}},
        {'quantifier': {'family': 'ramp', 'threshold': '3/10'}, 'discount': {'family': 'exponential', 'delta': '1/2'}},
        {'quantifier': {'family': 'power', 'p': '1/4'}, 'discount': {'family': 'exponential', 'delta': '1/4'}}]}
    path = runner.create_run(tmp_path / 'runs', 'concave', 'enumeration', concave)
    runner.execute(path)
    assert runner.validate(path, write_report=True)['passed']
    with runner.connection(path / 'state.sqlite', True) as db:
        for (text,) in db.execute('select result from units'):
            t = json.loads(text)['theorem_check']
            assert t['applies'] and t['rank_axiom_failures'] == 0 and t['gain_dominance_failures'] == 0


def test_input_hashes_are_compared_at_resume_independently_of_the_plan(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'hashes', 'enumeration-fixture', RANK)
    with monkeypatch.context() as m:
        pause_after(m, path, 2, adapters.EnumerationAdapter)
        runner.execute(path)
    monkeypatch.setattr(adapters.EnumerationAdapter, 'input_hashes', lambda self: {'nauty-geng': '0' * 64,
                                                                                    'nauty-directg': '1' * 64})
    with pytest.raises(RuntimeError, match='external input hashes'):
        runner.execute(path)
    assert runner.status(path)['state'] == 'paused'
    monkeypatch.undo()
    runner.execute(path)
    assert runner.validate(path)['passed']
