"""Recovery tests for the registered fixture adapters on the generic coordinator.

These are infrastructure tests with controlled, capped fixtures (``pilot-fixture``: atlas n<=3 plus
five seeded digraphs n<=5; ``counter-fixture``: a dynamic RNG-stream producer).  They are the adapter
recovery evidence for the fixture kinds, never research results, and they do not decide R.GATE.
Fault injection monkeypatches a child process; production code has no such switches.
"""
import hashlib
import json
import os
from pathlib import Path
import signal
import sqlite3
import subprocess
import sys
import time

import pytest

from fuzzy_closeness import adapters, runner

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'src'
CLI = ROOT / 'experiments/runner.py'
S1 = {'quantifier': {'family': 'power', 'p': '1'}, 'discount': {'family': 'harmonic'}}
S2 = {'quantifier': {'family': 'power', 'p': '2'}, 'discount': {'family': 'exponential', 'delta': '1/2'}}
PILOT = {'master_seed': 11, 'settings': [S1, S2], 'atlas': {'min_n': 2, 'max_n': 3},
         'random': {'count': 5, 'n_min': 4, 'n_max': 5}}
PILOT_UNITS = 38  # 14 atlas variants + 5 random graphs, two settings each: 19 graphs x 2
COUNTER = {'total_units': 9, 'batch_size': 2, 'seed': 5, 'empty_every': 2, 'unknown_total': True}


def spawn(root, *args):
    return subprocess.Popen([sys.executable, str(CLI), '--root', str(root), *args],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def cli(root, *args):
    proc = subprocess.run([sys.executable, str(CLI), '--root', str(root), *args], capture_output=True,
                          text=True, timeout=60)
    return proc.returncode, proc.stdout, proc.stderr


def wait_for(path, predicate, timeout=20):
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        try:
            value = runner.status(path)
            if predicate(value):
                return value
        except (OSError, sqlite3.Error, KeyError, ValueError, RuntimeError):
            pass
        time.sleep(.02)
    raise AssertionError('timed out waiting for status')


def write_config(directory, config, name='config.json'):
    target = Path(directory) / name
    target.write_text(json.dumps(config))
    return str(target)


def canon(path):
    """Canonical scientific rows and referenced artifact hashes; no timestamps or attempts."""
    with runner.connection(path / 'state.sqlite', True) as db:
        rows = [tuple(r) for r in db.execute(
            'select seq,id,payload,state,outcome,reason,result,result_sha256,inputs,artifacts '
            'from units order by seq')]
    files = {}
    for sub in ('inputs', 'artifacts'):
        for entry in sorted((path / sub).iterdir()):
            if not entry.name.startswith('.'):
                files[f'{sub}/{entry.name}'] = hashlib.sha256(entry.read_bytes()).hexdigest()
    return rows, files


def sql(path, *statements):
    with runner.connection(path / 'state.sqlite') as db:
        for statement in statements:
            db.execute(*statement) if isinstance(statement, tuple) else db.execute(statement)


@pytest.fixture(scope='module')
def baseline(tmp_path_factory):
    root = tmp_path_factory.mktemp('baseline')
    path = runner.create_run(root, 'pilot', 'pilot-fixture', PILOT)
    runner.execute(path)
    assert runner.status(path)['counts'] == {'done': PILOT_UNITS}
    return canon(path)


@pytest.fixture(scope='module')
def counter_baseline(tmp_path_factory):
    root = tmp_path_factory.mktemp('counter-baseline')
    path = runner.create_run(root, 'counter', 'counter-fixture', COUNTER)
    runner.execute(path)
    return canon(path)


def run_child(path, patch, expect=99):
    code = 'import os,sys\nfrom fuzzy_closeness import runner as r, adapters as a\n' + patch + \
           '\nr.execute(sys.argv[1])\n'
    proc = subprocess.run([sys.executable, '-c', code, str(path)], env={**os.environ, 'PYTHONPATH': str(SRC)},
                          capture_output=True, text=True, timeout=120)
    assert proc.returncode == expect, proc.stderr
    return proc


def attempts_over_one(path):
    with runner.connection(path / 'state.sqlite', True) as db:
        return db.execute('select count(*) from units where attempts>1').fetchone()[0]


def pause_after(monkeypatch, path, n, cls=adapters.PilotFixture):
    """Deterministically request a pause while the n-th unit runs (the unit still commits)."""
    real, calls = cls.run_unit, [0]

    def run_unit(self, unit, hooks):
        outcome = real(self, unit, hooks)
        calls[0] += 1
        if calls[0] == n:
            runner.request_pause(path)
        return outcome
    monkeypatch.setattr(cls, 'run_unit', run_unit)


# --- baseline / completion ----------------------------------------------------------------------

def test_fixture_run_uses_capped_caps_inputs_and_hashes_adapter_sources(tmp_path):
    path = runner.create_run(tmp_path, 'm', 'pilot-fixture', PILOT)
    manifest = json.loads((path / 'manifest.json').read_text())
    assert manifest['adapter']['kind'] == 'fixture' and manifest['adapter']['caps']['max_units'] == 100
    assert manifest['operational'] == {'workers': 1, 'unit_delay': 0.0}
    for rel in ('src/fuzzy_closeness/adapters.py', 'src/fuzzy_closeness/pilot.py', 'src/fuzzy_closeness/scores.py',
                'src/fuzzy_closeness/diagnostics.py', 'src/fuzzy_closeness/certificates.py',
                'src/fuzzy_closeness/adapter_gate.py', 'src/fuzzy_closeness/runner.py'):
        assert len(manifest['sources'][rel]) == 64
    assert manifest['config']['float_tolerance'] == 1e-9 and manifest['config']['max_witnesses'] == 10
    assert manifest['config']['settings'][0]['id'] == 'Q=power:1;g=harmonic'
    assert manifest['plan']['total'] == PILOT_UNITS
    runner.execute(path)
    with runner.connection(path / 'state.sqlite', True) as db:
        graphs = db.execute('select inputs from units').fetchall()
    for (inputs,) in graphs:
        ref = json.loads(inputs)[0]
        data = (path / ref['path']).read_bytes()
        assert hashlib.sha256(data).hexdigest() == ref['sha256'] == Path(ref['path']).stem
        encoded = json.loads(data)
        assert encoded['directed'] and encoded['version'] == 'fcg-graph-1' and encoded['n'] <= 5


def test_complete_requires_independent_report_and_checks_everything(tmp_path):
    path = runner.create_run(tmp_path, 'c', 'pilot-fixture', PILOT)
    runner.execute(path)
    assert runner.status(path)['state'] == 'finished-unvalidated'
    report = runner.validate(path)  # read-only: no file, no transition
    assert report['passed'] and report['coverage']['produced'] == PILOT_UNITS
    assert report['coverage']['artifacts_verified'] == PILOT_UNITS and report['coverage']['inputs_verified'] == 19
    assert not (path / 'validation.json').exists() and runner.status(path)['state'] == 'finished-unvalidated'
    report = runner.validate(path, write_report=True)
    saved = json.loads((path / 'validation.json').read_text())
    assert report['passed'] and saved['passed'] and saved['coverage'] == report['coverage']
    assert runner.status(path)['state'] == 'complete'
    runner.inspect(path)
    with pytest.raises(RuntimeError, match='finished'):
        runner.execute(path)
    with pytest.raises(RuntimeError, match='finished-unvalidated'):
        runner.validate(path, write_report=True)


def test_complete_transition_only_after_report_is_durable(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'atomic', 'counter-fixture', {'total_units': 3})
    runner.execute(path)
    real = runner.atomic

    def fail(target, data):
        if Path(target).name == 'validation.json':
            raise OSError('injected report write failure')
        return real(target, data)
    monkeypatch.setattr(runner, 'atomic', fail)
    with pytest.raises(OSError, match='injected'):
        runner.validate(path, write_report=True)
    assert runner.status(path)['state'] == 'finished-unvalidated' and not (path / 'validation.json').exists()
    monkeypatch.setattr(runner, 'atomic', real)
    runner.validate(path, write_report=True)
    assert runner.status(path)['state'] == 'complete'


def test_forged_or_altered_completion_rejected(tmp_path):
    path = runner.create_run(tmp_path, 'forge', 'counter-fixture', {'total_units': 3})
    runner.execute(path)
    sql(path, "update meta set value='\"complete\"' where key='state'")
    with pytest.raises(RuntimeError):
        runner.inspect(path)  # no report and no complete event
    sql(path, "update meta set value='\"finished-unvalidated\"' where key='state'")
    runner.validate(path, True)
    runner.inspect(path)
    report = path / 'validation.json'
    report.write_bytes(report.read_bytes().replace(b'"passed":true', b'"passed":false'))
    with pytest.raises(RuntimeError, match='validation report'):
        runner.inspect(path)


def test_failed_and_unresolved_outcomes_stay_visible_and_never_negative(tmp_path):
    path = runner.create_run(tmp_path, 'f', 'counter-fixture',
                             {'total_units': 6, 'unresolved_indices': [1], 'failed_indices': [2],
                              'raise_indices': [4]})
    runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'finished-unvalidated' and status['total'] == 6
    assert status['outcomes'] == {'done': 3, 'unresolved': 1, 'failed': 2}
    with runner.connection(path / 'state.sqlite', True) as db:
        reasons = dict(db.execute("select json_extract(payload,'$.index'),reason from units where state='failed'"))
    assert reasons[2] == 'configured failure' and 'configured exception' in reasons[4]
    report = runner.validate(path)
    assert not report['passed'] and any('2 failed units' in e for e in report['errors'])
    assert report['coverage']['unresolved'] == 1 and report['unresolved_policy']
    written = runner.validate(path, write_report=True)
    assert not written['passed'] and runner.status(path)['state'] == 'finished-unvalidated'
    assert (path / 'validation.json').is_file()
    runner.validate(path, write_report=True)  # a repeated failing report preserves the earlier evidence
    assert len(list(path.glob('validation.*.json'))) == 1
    assert runner.inspect(path)


def test_unresolved_alone_is_counted_and_allowed_by_policy(tmp_path):
    path = runner.create_run(tmp_path, 'u', 'counter-fixture', {'total_units': 4, 'unresolved_indices': [0, 3]})
    runner.execute(path)
    report = runner.validate(path, write_report=True)
    assert report['passed'] and report['coverage']['unresolved'] == 2 and report['coverage']['done'] == 2
    assert 'never negative' in report['unresolved_policy']
    assert runner.status(path)['outcomes']['unresolved'] == 2


def test_incomplete_runs_cannot_be_finalized(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'paused', 'counter-fixture', {'total_units': 6, 'batch_size': 1})
    pause_after(monkeypatch, path, 2, adapters.CounterFixture)
    runner.execute(path)
    assert runner.status(path)['state'] == 'paused'
    report = runner.validate(path)
    assert not report['passed'] and 'source not exhausted' in report['errors']
    with pytest.raises(RuntimeError, match='finished-unvalidated'):
        runner.validate(path, write_report=True)
    assert not (path / 'validation.json').exists()


# --- SIGKILL, pause, publication and commit crashes ---------------------------------------------------

def test_sigkill_after_committed_units_resume_equals_uninterrupted(tmp_path, baseline):
    cfg = write_config(tmp_path, PILOT)
    root = tmp_path / 'runs'
    proc = spawn(root, 'start', '--run-id', 'killed', '--kind', 'pilot-fixture', '--config', cfg,
                 '--unit-delay', '.08')
    path = root / 'killed'
    try:
        first = wait_for(path, lambda s: s['counts'].get('done', 0) >= 4 and s['counts'].get('running') == 1)
        assert first['total'] == PILOT_UNITS and first['state'] == 'running'
        later = wait_for(path, lambda s: s['heartbeat'] > first['heartbeat'])
        assert later['checkpoint'] <= later['heartbeat']
        proc.kill()
        proc.wait(timeout=5)
        assert runner.status(path)['state'] == 'stale/unknown'
        runner.execute(path)
        assert canon(path) == baseline
        assert attempts_over_one(path) <= 1  # bounded replay: at most the killed in-flight unit
        assert runner.status(path)['counts'] == {'done': PILOT_UNITS}
        assert runner.validate(path)['passed']
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


@pytest.mark.parametrize('patch', [
    "real = r.os.link\n"
    "calls = [0]\n"
    "def link(src, dst, *x, **k):\n"
    "    if '/inputs/' in str(dst):\n"
    "        calls[0] += 1\n"
    "        if calls[0] == 3: os._exit(99)\n"
    "    return real(src, dst, *x, **k)\n"
    "r.os.link = link\n",
    "real = r.sync_directory\n"
    "calls = [0]\n"
    "def sd(p):\n"
    "    real(p)\n"
    "    if str(p).endswith('/inputs'):\n"
    "        calls[0] += 1\n"
    "        if calls[0] == 5: os._exit(99)\n"  # two settings per graph: each batch syncs inputs twice
    "r.sync_directory = sd\n",
], ids=['before-rename', 'renamed-before-commit'])
def test_kill_during_graph_publication_never_evaluates_without_durable_graph(tmp_path, baseline, patch):
    path = runner.create_run(tmp_path, 'graph', 'pilot-fixture', PILOT)
    run_child(path, patch)
    assert runner.status(path)['state'] == 'stale/unknown'
    runner.inspect(path)
    with runner.connection(path / 'state.sqlite', True) as db:
        done = db.execute("select count(*) from units where state='done'").fetchone()[0]
        starts = db.execute("select count(*) from events where kind='unit-start'").fetchone()[0]
        produced = db.execute('select count(*) from units').fetchone()[0]
    assert done == produced == starts == 4 and attempts_over_one(path) == 0  # no unit of the third graph
    runner.execute(path)
    assert canon(path) == baseline
    assert not [p for p in (path / 'inputs').iterdir() if p.name.startswith('.')]
    assert runner.validate(path)['passed']


@pytest.mark.parametrize('patch', [
    "real = r.publish\n"
    "calls = [0]\n"
    "def publish(path, data, limit=None):\n"
    "    real(path, data, limit)\n"
    "    if str(path).endswith('.result.json'):\n"
    "        calls[0] += 1\n"
    "        if calls[0] == 3: os._exit(99)\n"
    "r.publish = publish\n",
    "orig = r.connection\n"
    "def connection(path, readonly=False):\n"
    "    db = orig(path, readonly)\n"
    "    if not readonly: db.execute('pragma cache_size=2')\n"
    "    return db\n"
    "r.connection = connection\n"
    "real = r.event\n"
    "calls = [0]\n"
    "def event(db, kind, detail=''):\n"
    "    real(db, kind, detail)\n"
    "    if kind == 'unit-done':\n"
    "        calls[0] += 1\n"
    "        if calls[0] == 3: os._exit(99)\n"
    "r.event = event\n",
], ids=['artifact-published-before-commit', 'inside-result-transaction'])
def test_kill_during_result_commit_loses_and_duplicates_nothing(tmp_path, baseline, patch):
    path = runner.create_run(tmp_path, 'result', 'pilot-fixture', PILOT)
    run_child(path, patch)
    if 'cache_size' in patch:  # a genuinely hot rollback journal: SQLite must recover before any read
        with pytest.raises(sqlite3.OperationalError, match='readonly'):
            with runner.connection(path / 'state.sqlite', True) as db:
                db.execute('select count(*) from units').fetchone()
    runner.execute(path)
    assert canon(path) == baseline
    assert attempts_over_one(path) == 1
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute("select count(*) from events where kind='unit-done'").fetchone()[0] == PILOT_UNITS
    assert runner.validate(path)['passed']


def test_pause_and_resume_at_unit_boundary_equals_uninterrupted(tmp_path, monkeypatch, baseline):
    path = runner.create_run(tmp_path, 'pause', 'pilot-fixture', PILOT)
    with monkeypatch.context() as m:
        pause_after(m, path, 3)
        runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'paused' and status['counts'] == {'done': 3, 'pending': 1} and status['owner'] is None
    assert not (path / 'pause.request').exists() and attempts_over_one(path) == 0
    runner.inspect(path)
    runner.execute(path)
    assert canon(path) == baseline and attempts_over_one(path) == 0


def test_real_process_pause_then_signal_pause_resume(tmp_path, baseline):
    cfg = write_config(tmp_path, PILOT)
    root = tmp_path / 'runs'
    proc = spawn(root, 'start', '--run-id', 'p', '--kind', 'pilot-fixture', '--config', cfg, '--unit-delay', '.1')
    path = root / 'p'
    try:
        wait_for(path, lambda s: s['counts'].get('done', 0) >= 2)
        runner.pause(path)
        assert runner.status(path)['state'] == 'paused'
        proc.wait(timeout=10)
        assert proc.returncode == 0
        assert attempts_over_one(path) <= 1
        proc = spawn(root, 'resume', '--run-id', 'p')
        wait_for(path, lambda s: s['counts'].get('done', 0) >= 5 and s['state'] == 'running')
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=10)
        assert runner.status(path)['state'] == 'paused'
        runner.execute(path)
        assert canon(path) == baseline
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


# --- identity: changed config, source, seed ------------------------------------------------------------

def forge(path, mutate):
    """A coherent forger: rewrites manifest, plan, hashes and the database binding together."""
    manifest = json.loads((path / 'manifest.json').read_text())
    mutate(manifest)
    registration = adapters.resolve_key(manifest['adapter']['id'], manifest['adapter']['version'],
                                        manifest['adapter']['contract'])
    plan = registration.factory().describe(manifest['config'])
    manifest['config'] = plan.config
    manifest['plan'] = plan.as_dict()
    manifest['plan_sha256'] = runner.digest(runner.canonical(manifest['plan']).encode())
    manifest['config_sha256'] = runner.digest(runner.canonical(manifest['config']).encode())
    raw = (runner.canonical(manifest) + '\n').encode()
    (path / 'manifest.json').write_bytes(raw)
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, 'manifest_hash', runner.digest(raw))


def paused_run(tmp_path, monkeypatch, name='ident', n=3):
    path = runner.create_run(tmp_path, name, 'pilot-fixture', PILOT)
    with monkeypatch.context() as m:
        pause_after(m, path, n)
        runner.execute(path)
    assert runner.status(path)['state'] == 'paused'
    return path


def test_resume_rejects_manifest_edits_without_rehashing(tmp_path, monkeypatch):
    path = paused_run(tmp_path, monkeypatch)
    manifest = json.loads((path / 'manifest.json').read_text())
    manifest['config']['master_seed'] = 12
    (path / 'manifest.json').write_text(json.dumps(manifest))
    for call in (runner.execute, runner.inspect, runner.status):
        with pytest.raises(RuntimeError, match='config hash'):
            call(path)
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute("select value from meta where key='state'").fetchone()[0] == '"paused"'


@pytest.mark.parametrize('mutate, message', [
    (lambda m: m['config'].update(master_seed=12), 'adapter validation'),
    (lambda m: m['config'].update(max_witnesses=3), 'adapter validation'),
    (lambda m: m['config'].update(settings=[S2, S1]), 'adapter validation'),
    (lambda m: m['config']['random'].update(count=4), 'coverage mismatch'),
    (lambda m: m['config'].update(float_tolerance=1e-6), 'tolerance'),
    (lambda m: m['adapter'].update(version='2'), 'unregistered adapter'),
    (lambda m: m['adapter'].update(id='pilot'), 'admission refused'),
], ids=['seed', 'max_witnesses', 'settings-order', 'sample-count', 'tolerance', 'adapter-version', 'research-adapter'])
def test_coherently_forged_config_or_identity_rejected_on_resume(tmp_path, monkeypatch, mutate, message):
    path = paused_run(tmp_path, monkeypatch, n=31)  # past the atlas units, so random graphs depend on the seed
    before = canon(path)
    # Never depend on the repository's real gate: the research kind is refused by an empty gate directory.
    monkeypatch.setattr(adapters, 'GATE_DIR', tmp_path / 'no-gate')

    def apply(manifest):
        mutate(manifest)
    if message in ('unregistered adapter', 'admission refused'):
        manifest = json.loads((path / 'manifest.json').read_text())
        mutate(manifest)
        raw = (runner.canonical(manifest) + '\n').encode()
        (path / 'manifest.json').write_bytes(raw)
        sql(path, ("update meta set value=? where key='manifest_hash'", (json.dumps(runner.digest(raw)),)))
    else:
        try:
            forge(path, apply)
        except ValueError as exc:  # the adapter refuses to even describe the forged config
            assert message in str(exc)
            return
    with pytest.raises((RuntimeError, ValueError), match=message):
        runner.execute(path)
    assert canon(path) == before and runner.status(path)['state'] == 'paused'


def test_changed_source_or_adapter_hash_rejected(tmp_path, monkeypatch):
    path = paused_run(tmp_path, monkeypatch)
    real = adapters.source_hashes

    def changed(registration):
        result = real(registration)
        result['src/fuzzy_closeness/pilot.py'] = '0' * 64
        return result
    with monkeypatch.context() as m:
        m.setattr(adapters, 'source_hashes', changed)
        with pytest.raises(RuntimeError, match='source or environment'):
            runner.execute(path)
    for name in ('adapters', 'pilot', 'scores', 'diagnostics', 'certificates', 'adapter_gate'):
        with monkeypatch.context() as m:
            m.setitem(adapters.LOADED_HASHES, f'src/fuzzy_closeness/{name}.py', '1' * 64)
            with pytest.raises(RuntimeError, match='loaded adapter source'):
                runner.execute(path)
    with monkeypatch.context() as m:
        m.setattr(runner, 'sources', lambda: {})
        with pytest.raises(RuntimeError, match='source or environment'):
            runner.execute(path)
    with monkeypatch.context() as m:
        real_environment = runner.environment
        m.setattr(runner, 'environment', lambda: {**real_environment(), 'platform': 'other'})
        with pytest.raises(RuntimeError, match='source or environment'):
            runner.execute(path)
    runner.execute(path)  # the unchanged identity still resumes
    assert runner.status(path)['state'] == 'finished-unvalidated'


def test_start_never_overwrites_an_existing_run(tmp_path):
    path = runner.create_run(tmp_path, 'same', 'pilot-fixture', PILOT)
    with pytest.raises(FileExistsError):
        runner.create_run(tmp_path, 'same', 'pilot-fixture', {**PILOT, 'master_seed': 12})
    assert json.loads((path / 'manifest.json').read_text())['config']['master_seed'] == 11


# --- corruption --------------------------------------------------------------------------------------

def test_corrupted_missing_or_swapped_graph_rejected_without_state_change(tmp_path, monkeypatch, baseline):
    path = paused_run(tmp_path, monkeypatch)
    with runner.connection(path / 'state.sqlite', True) as db:
        pending = json.loads(db.execute("select inputs from units where state='pending'").fetchone()[0])[0]
        done = json.loads(db.execute("select inputs from units where state='done' order by seq").fetchone()[0])[0]
    for ref in (pending, done):
        target = path / ref['path']
        original = target.read_bytes()
        for damage in ('flip', 'delete', 'symlink', 'truncate'):
            target.unlink()
            if damage == 'flip':
                target.write_bytes(original[:-3] + b'[]]')
            elif damage == 'symlink':
                (path / 'copy').write_bytes(original)
                target.symlink_to(path / 'copy')
            elif damage == 'truncate':
                target.write_bytes(original[:5])
            for call in (runner.execute, runner.inspect):
                with pytest.raises(RuntimeError, match='input'):
                    call(path)
            report = runner.validate(path)
            assert not report['passed'] and report['integrity'] == 'failed'
            assert runner.status(path)['state'] == 'paused'
            if damage == 'symlink':
                (path / 'copy').unlink()
            target.unlink(missing_ok=True)
            target.write_bytes(original)
    runner.execute(path)
    assert canon(path) == baseline


def test_corrupt_result_artifact_and_row_rejected(tmp_path):
    path = runner.create_run(tmp_path, 'bad', 'counter-fixture', {'total_units': 3})
    runner.execute(path)
    artifact = next(p for p in (path / 'artifacts').iterdir() if p.name.endswith('.draw.txt'))
    original = artifact.read_bytes()
    artifact.write_bytes(b'0')
    with pytest.raises(RuntimeError, match='corrupt'):
        runner.inspect(path)
    artifact.write_bytes(original)
    runner.inspect(path)
    sql(path, "update units set result='{\"index\":0}' where seq=1")
    with pytest.raises(RuntimeError):
        runner.inspect(path)
    assert not runner.validate(path)['passed']


def test_counters_and_unit_records_are_cross_checked(tmp_path):
    path = runner.create_run(tmp_path, 'counters', 'counter-fixture', {'total_units': 4})
    runner.execute(path)
    runner.inspect(path)
    sql(path, "update meta set value='{\"done\":5,\"failed\":0,\"produced\":4,\"unresolved\":0}' where key='counters'")
    with pytest.raises(RuntimeError, match='counters'):
        runner.inspect(path)
    sql(path, "update meta set value='{\"done\":4,\"failed\":0,\"produced\":4,\"unresolved\":0}' where key='counters'")
    runner.inspect(path)
    sql(path, 'delete from units where seq=4')
    with pytest.raises(RuntimeError):
        runner.inspect(path)
    report = runner.validate(path)
    assert not report['passed'] and report['integrity'] == 'failed'


def test_conflicting_orphan_artifact_is_never_overwritten(tmp_path):
    path = runner.create_run(tmp_path, 'orphan', 'counter-fixture', {'total_units': 2})
    adapter = adapters.CounterFixture()
    plan = adapter.describe({'total_units': 2})
    key = adapter.produce(plan.initial_cursor, plan.initial_rng).units[0].key
    (path / 'artifacts' / f'{key}.result.json').write_text('partial')
    with pytest.raises(RuntimeError, match='conflicting'):
        runner.execute(path)
    assert (path / 'artifacts' / f'{key}.result.json').read_text() == 'partial'
    status = runner.status(path)
    assert status['state'] == 'failed' and 'conflicting' in status['failure']
    assert status['counts'].get('done', 0) == 0
    runner.inspect(path)


def test_leftover_temp_files_are_swept_and_never_treated_as_results(tmp_path):
    path = runner.create_run(tmp_path, 'reuse', 'counter-fixture', {'total_units': 2})
    leftover = path / 'inputs' / ('.partial.' + 'a' * 32 + '.tmp')
    leftover.write_bytes(b'half a graph')
    runner.execute(path)
    assert not leftover.exists()
    assert runner.validate(path)['passed']


# --- ownership --------------------------------------------------------------------------------------

def test_duplicate_live_writer_rejected(tmp_path):
    cfg = write_config(tmp_path, PILOT)
    root = tmp_path / 'runs'
    proc = spawn(root, 'start', '--run-id', 'dup', '--kind', 'pilot-fixture', '--config', cfg, '--unit-delay', '.3')
    path = root / 'dup'
    try:
        wait_for(path, lambda s: s['counts'].get('running') == 1)
        with pytest.raises(RuntimeError, match='coordinator'):
            runner.execute(path)
        code, out, err = cli(root, 'resume', '--run-id', 'dup')
        assert code == 1 and not out and 'coordinator' in json.loads(err)['error']
        code, out, err = cli(root, 'start', '--run-id', 'dup', '--kind', 'pilot-fixture', '--config', cfg)
        assert code == 1 and 'exists' in json.loads(err)['error']
        assert runner.status(path)['state'] == 'running'
    finally:
        proc.kill()
        proc.wait()
    assert runner.status(path)['state'] == 'stale/unknown'


def test_foreign_or_live_previous_owner_refused_after_kill(tmp_path):
    path = runner.create_run(tmp_path, 'owner', 'counter-fixture', {'total_units': 3})
    run_child(path, "real = r.event\ndef event(db, kind, detail=''):\n    real(db, kind, detail)\n"
                    "    if kind == 'unit-start': os._exit(99)\nr.event = event\n")
    foreign = {**runner.identity(), 'host': 'foreign-host', 'pid': 1, 'start': 'x'}
    sql(path, ("update meta set value=? where key='owner'", (json.dumps(foreign),)))
    with pytest.raises(RuntimeError, match='foreign host'):
        runner.execute(path)
    sql(path, ("update meta set value=? where key='owner'", (json.dumps(runner.identity()),)))
    with pytest.raises(RuntimeError, match='still alive'):
        runner.execute(path)
    assert runner.status(path)['counts'] == {'pending': 3}


# --- dynamic producer, cursor and RNG ------------------------------------------------------------------

def test_unknown_total_stays_null_until_exhaustion_is_durably_recorded(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'unknown', 'counter-fixture',
                             {'total_units': 5, 'batch_size': 2, 'unknown_total': True, 'empty_every': 3})
    assert runner.status(path)['total'] is None
    real = adapters.CounterFixture.produce

    def produce(self, cursor, rng):
        batch = real(self, cursor, rng)
        if batch.exhausted:
            raise RuntimeError('source error before exhaustion proof')
        return batch
    with monkeypatch.context() as m:
        m.setattr(adapters.CounterFixture, 'produce', produce)
        with pytest.raises(RuntimeError, match='source error'):
            runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'failed' and status['total'] is None and status['total_known'] is False
    assert not status['source_exhausted'] and status['counts'] == {'done': 5} and 'source error' in status['failure']
    cursor_before = runner.load_run2(path, False)['meta']['cursor']
    runner.inspect(path)
    report = runner.validate(path)
    assert not report['passed'] and 'source not exhausted' in report['errors']
    with pytest.raises(RuntimeError, match='finished-unvalidated'):
        runner.validate(path, write_report=True)
    runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'finished-unvalidated' and status['total'] == 5 and status['source_exhausted']
    assert runner.load_run2(path, False)['meta']['cursor']['next'] == cursor_before['next'] == 5
    assert runner.validate(path, write_report=True)['passed']


def test_producer_error_does_not_advance_cursor_or_rng(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'perr', 'counter-fixture', {'total_units': 6, 'batch_size': 2})
    real, calls = adapters.CounterFixture.produce, [0]

    def produce(self, cursor, rng):
        calls[0] += 1
        if calls[0] == 2:
            raise RuntimeError('transient source failure')
        return real(self, cursor, rng)
    with monkeypatch.context() as m:
        m.setattr(adapters.CounterFixture, 'produce', produce)
        with pytest.raises(RuntimeError, match='transient'):
            runner.execute(path)
    loaded = runner.load_run2(path, False)
    assert loaded['meta']['state'] == 'failed' and loaded['meta']['cursor'] == {'next': 2, 'calls': 1}
    assert len(loaded['records'].units) == 2
    runner.execute(path)
    assert runner.status(path)['counts'] == {'done': 6}


@pytest.mark.parametrize('patch', [
    "real = r.event\ncalls = [0]\n"
    "def event(db, kind, detail=''):\n    real(db, kind, detail)\n"
    "    if kind == 'produce':\n        calls[0] += 1\n        if calls[0] == 2: os._exit(99)\nr.event = event\n",
    "real = r.event\n"
    "def event(db, kind, detail=''):\n    real(db, kind, detail)\n"
    "    if kind == 'produce' and '\"n\":0' in detail: os._exit(99)\nr.event = event\n",
    "def run_unit(self, unit, hooks):\n    os._exit(99)\na.CounterFixture.run_unit = run_unit\n",
    "real = r.event\ncalls = [0]\n"
    "def event(db, kind, detail=''):\n    real(db, kind, detail)\n"
    "    if kind == 'unit-done':\n        calls[0] += 1\n        if calls[0] == 3: os._exit(99)\nr.event = event\n",
], ids=['before-batch-commit', 'empty-nonterminal-batch', 'after-batch-commit', 'between-units'])
def test_dynamic_producer_crash_neither_skips_nor_duplicates_inputs(tmp_path, counter_baseline, patch):
    path = runner.create_run(tmp_path, 'dyn', 'counter-fixture', COUNTER)
    run_child(path, patch)
    runner.execute(path)
    assert canon(path) == counter_baseline  # identical draws prove cursor and RNG state were restored together
    with runner.connection(path / 'state.sqlite', True) as db:
        keys = [r[0] for r in db.execute('select id from units')]
    assert len(keys) == len(set(keys)) == 9
    assert runner.validate(path)['passed']


def test_batches_commit_cursor_and_rng_atomically_with_units(tmp_path):
    path = runner.create_run(tmp_path, 'atomic', 'counter-fixture', {'total_units': 5, 'batch_size': 2})
    run_child(path, "real = r.event\ndef event(db, kind, detail=''):\n"
                    "    if kind == 'produce': os._exit(99)\n    real(db, kind, detail)\nr.event = event\n")
    sql(path, 'select count(*) from units')  # a writable open lets SQLite roll back any hot journal
    loaded = runner.load_run2(path, False)  # killed before the first batch committed
    assert len(loaded['records'].units) == 0 and loaded['meta']['cursor'] == {'next': 0, 'calls': 0}
    adapter = adapters.CounterFixture()
    plan = adapter.describe({'total_units': 5, 'batch_size': 2})
    assert loaded['meta']['rng'] == plan.initial_rng
    runner.execute(path)
    assert runner.load_run2(path, False)['meta']['rng'] != plan.initial_rng


def test_fixture_hard_caps_enforced_at_start_and_by_coordinator(tmp_path, monkeypatch):
    for config in ({**PILOT, 'atlas': {'min_n': 2, 'max_n': 4}}, {**PILOT, 'random': {'count': 6, 'n_max': 5}},
                   {**PILOT, 'random': {'count': 2, 'n_min': 4, 'n_max': 6}}, {**PILOT, 'settings': [S1, S2, S1 | {'discount': {'family': 'exponential', 'delta': '1/4'}},
                                                                  S2 | {'discount': {'family': 'harmonic'}},
                                                                  {'quantifier': {'family': 'power', 'p': '3'}, 'discount': {'family': 'harmonic'}}]},
                   {**PILOT, 'max_witnesses': 11}):
        with pytest.raises(ValueError, match='cap'):
            runner.create_run(tmp_path, 'cap', 'pilot-fixture', config)
    with pytest.raises(ValueError):
        runner.create_run(tmp_path, 'cap', 'counter-fixture', {'total_units': 65})
    assert list(tmp_path.iterdir()) == []
    import dataclasses
    small = dataclasses.replace(adapters.REGISTRY[('counter-fixture', '1', adapters.CONTRACT_VERSION)],
                                caps={'max_units': 3, 'max_artifact_bytes': 1 << 20})
    registry = dict(adapters.REGISTRY)
    registry[small.key] = small
    monkeypatch.setattr(adapters, 'REGISTRY', registry)
    with pytest.raises(ValueError, match='cap'):
        runner.create_run(tmp_path, 'cap', 'counter-fixture', {'total_units': 5})
    path = runner.create_run(tmp_path, 'cap', 'counter-fixture', {'total_units': 5, 'unknown_total': True})
    assert json.loads((path / 'manifest.json').read_text())['adapter']['caps']['max_units'] == 3
    with pytest.raises(RuntimeError, match='size cap'):
        runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'failed' and status['produced'] <= 3 and 'size cap' in status['failure']


@pytest.mark.parametrize('bad', ['duplicate', 'cursor', 'empty-stuck', 'key', 'reemit'])
def test_invalid_batches_fail_the_run_without_committing(tmp_path, monkeypatch, bad):
    path = runner.create_run(tmp_path, 'badbatch', 'counter-fixture', {'total_units': 4, 'batch_size': 2})
    real = adapters.CounterFixture.produce

    def produce(self, cursor, rng):
        batch = real(self, cursor, rng)
        if bad == 'duplicate':
            return adapters.Batch(batch.units + batch.units[:1], batch.next_cursor, batch.next_rng, False)
        if bad == 'cursor':
            return adapters.Batch(batch.units, {'nan': float('nan')}, batch.next_rng, False)
        if bad == 'empty-stuck':
            return adapters.Batch((), cursor, rng, False)
        if bad == 'key':
            unit = adapters.Unit('not-a-key', batch.units[0].payload)
            return adapters.Batch((unit,), batch.next_cursor, batch.next_rng, False)
        if cursor['next'] >= 2:
            existing = runner.load_run2(path, False)['records'].units[0]['key']
            return adapters.Batch((adapters.Unit(existing, {'x': 1}),), batch.next_cursor, batch.next_rng, False)
        return batch
    monkeypatch.setattr(adapters.CounterFixture, 'produce', produce)
    with pytest.raises(RuntimeError, match='producer|empty nonterminal'):
        runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'failed' and status['produced'] <= 2
    runner.inspect(path)


def test_invalid_unit_outcome_becomes_failed_not_success(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'badout', 'counter-fixture', {'total_units': 4})

    def run_unit(self, unit, hooks):
        index = unit.payload['index']
        if index == 0:
            return adapters.Outcome('done', {'x': float('nan')})
        if index == 1:
            return adapters.Outcome('done', {1: 'non-string key'})
        if index == 2:
            return adapters.Outcome('negative', {})
        return adapters.Outcome('done', {'ok': (1, 2)})
    monkeypatch.setattr(adapters.CounterFixture, 'run_unit', run_unit)
    runner.execute(path)
    status = runner.status(path)
    assert status['outcomes'] == {'done': 0, 'unresolved': 0, 'failed': 4}
    with runner.connection(path / 'state.sqlite', True) as db:
        reasons = [r[0] for r in db.execute('select reason from units')]
    assert all('invalid outcome' in r for r in reasons)
    assert not runner.validate(path)['passed']


def test_interrupted_adapter_unit_is_replayed_not_committed(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'intr', 'counter-fixture', {'total_units': 3, 'batch_size': 1})
    real, calls = adapters.CounterFixture.run_unit, [0]

    def run_unit(self, unit, hooks):
        calls[0] += 1
        if calls[0] == 2:
            raise adapters.Interrupted()
        return real(self, unit, hooks)
    monkeypatch.setattr(adapters.CounterFixture, 'run_unit', run_unit)
    runner.execute(path)
    assert runner.status(path)['counts'] == {'done': 3}
    assert attempts_over_one(path) == 1 and runner.validate(path)['passed']


# --- workers, CLI ------------------------------------------------------------------------------

def test_worker_count_above_one_is_refused_everywhere(tmp_path):
    with pytest.raises(RuntimeError, match='worker count'):
        runner.create_run(tmp_path, 'w', 'counter-fixture', {'total_units': 2}, workers=2)
    assert list(tmp_path.iterdir()) == []
    cfg = write_config(tmp_path, {'total_units': 2})
    code, out, err = cli(tmp_path / 'runs', 'start', '--run-id', 'w', '--kind', 'counter-fixture', '--config', cfg,
                         '--workers', '2')
    assert code == 1 and not out and 'worker count' in json.loads(err)['error']
    assert not (tmp_path / 'runs' / 'w').exists()
    path = runner.create_run(tmp_path, 'w', 'counter-fixture', {'total_units': 2})
    code, out, err = cli(tmp_path, 'resume', '--run-id', 'w', '--workers', '2')
    assert code == 1 and 'worker count' in json.loads(err)['error']
    assert runner.status(path)['state'] == 'created'
    manifest = json.loads((path / 'manifest.json').read_text())
    assert manifest['operational']['workers'] == 1
    manifest['operational']['workers'] = 2
    (path / 'manifest.json').write_text(json.dumps(manifest))
    with pytest.raises(RuntimeError):
        runner.execute(path)


def test_unit_delay_is_a_fixture_only_option(tmp_path):
    with pytest.raises(RuntimeError, match='fixture-only'):
        runner.create_run(tmp_path, 'd', 'pilot', PILOT, unit_delay=1)
    with pytest.raises(ValueError):
        runner.create_run(tmp_path, 'd', 'counter-fixture', {'total_units': 1}, unit_delay=-1)


def test_cli_start_validate_write_report_list_and_research_refusal(tmp_path):
    cfg = write_config(tmp_path, {'total_units': 4, 'unresolved_indices': [2]})
    root = tmp_path / 'runs'
    code, out, err = cli(root, 'start', '--run-id', 'ok', '--kind', 'counter-fixture', '--config', cfg)
    assert code == 0, err
    assert json.loads(out)['state'] == 'finished-unvalidated'
    code, out, err = cli(root, 'validate', '--run-id', 'ok')
    assert code == 0 and json.loads(out)['passed'] and not (root / 'ok' / 'validation.json').exists()
    code, out, err = cli(root, 'validate', '--run-id', 'ok', '--write-report')
    assert code == 0 and json.loads(out)['complete'] is False  # the report computed before the transition
    assert runner.status(root / 'ok')['state'] == 'complete'
    runner.create(root, 'legacy', 1)
    code, out, err = cli(root, 'list')
    states = {e['run_id']: e['state'] for e in json.loads(out)}
    assert code == 0 and states == {'ok': 'complete', 'legacy': 'created'}
    code, out, err = cli(root, 'validate', '--run-id', 'legacy', '--write-report')
    assert code == 1 and 'adapter-based' in json.loads(err)['error']
    code, out, err = cli(root, 'start', '--run-id', 'research', '--kind', 'pilot',
                         '--config', write_config(tmp_path, PILOT, 'pilot.json'))
    # The gate location is fixed in code, so the CLI outcome must follow the real admission verdict:
    # refused (no stub run) without a valid gate, admitted (a real tiny run in tmp) with one.
    if adapters.admit(adapters.resolve('pilot'), runner.environment()).admitted:
        assert code == 0, err
        assert (root / 'research').exists()
    else:
        assert code == 1 and not out and 'admission refused' in json.loads(err)['error']
        assert not (root / 'research').exists()
    code, out, err = cli(root, 'start', '--run-id', 'x', '--kind', 'counter-fixture')
    assert code == 2 and 'config' in json.loads(err)['error']
    code, out, err = cli(root, 'start', '--run-id', 'x', '--kind', 'counter-fixture', '--config', cfg, '--count', '3')
    assert code == 2


def test_events_and_attempt_history_corruption_rejected(tmp_path):
    path = runner.create_run(tmp_path, 'events', 'counter-fixture', {'total_units': 3})
    runner.execute(path)
    snapshot = (path / 'state.sqlite').read_bytes()
    for mutation in ("delete from events where kind='produce'", "delete from events where kind='unit-start'",
                     "delete from events where kind='resume'", "update units set attempts=3 where seq=1",
                     "delete from events where kind='finished-unvalidated'",
                     "update events set kind='complete' where kind='finished-unvalidated'",
                     "insert into events(time,kind,detail) select max(time),'produce','{\"n\":1,\"exhausted\":false}' from events"):
        (path / 'state.sqlite').write_bytes(snapshot)
        sql(path, mutation)
        with pytest.raises(RuntimeError):
            runner.inspect(path)
