"""Hardening tests for the schema-2 coordinator: cursor/RNG integrity, independent re-evaluation, bounded
retry of failed units, atomic start, pause-request binding, provenance shape, streaming, derived-file
repair, monitor restart, write-failure injection and bounded replay.

Fixture kinds only, in pytest temporary directories; no research run.  Fault injection monkeypatches
the code under test or a child process.
"""
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import time
import tracemalloc

import pytest

from fuzzy_closeness import adapters, runner
from test_runner_adapters import (CLI, PILOT, PILOT_UNITS, SRC, attempts_over_one, canon, cli, pause_after,
                                  run_child, spawn, sql, wait_for, write_config)


@pytest.fixture(scope='module')
def baseline(tmp_path_factory):
    root = tmp_path_factory.mktemp('hardening-baseline')
    path = runner.create_run(root, 'pilot', 'pilot-fixture', PILOT)
    runner.execute(path)
    return canon(path)


def finished_counter(tmp_path, name='c', total=6, **config):
    path = runner.create_run(tmp_path, name, 'counter-fixture', {'total_units': total, **config})
    runner.execute(path)
    return path


def meta_set(path, key, value):
    sql(path, ("update meta set value=? where key=?", (json.dumps(value), key)))


# --- F1: cursor and RNG state ---------------------------------------------------------------------------

BAD_CURSORS = ['garbage', 0, None, [], {}, {'next': '0', 'calls': 0}, {'next': 0}, {'next': 6, 'calls': 0, 'x': 1},
               {'next': True, 'calls': 0}, [1, 2]]
BAD_RNGS = [None, 0, 'x', [], {}, [3, [1, 2], None], [3, 'x', None], {'a': 1}]


@pytest.mark.parametrize('field, value', [('cursor', v) for v in BAD_CURSORS] + [('rng', v) for v in BAD_RNGS],
                         ids=lambda v: str(v)[:20])
def test_garbage_cursor_or_rng_never_validates_completes_or_tracebacks(tmp_path, field, value):
    path = finished_counter(tmp_path)
    meta_set(path, field, value)
    with pytest.raises(RuntimeError, match='cursor|RNG'):
        runner.inspect(path)
    report = runner.validate(path)
    assert not report['passed'] and report['integrity'] == 'failed'
    with pytest.raises(RuntimeError):
        runner.validate(path, write_report=True)
    assert runner.status(path)['state'] == 'finished-unvalidated' and not (path / 'validation.json').exists()
    code, out, err = cli(tmp_path, 'validate', '--run-id', 'c', '--write-report')
    assert code == 1 and not out and 'Traceback' not in err and json.loads(err)['error']


@pytest.mark.parametrize('field, value', [('cursor', 0), ('cursor', 'x'), ('rng', 0), ('rng', [3, [1], None])])
def test_resume_with_corrupt_cursor_or_rng_is_a_controlled_error_that_changes_nothing(tmp_path, field, value):
    path = runner.create_run(tmp_path, 'r', 'counter-fixture', {'total_units': 4})
    meta_set(path, field, value)
    code, out, err = cli(tmp_path, 'resume', '--run-id', 'r')
    assert code == 1 and not out and 'Traceback' not in err
    assert 'cursor' in json.loads(err)['error'] or 'RNG' in json.loads(err)['error']
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute("select value from meta where key='state'").fetchone()[0] == '"created"'
        assert db.execute('select count(*) from units').fetchone()[0] == 0


def test_well_formed_but_wrong_cursor_is_refused_before_any_work(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'pos', 'pilot-fixture', PILOT)
    with monkeypatch.context() as m:
        pause_after(m, path, 4)
        runner.execute(path)
    assert runner.status(path)['state'] == 'paused'
    before = canon(path)
    meta_set(path, 'cursor', {'pos': 5})  # right shape, skips two graphs
    with pytest.raises(RuntimeError, match='cursor'):
        runner.execute(path)
    assert canon(path) == before and runner.status(path)['state'] == 'paused'
    report = runner.validate(path)
    assert not report['passed'] and any('cursor' in e for e in report['errors'])


def test_counter_fixture_rng_position_is_checked_against_the_committed_units(tmp_path):
    path = finished_counter(tmp_path, total=5)
    state = json.loads(sqlite3.connect(path / 'state.sqlite').execute("select value from meta where key='rng'").fetchone()[0])
    state[1][0] = (state[1][0] + 1) % (2 ** 32)  # same shape, different next word
    meta_set(path, 'rng', state)
    runner.inspect(path)  # shape is fine; the semantic check belongs to the adapter
    report = runner.validate(path)
    assert not report['passed'] and any('RNG' in e for e in report['errors'])
    assert not runner.validate(path, write_report=True)['passed']  # a failing report, never completion
    assert runner.status(path)['state'] == 'finished-unvalidated'


def test_producer_exception_on_state_it_cannot_read_becomes_a_producer_error(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'prod', 'counter-fixture', {'total_units': 4})

    def produce(self, cursor, rng):
        return cursor['no-such-key']
    monkeypatch.setattr(adapters.CounterFixture, 'produce', produce)
    with pytest.raises(runner.ProducerError, match='KeyError'):
        runner.execute(path)
    assert runner.status(path)['state'] == 'failed'


# --- F3: independent re-evaluation ----------------------------------------------------------------------

def rewrite_result_consistently(path, mutate):
    """A forger with write access to the database and artifacts who keeps every hash coherent."""
    with runner.connection(path / 'state.sqlite') as db:
        row = db.execute("select seq,id,result,artifacts from units where seq=3").fetchone()
        result = json.loads(row['result'])
        mutate(result)
        text = runner.canonical(result)
        digest = hashlib.sha256(text.encode()).hexdigest()
        refs = json.loads(row['artifacts'])
        for ref in refs:
            if ref['name'] == 'result.json':
                ref['sha256'], ref['size'] = digest, len(text)
        with db:
            db.execute('update units set result=?,result_sha256=?,artifacts=? where seq=3',
                       (text, digest, runner.canonical(refs)))
    (path / f"artifacts/{row['id']}.result.json").write_bytes(text.encode())


def test_coherently_rewritten_result_hash_and_artifact_is_caught_by_reevaluation(tmp_path):
    path = runner.create_run(tmp_path, 'forged', 'pilot-fixture', PILOT)
    runner.execute(path)

    def mutate(result):
        result['diagnostics']['reversal']['true'] += 3
        result['diagnostics']['reversal']['false'] -= 3
    rewrite_result_consistently(path, mutate)
    runner.inspect(path)  # every checksum and count is coherent, so integrity alone cannot see it
    report = runner.validate(path)
    assert not report['passed'] and any('independent re-evaluation' in e for e in report['errors'])
    written = runner.validate(path, write_report=True)
    assert not written['passed'] and runner.status(path)['state'] == 'finished-unvalidated'


def test_validation_reevaluates_every_unit_but_resume_does_not(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'full', 'pilot-fixture', PILOT)
    calls = []
    real = adapters.pilot.evaluate_unit

    def counting(unit, **kw):
        calls.append(1)
        return real(unit, **kw)
    monkeypatch.setattr(adapters.pilot, 'evaluate_unit', counting)
    runner.execute(path)
    assert len(calls) == PILOT_UNITS
    del calls[:]
    report = runner.validate(path)
    assert report['passed'] and len(calls) == PILOT_UNITS
    assert report['adapter_validation']['notes']['units_reevaluated'] == PILOT_UNITS
    assert report['adapter_validation']['notes']['recompute_mode'] == 'full'
    # a paused run resumes without re-evaluating its committed units
    path2 = runner.create_run(tmp_path, 'full2', 'pilot-fixture', PILOT)
    with monkeypatch.context() as m:
        pause_after(m, path2, 5)
        runner.execute(path2)
    del calls[:]
    runner.inspect(path2)
    with monkeypatch.context() as m:
        m.setattr(adapters.PilotFixture, 'recompute', lambda *a: (_ for _ in ()).throw(AssertionError('deep')))
        runner.execute(path2)
    assert len(calls) == PILOT_UNITS - 5


def test_recompute_reads_the_persisted_graph_not_a_regenerated_one(tmp_path):
    path = runner.create_run(tmp_path, 'persist', 'pilot-fixture', PILOT)
    runner.execute(path)
    loaded = runner.load_run2(path, False)
    adapter = adapters.PilotFixture()
    plan = adapter.describe(loaded['manifest']['config'])
    assert not adapter.recompute(plan, loaded['records']).errors
    import dataclasses
    blind = dataclasses.replace(loaded['records'], read_input=None)
    assert adapter.recompute(plan, blind).errors
    unreadable = dataclasses.replace(loaded['records'], read_input=lambda ref: b'{}')
    assert adapter.recompute(plan, unreadable).errors


# --- F6: bounded, logged retry of failed units ----------------------------------------------------------

def failed_key(path):
    with runner.connection(path / 'state.sqlite', True) as db:
        return db.execute("select id from units where state='failed'").fetchone()[0]


def flaky(monkeypatch, fail_times):
    """CounterFixture unit 2 raises the first ``fail_times`` times it runs."""
    real, seen = adapters.CounterFixture.run_unit, [0]

    def run_unit(self, unit, hooks):
        if unit.payload['index'] == 2:
            seen[0] += 1
            if seen[0] <= fail_times:
                raise RuntimeError(f'transient failure {seen[0]}')
        return real(self, unit, hooks)
    monkeypatch.setattr(adapters.CounterFixture, 'run_unit', run_unit)
    return seen


def test_retry_failed_preserves_history_and_failed_units_block_until_resolved(tmp_path, monkeypatch):
    flaky(monkeypatch, 1)
    path = runner.create_run(tmp_path, 'retry', 'counter-fixture', {'total_units': 5})
    runner.execute(path)
    assert runner.status(path)['outcomes'] == {'done': 4, 'unresolved': 0, 'failed': 1}
    assert not runner.validate(path)['passed']
    with pytest.raises(RuntimeError, match='unit'):
        runner.retry_failed(path, keys=['0' * 64])
    key = failed_key(path)
    failed_files = sorted(p.name for p in (path / 'artifacts').iterdir() if p.name.startswith(key))
    assert runner.retry_failed(path, reason='transient') == 1
    status = runner.status(path)
    assert status['state'] == 'paused' and status['outcomes']['failed'] == 0 and status['counts']['pending'] == 1
    runner.inspect(path)
    assert not runner.validate(path)['passed']  # not finished
    runner.execute(path)
    assert runner.status(path)['state'] == 'finished-unvalidated'
    report = runner.validate(path, write_report=True)
    assert report['passed'] and runner.status(path)['state'] == 'complete'
    runner.inspect(path)
    with runner.connection(path / 'state.sqlite', True) as db:
        row = db.execute("select attempts,retries,state from units where id=?", (key,)).fetchone()
        history = [json.loads(r[0]) for r in db.execute("select detail from events where kind='unit-retry'")]
    assert tuple(row) == (2, 1, 'done')
    assert len(history) == 1 and history[0]['previous']['outcome'] == 'failed'
    assert 'transient failure 1' in history[0]['previous']['reason'] and history[0]['operator_reason'] == 'transient'
    for old in history[0]['previous']['artifacts']:  # the failed attempt's files are still on disk, intact
        assert hashlib.sha256((path / old['path']).read_bytes()).hexdigest() == old['sha256']
    assert set(failed_files) <= {p.name for p in (path / 'artifacts').iterdir()}
    assert (path / 'artifacts' / f'{key}.r1.result.json').is_file()
    assert report['coverage']['failed'] == 0


def test_retry_bound_state_and_history_integrity(tmp_path, monkeypatch):
    flaky(monkeypatch, 99)
    path = runner.create_run(tmp_path, 'bound', 'counter-fixture', {'total_units': 4})
    runner.execute(path)
    for attempt in range(runner.MAX_UNIT_RETRIES):
        runner.retry_failed(path)
        runner.execute(path)
        assert runner.status(path)['outcomes']['failed'] == 1 and runner.status(path)['state'] == 'finished-unvalidated'
        runner.inspect(path)
    with pytest.raises(RuntimeError, match='retry bound'):
        runner.retry_failed(path)
    assert runner.status(path)['state'] == 'finished-unvalidated'
    report = runner.validate(path, write_report=True)
    assert not report['passed'] and runner.status(path)['state'] == 'finished-unvalidated'
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute("select attempts,retries from units where state='failed'").fetchone()[:] == (4, 3)
    # deleting a retry event, or a preserved failed-attempt artifact, is detected
    snapshot = (path / 'state.sqlite').read_bytes()
    sql(path, "delete from events where kind='unit-retry' and detail like '%\"retry\":2%'")
    with pytest.raises(RuntimeError):
        runner.inspect(path)
    (path / 'state.sqlite').write_bytes(snapshot)
    runner.inspect(path)
    (path / 'artifacts' / f'{failed_key(path)}.result.json').write_bytes(b'x')  # attempt 1's preserved file
    with pytest.raises(RuntimeError, match='corrupt'):
        runner.inspect(path)


def test_retry_failed_is_refused_in_the_wrong_state_or_without_failures(tmp_path, monkeypatch):
    path = finished_counter(tmp_path, 'nofail', total=3)
    with pytest.raises(RuntimeError, match='no failed units'):
        runner.retry_failed(path)
    runner.validate(path, write_report=True)
    with pytest.raises(RuntimeError, match='paused or finished'):
        runner.retry_failed(path)
    created = runner.create_run(tmp_path, 'fresh', 'counter-fixture', {'total_units': 3})
    with pytest.raises(RuntimeError, match='paused or finished'):
        runner.retry_failed(created)
    with pytest.raises(RuntimeError, match='adapter-based'):
        runner.retry_failed(runner.create(tmp_path, 'legacy', 1))


def test_retried_unit_killed_midway_is_replayed_and_history_still_validates(tmp_path, monkeypatch):
    flaky(monkeypatch, 1)
    path = runner.create_run(tmp_path, 'kill', 'counter-fixture', {'total_units': 5})
    runner.execute(path)
    runner.retry_failed(path)
    monkeypatch.undo()
    run_child(path, "def run_unit(self, unit, hooks):\n    os._exit(99)\na.CounterFixture.run_unit = run_unit\n")
    assert runner.status(path)['state'] == 'stale/unknown'
    runner.execute(path)
    report = runner.validate(path, write_report=True)
    assert report['passed'] and report['coverage']['replay']['max_replays_per_unit'] == 1


def test_cli_retry_failed_reports_json_and_refuses_unknown_units(tmp_path, monkeypatch):
    cfg = write_config(tmp_path, {'total_units': 4, 'raise_indices': [1]})
    root = tmp_path / 'runs'
    code, out, err = cli(root, 'start', '--run-id', 'x', '--kind', 'counter-fixture', '--config', cfg)
    assert code == 0 and json.loads(out)['outcomes']['failed'] == 1
    code, out, err = cli(root, 'retry-failed', '--run-id', 'x', '--unit', 'f' * 64)
    assert code == 1 and 'not a failed unit' in json.loads(err)['error']
    code, out, err = cli(root, 'retry-failed', '--run-id', 'x', '--reason', 'try again')
    assert code == 0 and json.loads(out)['retried'] == 1 and json.loads(out)['state'] == 'paused'


# --- F7: atomic start -----------------------------------------------------------------------------------

@pytest.mark.parametrize('patch', [
    "real = r.atomic\n"
    "def atomic(p, d):\n    real(p, d)\n    if str(p).endswith('manifest.json'): os._exit(99)\nr.atomic = atomic\n",
    "real = r.setmeta\n"
    "def setmeta(db, k, v):\n    os._exit(99)\nr.setmeta = setmeta\n",
    "real = r.event\n"
    "def event(db, kind, detail=''):\n    real(db, kind, detail)\n    os._exit(99)\nr.event = event\n",
    "def publish(s, d):\n    os._exit(99)\nr.publish_dir_noreplace = publish\n",
], ids=['after-manifest', 'inside-first-meta-transaction', 'after-created-event', 'before-publication'])
def test_kill_during_start_never_poisons_the_run_id(tmp_path, patch):
    code = ('import os,sys\nfrom fuzzy_closeness import runner as r\n' + patch +
            "r.create_run(sys.argv[1], 'poisoned', 'counter-fixture', {'total_units': 3})\n")
    proc = subprocess.run([sys.executable, '-c', code, str(tmp_path)], env={**os.environ, 'PYTHONPATH': str(SRC)},
                          capture_output=True, text=True, timeout=60)
    assert proc.returncode == 99, proc.stderr
    assert not (tmp_path / 'poisoned').exists()  # the ID was never published
    leftovers = [p.name for p in tmp_path.iterdir()]
    assert leftovers and all(n.startswith(runner.STAGE_PREFIX) for n in leftovers)
    code_, out, err = cli(tmp_path, 'list')
    assert code_ == 0 and [e['state'] for e in json.loads(out)] == ['abandoned-staging']
    path = runner.create_run(tmp_path, 'poisoned', 'counter-fixture', {'total_units': 3})  # same ID works
    runner.execute(path)
    assert runner.validate(path, write_report=True)['passed']
    assert len(list(tmp_path.glob(runner.STAGE_PREFIX + '*'))) == 1  # evidence of the killed start is kept


def test_kill_after_publication_leaves_a_complete_resumable_run(tmp_path):
    code = ('import os,sys\nfrom fuzzy_closeness import runner as r\n'
            "real = r.sync_directory\nstate = {'published': False}\n"
            "orig = r.publish_dir_noreplace\n"
            "def publish(s, d):\n    orig(s, d)\n    state['published'] = True\nr.publish_dir_noreplace = publish\n"
            "def sync(p):\n    real(p)\n    if state['published']: os._exit(99)\nr.sync_directory = sync\n"
            "r.create_run(sys.argv[1], 'late', 'counter-fixture', {'total_units': 3})\n")
    proc = subprocess.run([sys.executable, '-c', code, str(tmp_path)], env={**os.environ, 'PYTHONPATH': str(SRC)},
                          capture_output=True, text=True, timeout=60)
    assert proc.returncode == 99, proc.stderr
    path = tmp_path / 'late'
    assert runner.status(path)['state'] == 'created'
    runner.execute(path)
    assert runner.validate(path, write_report=True)['passed']


def test_failure_during_start_removes_only_its_own_stage_and_frees_the_id(tmp_path, monkeypatch):
    def fail(target, data):
        raise OSError('injected manifest write failure')
    with monkeypatch.context() as m:
        m.setattr(runner, 'atomic', fail)
        with pytest.raises(OSError, match='injected'):
            runner.create_run(tmp_path, 'free', 'counter-fixture', {'total_units': 2})
    assert list(tmp_path.iterdir()) == []
    runner.create_run(tmp_path, 'free', 'counter-fixture', {'total_units': 2})
    with pytest.raises(FileExistsError):
        runner.create_run(tmp_path, 'free', 'counter-fixture', {'total_units': 2})


# --- F8: provenance shape -------------------------------------------------------------------------------

def rebind(path, mutate):
    manifest = json.loads((path / 'manifest.json').read_text())
    mutate(manifest)
    raw = (runner.canonical(manifest) + '\n').encode()
    (path / 'manifest.json').write_bytes(raw)
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, 'manifest_hash', runner.digest(raw))


@pytest.mark.parametrize('mutate', [
    lambda m: m.update(admission=None),
    lambda m: m['admission'].pop('decision_id'),
    lambda m: m['admission'].update(decision_id='forged'),
    lambda m: m.update(git=5),
    lambda m: m['git'].update(revision=7),
    lambda m: m['git'].update(extra='x'),
    lambda m: m.update(cwd=3),
    lambda m: m.update(command='run'),
    lambda m: m.update(command=[1, 2]),
    lambda m: m.update(parent={'run_id': 'x'}),
    lambda m: m.update(parent='nope'),
    lambda m: m.update(input_hashes={'a': 'short'}),
    lambda m: m.update(input_hashes=[]),
    lambda m: m.update(task_id='S2'),
    lambda m: m.update(journal='WAL'),
    lambda m: m.update(synchronous='OFF'),
], ids=[f'm{i}' for i in range(16)])
def test_provenance_fields_are_shape_checked_even_when_the_database_hash_is_rebound(tmp_path, mutate):
    path = finished_counter(tmp_path)
    rebind(path, mutate)
    for call in (runner.inspect, runner.execute, runner.status, runner.validate,
                 lambda p: runner.validate(p, write_report=True)):
        with pytest.raises(RuntimeError):
            call(path)
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute("select value from meta where key='state'").fetchone()[0] == '"finished-unvalidated"'
    assert not (path / 'validation.json').exists()


def test_failure_reason_and_done_unit_reason_text_cannot_ride_along(tmp_path):
    path = finished_counter(tmp_path)
    snapshot = (path / 'state.sqlite').read_bytes()
    meta_set(path, 'failure', '')
    with pytest.raises(RuntimeError, match='failure'):
        runner.inspect(path)
    (path / 'state.sqlite').write_bytes(snapshot)
    sql(path, "update units set reason='arbitrary note' where seq=1")
    with pytest.raises(RuntimeError, match='reason'):
        runner.inspect(path)


def test_parent_link_is_recorded_validated_and_shape_checked(tmp_path):
    first = finished_counter(tmp_path, 'first', total=2)
    second = runner.create_run(tmp_path, 'second', 'counter-fixture', {'total_units': 2}, parent='first')
    link = json.loads((second / 'manifest.json').read_text())['parent']
    assert link['run_id'] == 'first' and link['manifest_sha256'] == hashlib.sha256((first / 'manifest.json').read_bytes()).hexdigest()
    runner.execute(second)
    runner.inspect(second)
    with pytest.raises(FileNotFoundError):
        runner.create_run(tmp_path, 'third', 'counter-fixture', {'total_units': 2}, parent='missing')
    with pytest.raises(ValueError, match='different adapter'):
        runner.create_run(tmp_path, 'fourth', 'pilot-fixture', PILOT, parent='first')
    assert not (tmp_path / 'third').exists() and not (tmp_path / 'fourth').exists()


# --- F9: stale pause requests ---------------------------------------------------------------------------

STALE = [b'pause\n', b'garbage', json.dumps({'run_id': 'p', 'owner': {'host': 'h', 'boot': 'b', 'pid': 1, 'start': '1'},
                                             'sequence': 3}).encode(),
         json.dumps({'run_id': 'other', 'owner': None, 'sequence': 0}).encode()]


@pytest.mark.parametrize('request_bytes', STALE, ids=['legacy', 'garbage', 'old-session', 'other-run'])
def test_stale_pause_request_does_not_pause_a_fresh_resume(tmp_path, request_bytes):
    path = runner.create_run(tmp_path, 'p', 'counter-fixture', {'total_units': 5})
    (path / 'pause.request').write_bytes(request_bytes)
    runner.execute(path)
    assert runner.status(path)['state'] == 'finished-unvalidated' and runner.status(path)['counts'] == {'done': 5}
    assert not (path / 'pause.request').exists()


def test_request_written_for_this_session_still_pauses(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'p', 'counter-fixture', {'total_units': 6, 'batch_size': 1})
    with monkeypatch.context() as m:
        pause_after(m, path, 2, adapters.CounterFixture)
        runner.execute(path)
    assert runner.status(path)['state'] == 'paused' and not (path / 'pause.request').exists()
    runner.request_pause(path, {**runner.status(path), 'owner': runner.identity(), 'last_event': 1})
    assert json.loads((path / 'pause.request').read_text())['run_id'] == 'p'
    runner.execute(path)  # that request names an owner that is not this new session
    assert runner.status(path)['state'] == 'finished-unvalidated'


def test_request_from_an_earlier_session_of_the_same_process_is_stale_by_sequence(tmp_path, monkeypatch):
    flaky(monkeypatch, 1)
    path = runner.create_run(tmp_path, 'late', 'counter-fixture', {'total_units': 4})
    runner.execute(path)
    # a pause that raced the finish: same owner identity (this process), but an older event sequence
    runner.request_pause(path, {**runner.status(path), 'owner': runner.identity()})
    assert (path / 'pause.request').exists()
    runner.retry_failed(path)
    runner.execute(path)
    assert runner.status(path)['state'] == 'finished-unvalidated' and not (path / 'pause.request').exists()


# --- F10: streaming -------------------------------------------------------------------------------------

def test_units_are_streamed_in_pages_and_equal_the_unpaged_result(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'paged', 'pilot-fixture', PILOT)
    runner.execute(path)
    full = list(runner.load_run2(path, True)['records'].units)
    monkeypatch.setattr(runner, 'PAGE', 3)
    loaded = runner.load_run2(path, True)
    assert isinstance(loaded['records'].units, runner.UnitStream) and len(loaded['records'].units) == PILOT_UNITS
    assert list(loaded['records'].units) == full == [loaded['records'].units[i] for i in range(PILOT_UNITS)]
    assert loaded['records'].units[-1] == full[-1] and loaded['records'].units[2:5] == tuple(full[2:5])
    assert runner.validate(path)['passed']


def big_run(tmp_path, monkeypatch, count, pad):
    """A consistent paused run with ``count`` pending units, written by SQL (no unit is evaluated)."""
    small = adapters.REGISTRY[('counter-fixture', '1', adapters.CONTRACT_VERSION)]
    import dataclasses
    registry = dict(adapters.REGISTRY)
    registry[small.key] = dataclasses.replace(small, caps={'max_units': 10 ** 6, 'max_artifact_bytes': 1 << 20})
    monkeypatch.setattr(adapters, 'REGISTRY', registry)
    path = runner.create_run(tmp_path, 'big', 'counter-fixture', {'total_units': 64, 'unknown_total': True})
    with runner.connection(path / 'state.sqlite') as db:
        with db:
            for i in range(count):
                payload = runner.canonical({'index': i, 'pad': 'x' * pad})
                key = hashlib.sha256(str(i).encode()).hexdigest()
                db.execute('insert into units(id,payload,payload_sha256,inputs,state) values(?,?,?,?,?)',
                           (key, payload, hashlib.sha256(payload.encode()).hexdigest(), '[]', 'pending'))
            runner.setmeta(db, 'counters', {'produced': count, 'done': 0, 'unresolved': 0, 'failed': 0})
            runner.setmeta(db, 'owner', None)
            runner.setmeta(db, 'state', 'paused')
            runner.setmeta(db, 'heartbeat', runner.now())
            runner.event(db, 'resume', runner.canonical(adapters.EMPTY_ADMISSION))
            runner.event(db, 'produce', runner.canonical({'n': count, 'exhausted': False}))
            runner.event(db, 'paused')
    return path


def test_load_and_stream_memory_is_proportional_to_keys_not_to_records(tmp_path, monkeypatch):
    count, pad = 6000, 3000
    path = big_run(tmp_path, monkeypatch, count, pad)
    monkeypatch.setattr(runner, 'PAGE', 50)
    tracemalloc.start()
    loaded = runner.load_run2(path, False)
    _, load_peak = tracemalloc.get_traced_memory()
    tracemalloc.reset_peak()
    seen = sum(1 for _ in loaded['records'].units)
    _, stream_peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    assert seen == count
    raw_bytes = count * pad  # what holding every payload would cost, before Python object overhead
    assert load_peak < raw_bytes / 2 and stream_peak < raw_bytes / 20
    assert load_peak / count < 1500  # bytes per unit: the 189,168-unit grid extrapolates to under ~300 MB


# --- (a) events.jsonl export and derived-file repair ----------------------------------------------------

def db_events(path):
    with runner.connection(path / 'state.sqlite', True) as db:
        return [runner.event_line(r) for r in db.execute('select seq,time,kind,detail from events order by seq')]


def test_events_jsonl_mirrors_sqlite_during_and_after_a_run(tmp_path):
    path = runner.create_run(tmp_path, 'ev', 'pilot-fixture', PILOT)
    assert (path / 'events.jsonl').read_bytes() == b''.join(db_events(path))
    runner.execute(path)
    runner.validate(path, write_report=True)
    assert (path / 'events.jsonl').read_bytes() == b''.join(db_events(path))
    lines = [json.loads(l) for l in (path / 'events.jsonl').read_text().splitlines()]
    assert [l['seq'] for l in lines] == list(range(1, len(lines) + 1)) and lines[-1]['kind'] == 'complete'


@pytest.mark.parametrize('damage', ['partial-last-line', 'garbage-tail', 'truncated-mid-line', 'deleted', 'extra-lines',
                                    'wrong-last-line', 'zero-bytes'])
def test_damaged_events_jsonl_tail_is_rebuilt_from_sqlite(tmp_path, damage):
    path = finished_counter(tmp_path, total=5)
    target = path / 'events.jsonl'
    good = target.read_bytes()
    lines = good.splitlines(keepends=True)
    damaged = {
        'partial-last-line': good[:-10],
        'garbage-tail': good + b'\x00\xff not json {"seq": 99\n',
        'truncated-mid-line': b''.join(lines[:4]) + lines[4][:7],
        'deleted': None,
        'extra-lines': good + lines[-1].replace(b'"seq":', b'"seq":1000') ,
        'wrong-last-line': b''.join(lines[:-1]) + lines[-1].replace(b'finished-unvalidated', b'complete'),
        'zero-bytes': b'',
    }[damage]
    if damaged is None:
        target.unlink()
    else:
        target.write_bytes(damaged)
    runner.refresh_derived(path)
    assert target.read_bytes() == good == b''.join(db_events(path))


def test_middle_corruption_needs_the_full_verification_a_resume_performs(tmp_path):
    path = runner.create_run(tmp_path, 'mid', 'counter-fixture', {'total_units': 5, 'batch_size': 1})
    runner.execute(path)
    target = path / 'events.jsonl'
    good = target.read_bytes()
    lines = good.splitlines(keepends=True)
    target.write_bytes(b''.join(lines[:2]) + lines[2].replace(b'produce', b'prodXce') + b''.join(lines[3:]))
    runner.export_events(path)  # the cheap tail check cannot see it
    assert target.read_bytes() != good
    runner.export_events(path, full=True)
    assert target.read_bytes() == good


def test_resume_repairs_the_events_file_before_continuing(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'res', 'counter-fixture', {'total_units': 6, 'batch_size': 1})
    with monkeypatch.context() as m:
        pause_after(m, path, 2, adapters.CounterFixture)
        runner.execute(path)
    (path / 'events.jsonl').write_bytes(b'garbage')
    runner.execute(path)
    assert (path / 'events.jsonl').read_bytes() == b''.join(db_events(path))


def test_events_export_failure_is_best_effort_and_repaired_later(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'exp', 'pilot-fixture', PILOT)

    def fail(*a, **k):
        raise OSError('injected events export failure')
    with monkeypatch.context() as m:
        m.setattr(runner, 'export_events', fail)
        runner.execute(path)
    assert runner.status(path)['state'] == 'finished-unvalidated'
    assert (path / 'events.jsonl').read_bytes() != b''.join(db_events(path))
    assert runner.validate(path, write_report=True)['passed']
    assert runner.refresh_derived(path)['state'] == 'complete'
    assert (path / 'events.jsonl').read_bytes() == b''.join(db_events(path))


def test_events_jsonl_must_be_a_regular_file(tmp_path):
    path = finished_counter(tmp_path, total=2)
    (path / 'events.jsonl').unlink()
    (path / 'events.jsonl').symlink_to(path / 'manifest.json')
    with pytest.raises(OSError):
        runner.export_events(path)
    assert (path / 'manifest.json').read_bytes().startswith(b'{')


@pytest.mark.parametrize('damage', ['missing', 'garbage', 'stale', 'wrong-state'])
def test_status_rebuilds_a_missing_or_stale_progress_json_from_sqlite(tmp_path, damage):
    path = runner.create_run(tmp_path, 'prog', 'counter-fixture', {'total_units': 4, 'batch_size': 1})
    old = (path / 'progress.json').read_bytes()  # the snapshot written at creation
    runner.execute(path)
    runner.validate(path, write_report=True)
    target = path / 'progress.json'
    if damage == 'missing':
        target.unlink()
    elif damage == 'garbage':
        target.write_bytes(b'{"state": ')
    elif damage == 'stale':
        target.write_bytes(old)
    else:  # the audit's case: complete committed, killed before the snapshot
        target.write_bytes(old.replace(b'"created"', b'"finished-unvalidated"'))
    code, out, err = cli(tmp_path, 'status', '--run-id', 'prog')
    assert code == 0 and json.loads(out)['state'] == 'complete'
    rebuilt = json.loads(target.read_text())
    assert rebuilt['state'] == 'complete' and rebuilt['last_event'] == runner.status(path)['last_event']
    # --no-repair is read-only
    target.unlink()
    code, out, err = cli(tmp_path, 'status', '--run-id', 'prog', '--no-repair')
    assert code == 0 and not target.exists()


# --- (b) monitor restart ---------------------------------------------------------------------------------

def read_json_line(proc, timeout=15):
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        line = proc.stdout.readline()
        if line:
            return json.loads(line)
    raise AssertionError('monitor produced no line')


def test_monitor_restart_during_active_work_and_after_a_kill(tmp_path):
    cfg = write_config(tmp_path, {'total_units': 24, 'batch_size': 2})
    root = tmp_path / 'runs'
    worker = spawn(root, 'start', '--run-id', 'mon', '--kind', 'counter-fixture', '--config', cfg, '--unit-delay', '.15')
    path = root / 'mon'
    monitors = []
    try:
        wait_for(path, lambda s: s['counts'].get('done', 0) >= 2 and s['state'] == 'running')
        first = spawn(root, 'status', '--run-id', 'mon', '--watch', '--interval', '0.1')
        monitors.append(first)
        a = read_json_line(first)
        assert a['state'] == 'running'
        first.kill()
        first.wait(timeout=5)
        (path / 'progress.json').unlink()  # a monitor restart must rebuild what the dead one left
        second = spawn(root, 'status', '--run-id', 'mon', '--watch', '--interval', '0.1')
        monitors.append(second)
        b = read_json_line(second)
        while b['counts'].get('done', 0) <= a['counts'].get('done', 0):
            b = read_json_line(second)  # progress advances as seen from the restarted monitor
        assert b['state'] == 'running' and b['heartbeat'] >= a['heartbeat']
        assert json.loads((path / 'progress.json').read_text())['state'] in ('running', 'stale/unknown')
        worker.kill()
        worker.wait(timeout=5)
        stale = read_json_line(second)
        while stale['state'] != 'stale/unknown':
            stale = read_json_line(second)
        third = spawn(root, 'status', '--run-id', 'mon', '--watch', '--interval', '0.1')
        monitors.append(third)
        assert read_json_line(third)['state'] == 'stale/unknown'
        assert json.loads((path / 'progress.json').read_text())['state'] == 'stale/unknown'
        assert (path / 'events.jsonl').read_bytes() == b''.join(db_events(path))
        runner.execute(path)
        done = read_json_line(third)
        while done['state'] != 'finished-unvalidated':
            done = read_json_line(third)
        assert done['counts'] == {'done': 24}
    finally:
        for proc in [worker, *monitors]:
            if proc.poll() is None:
                proc.kill()
            proc.wait()


def test_monitor_survives_transient_errors_and_keeps_watching(tmp_path):
    root = tmp_path / 'runs'
    path = runner.create_run(root, 'blip', 'counter-fixture', {'total_units': 2})
    proc = spawn(root, 'status', '--run-id', 'blip', '--watch', '--interval', '0.1')
    try:
        assert read_json_line(proc)['state'] == 'created'
        snapshot = (path / 'state.sqlite').read_bytes()
        (path / 'state.sqlite').write_bytes(b'not a database')
        broken = read_json_line(proc)
        while 'monitor_error' not in broken:
            broken = read_json_line(proc)
        (path / 'state.sqlite').write_bytes(snapshot)
        healthy = read_json_line(proc)
        while 'monitor_error' in healthy:
            healthy = read_json_line(proc)
        assert healthy['state'] == 'created'
    finally:
        proc.kill()
        proc.wait()


# --- (d) write-failure injection ------------------------------------------------------------------------

def injected(monkeypatch, where):
    real_publish, real_event, calls = runner.publish, runner.event, [0]

    def publish(target, data, limit=None):
        if where in str(target):
            calls[0] += 1
            if calls[0] == 3:
                raise OSError(28, 'injected: no space left on device')
        return real_publish(target, data, limit)

    def event(db, kind, detail=''):
        if where == 'unit-done' and kind == 'unit-done':
            calls[0] += 1
            if calls[0] == 3:
                raise sqlite3.OperationalError('injected: database or disk is full')
        return real_event(db, kind, detail)
    monkeypatch.setattr(runner, 'publish', publish)
    monkeypatch.setattr(runner, 'event', event)


@pytest.mark.parametrize('where', ['inputs/', '.result.json', 'unit-done'], ids=['input-publication',
                                                                                  'artifact-publication',
                                                                                  'result-commit'])
def test_write_failures_leave_the_run_cleanly_failed_resumable_and_never_complete(tmp_path, monkeypatch, baseline, where):
    path = runner.create_run(tmp_path, 'wf', 'pilot-fixture', PILOT)
    with monkeypatch.context() as m:
        injected(m, where)
        with pytest.raises((OSError, sqlite3.Error)):
            runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'failed' and 'injected' in status['failure']
    runner.inspect(path)  # whatever was committed is coherent
    assert not runner.validate(path)['passed']
    with pytest.raises(RuntimeError):
        runner.validate(path, write_report=True)
    assert runner.status(path)['state'] == 'failed' and not (path / 'validation.json').exists()
    runner.execute(path)
    assert canon(path) == baseline
    assert runner.validate(path, write_report=True)['passed'] and runner.status(path)['state'] == 'complete'


def test_validation_json_write_failure_never_completes(tmp_path, monkeypatch):
    path = finished_counter(tmp_path, total=3)
    real = runner.atomic

    def fail(target, data):
        if Path(target).name == 'validation.json':
            raise OSError(28, 'injected: no space left on device')
        return real(target, data)
    monkeypatch.setattr(runner, 'atomic', fail)
    with pytest.raises(OSError):
        runner.validate(path, write_report=True)
    assert runner.status(path)['state'] == 'finished-unvalidated'
    monkeypatch.setattr(runner, 'atomic', real)
    # the commit of the complete transition fails after a durable report exists
    real_event = runner.event

    def event(db, kind, detail=''):
        if kind == 'complete':
            raise sqlite3.OperationalError('injected: database or disk is full')
        return real_event(db, kind, detail)
    monkeypatch.setattr(runner, 'event', event)
    with pytest.raises(sqlite3.OperationalError):
        runner.validate(path, write_report=True)
    assert runner.status(path)['state'] == 'finished-unvalidated' and (path / 'validation.json').exists()
    runner.inspect(path)
    monkeypatch.setattr(runner, 'event', real_event)
    assert runner.validate(path, write_report=True)['passed']
    assert runner.status(path)['state'] == 'complete' and len(list(path.glob('validation.*.json'))) == 1
    runner.inspect(path)


def test_progress_publication_failure_does_not_stop_or_corrupt_a_run(tmp_path, monkeypatch, baseline):
    path = runner.create_run(tmp_path, 'pp', 'pilot-fixture', PILOT)
    real = runner.atomic

    def fail(target, data):
        if Path(target).name == 'progress.json':
            raise OSError(28, 'injected: no space left on device')
        return real(target, data)
    monkeypatch.setattr(runner, 'atomic', fail)
    runner.execute(path)
    assert canon(path) == baseline and runner.validate(path)['passed']


# --- (e) bounded replay -----------------------------------------------------------------------------------

def test_sigkill_replays_at_most_one_unit_and_the_report_measures_it(tmp_path, baseline):
    cfg = write_config(tmp_path, PILOT)
    root = tmp_path / 'runs'
    proc = spawn(root, 'start', '--run-id', 'replay', '--kind', 'pilot-fixture', '--config', cfg, '--unit-delay', '.06')
    path = root / 'replay'
    try:
        wait_for(path, lambda s: s['counts'].get('done', 0) >= 5 and s['counts'].get('running') == 1)
        proc.kill()
        proc.wait(timeout=5)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
    runner.execute(path)
    assert canon(path) == baseline
    report = runner.validate(path, write_report=True)
    replay = report['coverage']['replay']
    assert report['passed'] and replay['max_replays_per_unit'] <= 1 and replay['units_replayed'] <= 1
    assert replay['units_replayed'] == attempts_over_one(path)
    with runner.connection(path / 'state.sqlite', True) as db:
        starts = db.execute("select count(*) from events where kind='unit-start'").fetchone()[0]
    assert starts == PILOT_UNITS + replay['units_replayed']


def test_repeated_kills_replay_one_unit_per_kill(tmp_path):
    path = runner.create_run(tmp_path, 'multi', 'counter-fixture', {'total_units': 6, 'batch_size': 6})
    kills = 3
    for _ in range(kills):
        run_child(path, "def run_unit(self, unit, hooks):\n    os._exit(99)\na.CounterFixture.run_unit = run_unit\n")
    runner.execute(path)
    report = runner.validate(path, write_report=True)
    replay = report['coverage']['replay']
    assert report['passed'] and replay == {'max_replays_per_unit': kills, 'units_replayed': 1}
    assert attempts_over_one(path) == 1  # only the unit that was in flight at each kill was ever replayed
    assert adapters.CounterFixture().describe({'total_units': 3}).max_replay == 'one unit'
    assert adapters.PilotFixture().describe(PILOT).max_replay.startswith('one unit')


# --- N1: no long-lived read transaction; a locked commit is transient -----------------------------------------

HOLD_READ = ("import sqlite3, sys, time\n"
             "db = sqlite3.connect(sys.argv[1], uri=True)\n"
             "db.execute('BEGIN')\n"
             "db.execute('select count(*) from meta').fetchone()\n"
             "print('ready', flush=True)\n"
             "time.sleep(float(sys.argv[2]))\n"
             "db.rollback()\n")


def hold_read_transaction(path, seconds):
    proc = subprocess.Popen([sys.executable, '-c', HOLD_READ, (path / 'state.sqlite').as_uri() + '?mode=ro',
                             str(seconds)], stdout=subprocess.PIPE, text=True)
    assert proc.stdout.readline().strip() == 'ready'
    return proc


def test_writer_commit_waits_for_a_reader_that_outlasts_the_busy_timeout(tmp_path, monkeypatch):
    monkeypatch.setattr(runner, 'WRITER_TIMEOUT', 0.2)
    control = runner.create_run(tmp_path, 'control', 'counter-fixture', {'total_units': 3, 'batch_size': 1})
    reader = hold_read_transaction(control, 1.5)
    try:
        with monkeypatch.context() as m:
            m.setattr(runner, 'COMMIT_PATIENCE', 0)  # without the retry the locked commit fails the writer
            with pytest.raises(sqlite3.OperationalError, match='locked'):
                runner.execute(control)
    finally:
        reader.kill()
        reader.wait()
    path = runner.create_run(tmp_path, 'busy', 'counter-fixture', {'total_units': 3, 'batch_size': 1})
    reader = hold_read_transaction(path, 1.5)
    started = time.monotonic()
    try:
        runner.execute(path)  # the first commit blocks behind the reader (1.5 s > 0.2 s) and then succeeds
    finally:
        reader.kill()
        reader.wait()
    assert time.monotonic() - started >= 1.0
    assert runner.status(path)['state'] == 'finished-unvalidated' and runner.validate(path)['passed']


def test_paged_reads_hold_no_read_lock_between_pages_and_fail_closed_on_a_live_writer(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path, 'pages', 'pilot-fixture', PILOT)
    runner.execute(path)
    monkeypatch.setattr(runner, 'PAGE', 2)

    def write_from_another_connection():
        other = sqlite3.connect(path / 'state.sqlite', timeout=0.1)  # a locked database would raise here
        other.execute("update meta set value=? where key='heartbeat'", (runner.canonical(runner.now()),))
        other.commit()
        other.close()
    real = runner.verified_bytes
    wrote = []

    def spying(root, ref, label):
        if not wrote:
            write_from_another_connection()
            wrote.append(1)
        return real(root, ref, label)
    with monkeypatch.context() as m:
        m.setattr(runner, 'verified_bytes', spying)
        with pytest.raises(RuntimeError, match='changed while'):
            runner.load_run2(path, False)
    assert wrote
    stream = runner.load_run2(path, False)['records'].units
    rows = iter(stream)
    for _ in range(3):  # suspended inside the second page
        next(rows)
    write_from_another_connection()
    with pytest.raises(RuntimeError, match='changed while'):
        list(rows)
    assert len(list(stream)) == PILOT_UNITS  # a quiescent run reads fine


def test_read_only_validate_of_a_running_run_never_kills_the_coordinator(tmp_path, monkeypatch):
    cfg = write_config(tmp_path, {'total_units': 20, 'batch_size': 1})
    root = tmp_path / 'runs'
    proc = spawn(root, 'start', '--run-id', 'live', '--kind', 'counter-fixture', '--config', cfg, '--unit-delay', '.05')
    path = root / 'live'
    validations = 0
    try:
        wait_for(path, lambda s: s['counts'].get('done', 0) >= 2)
        real = runner.verified_bytes

        def slow(*a):
            time.sleep(0.02)
            return real(*a)
        monkeypatch.setattr(runner, 'verified_bytes', slow)
        while proc.poll() is None and validations < 40:
            try:
                runner.validate(path)
                code, out, err = cli(root, 'validate', '--run-id', 'live')
                assert 'database is locked' not in err
            except (RuntimeError, OSError, sqlite3.Error):
                pass
            validations += 1
        out, err = proc.communicate(timeout=60)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
    assert validations >= 2 and proc.returncode == 0, err
    assert runner.status(path)['state'] == 'finished-unvalidated' and runner.validate(path)['passed']


# --- N2: adopting a dead or foreign-boot owner ---------------------------------------------------------------

REBOOT = '00000000-0000-0000-0000-000000000000'
KILL_AT_UNIT_START = ("real = r.event\ndef event(db, kind, detail=''):\n    real(db, kind, detail)\n"
                      "    if kind == 'unit-start': os._exit(99)\nr.event = event\n")
ADOPT_CONFIG = {'total_units': 6, 'batch_size': 2, 'seed': 3}


def killed_run(tmp_path, name):
    path = runner.create_run(tmp_path, name, 'counter-fixture', ADOPT_CONFIG)
    run_child(path, KILL_AT_UNIT_START)
    assert runner.status(path)['state'] == 'stale/unknown'
    return path


def adoption_events(path):
    with runner.connection(path / 'state.sqlite', True) as db:
        return [(r['seq'], r['kind'], r['detail']) for r in db.execute(
            "select seq,kind,detail from events where kind in ('owner-adopted','resume') order by seq")]


def test_stale_owner_from_another_boot_is_adopted_only_by_the_explicit_locked_logged_flag(tmp_path):
    clean = runner.create_run(tmp_path, 'clean', 'counter-fixture', ADOPT_CONFIG)
    runner.execute(clean)
    path = killed_run(tmp_path, 'reboot')
    sql(path, ("update meta set value=json_set(value,'$.boot',?) where key='owner'", (REBOOT,)))
    assert runner.status(path)['state'] == 'stale/unknown'
    before = canon(path)
    with pytest.raises(RuntimeError, match='adopt-stale-owner'):
        runner.execute(path)
    with pytest.raises(RuntimeError, match='adopt-stale-owner'):
        runner.retry_failed(path)
    code, out, err = cli(tmp_path, 'resume', '--run-id', 'reboot')
    assert code == 1 and not out and 'adopt-stale-owner' in json.loads(err)['error']
    assert canon(path) == before and not [e for e in adoption_events(path) if e[1] == 'owner-adopted']
    # the flag needs the run lock
    with runner.lock(path):
        with pytest.raises(RuntimeError, match='lock'):
            runner.execute(path, adopt_stale_owner=True)
    with pytest.raises(RuntimeError, match='needs an adapter-based run'):
        runner.execute(runner.create(tmp_path, 'legacy', 1), adopt_stale_owner=True)
    code, out, err = cli(tmp_path, 'resume', '--run-id', 'reboot', '--adopt-stale-owner')
    assert code == 0, err
    assert json.loads(out)['state'] == 'finished-unvalidated'
    events = adoption_events(path)
    adopted = [e for e in events if e[1] == 'owner-adopted']
    assert len(adopted) == 1 and [e[1] for e in events] == ['resume', 'owner-adopted', 'resume']
    assert events[2][0] == events[1][0] + 1  # adopted in the same transaction as the resume it belongs to
    detail = json.loads(adopted[0][2])
    assert detail['why'] == 'foreign boot' and detail['previous']['boot'] == REBOOT
    assert detail['by']['boot'] == runner.identity()['boot']
    assert canon(path) == canon(clean)
    runner.inspect(path)
    assert runner.validate(path, write_report=True)['passed'] and runner.status(path)['state'] == 'complete'
    runner.inspect(path)
    # the audit trail is checked: an adoption that is not followed by its resume, or with a bad reason, is refused
    snapshot = (path / 'state.sqlite').read_bytes()
    for mutation in ("update events set detail=replace(detail,'foreign boot','nothing') where kind='owner-adopted'",
                     "delete from events where kind='resume' and seq=(select seq+1 from events where kind='owner-adopted')",
                     "update events set detail='{}' where kind='owner-adopted'"):
        (path / 'state.sqlite').write_bytes(snapshot)
        sql(path, mutation)
        with pytest.raises(RuntimeError):
            runner.inspect(path)


def test_adoption_refuses_a_live_or_foreign_host_owner_and_records_a_dead_one(tmp_path):
    path = killed_run(tmp_path, 'guarded')
    owner = json.loads(sqlite3.connect(path / 'state.sqlite').execute("select value from meta where key='owner'").fetchone()[0])
    for changed, match in ((runner.identity(), 'still alive'), ({**owner, 'host': 'foreign-host'}, 'foreign host')):
        sql(path, ("update meta set value=? where key='owner'", (json.dumps(changed),)))
        before = canon(path)
        with pytest.raises(RuntimeError, match=match):
            runner.execute(path, adopt_stale_owner=True)
        assert canon(path) == before and not [e for e in adoption_events(path) if e[1] == 'owner-adopted']
    sql(path, ("update meta set value=? where key='owner'", (json.dumps(owner),)))
    runner.execute(path, adopt_stale_owner=True)  # a dead owner of this boot: the flag is allowed and recorded
    why = [json.loads(e[2])['why'] for e in adoption_events(path) if e[1] == 'owner-adopted']
    assert why == ['dead owner'] and runner.validate(path)['passed']
    # without the flag a dead owner of this boot needs no operator decision and logs no adoption
    other = killed_run(tmp_path, 'plain')
    runner.execute(other)
    assert not [e for e in adoption_events(other) if e[1] == 'owner-adopted']
    # a run that is not stale at all can be resumed with the flag without any adoption event
    fresh = runner.create_run(tmp_path, 'fresh', 'counter-fixture', ADOPT_CONFIG)
    runner.execute(fresh, adopt_stale_owner=True)
    assert not [e for e in adoption_events(fresh) if e[1] == 'owner-adopted']


# --- N3: a complete run is bound to its results ---------------------------------------------------------------

def test_complete_run_recomputes_a_digest_of_its_results_at_every_inspect(tmp_path):
    path = runner.create_run(tmp_path, 'bound', 'pilot-fixture', PILOT)
    runner.execute(path)
    report = runner.validate(path, write_report=True)
    saved = json.loads((path / 'validation.json').read_text())
    assert report['passed'] and len(saved['results_sha256']) == 64
    with runner.connection(path / 'state.sqlite', True) as db:
        expected = hashlib.sha256()
        for row in db.execute('select id,outcome,result_sha256 from units order by seq'):
            expected.update(runner.canonical([row[0], row[1], row[2]]).encode() + b'\n')
    assert saved['results_sha256'] == expected.hexdigest() == runner.load_run2(path, False)['results_sha256']
    runner.inspect(path)

    def mutate(result):
        result['diagnostics']['reversal']['true'] += 3
        result['diagnostics']['reversal']['false'] -= 3
    rewrite_result_consistently(path, mutate)  # every hash, count and artifact is coherent again
    assert runner.status(path)['state'] == 'complete'
    with pytest.raises(RuntimeError, match='differ from the validated report'):
        runner.inspect(path)
    assert not runner.validate(path)['passed']


def test_a_report_without_the_digest_from_an_older_run_is_still_accepted(tmp_path):
    path = finished_counter(tmp_path, 'older', total=3)
    runner.validate(path, write_report=True)
    report = json.loads((path / 'validation.json').read_text())
    del report['results_sha256']
    raw = (runner.canonical(report) + '\n').encode()
    (path / 'validation.json').write_bytes(raw)
    sql(path, ("update events set detail=? where kind='complete'", (hashlib.sha256(raw).hexdigest(),)))
    runner.inspect(path)


# --- N4: only the lock holder writes events.jsonl --------------------------------------------------------------

def test_monitors_do_not_write_events_jsonl_while_the_run_lock_is_held(tmp_path):
    path = runner.create_run(tmp_path, 'mon', 'counter-fixture', {'total_units': 4, 'batch_size': 1})
    runner.execute(path)
    target = path / 'events.jsonl'
    good = target.read_bytes()
    target.write_bytes(good + b'{"seq": 999, "time": 1')  # a torn tail and, below, a missing tail
    with runner.lock(path):  # a live coordinator
        snapshot = runner.refresh_derived(path)
        assert target.read_bytes() == good + b'{"seq": 999, "time": 1'
        assert runner.export_events(path, holder=False) == 0 and runner.export_events(path, full=True, holder=False) == 0
        assert snapshot['state'] == 'finished-unvalidated'
    runner.refresh_derived(path)  # nobody owns the run: the monitor may repair it
    assert target.read_bytes() == good
    lines = good.splitlines(keepends=True)
    target.write_bytes(b''.join(lines[:-2]))
    with runner.lock(path):
        runner.refresh_derived(path)
        assert target.read_bytes() == b''.join(lines[:-2])
    runner.refresh_derived(path)
    assert target.read_bytes() == good
    before = target.stat().st_mtime_ns
    runner.refresh_derived(path)  # in sync: nothing is written and no lock is needed
    assert target.stat().st_mtime_ns == before


def test_concurrent_monitors_never_leave_a_duplicate_event_line(tmp_path):
    path = runner.create_run(tmp_path, 'race', 'counter-fixture', {'total_units': 24, 'batch_size': 1})
    root = tmp_path
    monitors = [subprocess.Popen([sys.executable, str(CLI), '--root', str(root), 'status', '--run-id', 'race',
                                  '--watch', '--interval', '0.001'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                for _ in range(4)]
    try:
        runner.execute(path)
        time.sleep(0.3)
    finally:
        for monitor in monitors:
            monitor.kill()
            monitor.wait()
    runner.export_events(path)
    assert (path / 'events.jsonl').read_bytes() == b''.join(db_events(path))


def test_write_report_verifies_the_whole_events_file_and_repairs_it(tmp_path):
    path = runner.create_run(tmp_path, 'whole', 'counter-fixture', {'total_units': 5, 'batch_size': 1})
    runner.execute(path)
    target = path / 'events.jsonl'
    good = target.read_bytes()
    lines = good.splitlines(keepends=True)
    target.write_bytes(b''.join(lines[:2]) + lines[2].replace(b'produce', b'prodXce') + b''.join(lines[3:]))
    runner.export_events(path)  # the cheap tail check cannot see a damaged middle
    assert target.read_bytes() != good
    report = runner.validate(path, write_report=True)
    assert report['passed'] and report['events_jsonl'] == {'whole_file_verified': True, 'repaired': True}
    assert target.read_bytes() == b''.join(db_events(path))
    assert json.loads((path / 'validation.json').read_text())['events_jsonl']['whole_file_verified']
    (path / 'events.jsonl').unlink()
    (path / 'events.jsonl').mkdir()  # an unverifiable derived file blocks completion rather than being ignored
    other = finished_counter(tmp_path, 'whole2', total=2)
    (other / 'events.jsonl').unlink()
    (other / 'events.jsonl').mkdir()
    with pytest.raises(OSError):
        runner.validate(other, write_report=True)
    assert runner.status(other)['state'] == 'finished-unvalidated'


# --- F6: infrastructure errors and Interrupted are not scientific results -------------------------------------

@pytest.mark.parametrize('error', [MemoryError('injected'), OSError(5, 'injected I/O error')], ids=['memory', 'oserror'])
def test_infrastructure_error_in_a_unit_is_replayed_without_a_scientific_failure(tmp_path, monkeypatch, error):
    path = runner.create_run(tmp_path, 'infra', 'counter-fixture', {'total_units': 4, 'batch_size': 1})
    real, seen = adapters.CounterFixture.run_unit, [0]

    def run_unit(self, unit, hooks):
        if unit.payload['index'] == 1:
            seen[0] += 1
            if seen[0] <= 2:
                raise error
        return real(self, unit, hooks)
    monkeypatch.setattr(adapters.CounterFixture, 'run_unit', run_unit)
    runner.execute(path)
    status = runner.status(path)
    assert status['counts'] == {'done': 4} and status['outcomes']['failed'] == 0
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute('select count(*) from units where state=? or retries>0', ('failed',)).fetchone()[0] == 0
        assert db.execute('select attempts from units where seq=2').fetchone()[0] == 3
        assert db.execute("select count(*) from events where kind='unit-abandoned'").fetchone()[0] == 2
    report = runner.validate(path, write_report=True)
    assert report['passed'] and report['coverage']['replay']['max_replays_per_unit'] == 2


@pytest.mark.parametrize('error', [adapters.Interrupted(), MemoryError('injected')], ids=['interrupted', 'memory'])
def test_consecutive_abandonments_are_bounded_and_leave_the_run_resumable(tmp_path, monkeypatch, error):
    path = runner.create_run(tmp_path, 'loop', 'counter-fixture', {'total_units': 3, 'batch_size': 1})
    real, broken = adapters.CounterFixture.run_unit, [True]

    def run_unit(self, unit, hooks):
        if unit.payload['index'] == 1 and broken[0]:
            raise error
        return real(self, unit, hooks)
    monkeypatch.setattr(adapters.CounterFixture, 'run_unit', run_unit)
    with pytest.raises(RuntimeError, match='abandoned 6 times in a row'):
        runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'failed' and 'abandoned' in status['failure'] and status['outcomes']['failed'] == 0
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute("select count(*) from events where kind='unit-abandoned'").fetchone()[0] == 6
        assert db.execute('select state,retries from units where seq=2').fetchone()[:] == ('pending', 0)
    runner.inspect(path)
    broken[0] = False
    runner.execute(path)  # the cause is fixed: the same unit is evaluated and nothing was ever recorded for it
    assert runner.status(path)['counts'] == {'done': 3} and runner.validate(path)['passed']


# --- N9: a FIFO in a run directory is refused, not waited on -------------------------------------------------

@pytest.mark.parametrize('name, command', [
    ('manifest.json', ['status']), ('manifest.json', ['resume']), ('manifest.json', ['validate']),
    ('progress.json', ['status']), ('validation.json', ['validate', '--write-report']), ('events.jsonl', ['status']),
])
def test_a_fifo_in_the_run_directory_never_hangs_a_command(tmp_path, name, command):
    path = finished_counter(tmp_path, 'fifo', total=2)
    target = path / name
    if target.exists():
        target.rename(path / ('keep-' + name))
    os.mkfifo(target)
    code, out, err = cli(tmp_path, *command, '--run-id', 'fifo')  # cli() has a 60 s timeout and would raise
    assert 'Traceback' not in err
    if name not in ('progress.json', 'events.jsonl'):  # derived files are rebuilt or ignored
        assert code != 0 and json.loads(err)['error']


def test_a_fifo_pause_request_is_ignored_and_removed_at_session_start(tmp_path):
    path = runner.create_run(tmp_path, 'fifo2', 'counter-fixture', {'total_units': 2})
    os.mkfifo(path / 'pause.request')
    code, out, err = cli(tmp_path, 'resume', '--run-id', 'fifo2')
    assert code == 0, err
    assert runner.status(path)['state'] == 'finished-unvalidated' and not (path / 'pause.request').exists()


# --- N7: the producer's call counter equals the produce events ------------------------------------------------

def test_counter_fixture_calls_equal_the_number_of_produce_events(tmp_path):
    path = finished_counter(tmp_path, total=5, empty_every=2)
    cursor = runner.load_run2(path, False)['meta']['cursor']
    with runner.connection(path / 'state.sqlite', True) as db:
        produces = db.execute("select count(*) from events where kind='produce'").fetchone()[0]
    assert cursor['calls'] == produces == runner.load_run2(path, False)['records'].produce_events
    assert runner.validate(path)['passed']
    for calls in (cursor['calls'] + 1000, cursor['calls'] + 1, cursor['calls'] - 1):
        meta_set(path, 'cursor', {**cursor, 'calls': calls})
        report = runner.validate(path)
        assert not report['passed'] and any('cursor' in e for e in report['errors']), calls
    meta_set(path, 'cursor', cursor)
    assert runner.validate(path)['passed']


# --- N8: backup and restore from the command line --------------------------------------------------------------

def test_cli_backup_and_restore_round_trip_a_quiescent_run(tmp_path):
    cfg = write_config(tmp_path, {'total_units': 5, 'batch_size': 2})
    root, backups, restored = tmp_path / 'runs', tmp_path / 'backups', tmp_path / 'restored'
    code, out, err = cli(root, 'start', '--run-id', 'b', '--kind', 'counter-fixture', '--config', cfg)
    assert code == 0, err
    code, out, err = cli(root, 'backup', '--run-id', 'b', '--to', str(backups))
    assert code == 0, err
    assert json.loads(out)['backed_up_to'] == str((backups / 'b').resolve())
    code, out, err = cli(restored, 'restore', '--run-id', 'b', '--from', str(backups))
    assert code == 0, err
    assert canon(restored / 'b') == canon(root / 'b')
    code, out, err = cli(restored, 'validate', '--run-id', 'b', '--write-report')
    assert code == 0 and runner.status(restored / 'b')['state'] == 'complete'
    code, out, err = cli(restored, 'backup', '--run-id', 'b', '--to', str(backups))  # never replaces a backup
    assert code == 1 and json.loads(err)['error']
    running = runner.create_run(root, 'created', 'counter-fixture', {'total_units': 2})
    code, out, err = cli(root, 'backup', '--run-id', 'created', '--to', str(backups))
    assert code == 1 and 'quiescent' in json.loads(err)['error']
    assert running.exists()
