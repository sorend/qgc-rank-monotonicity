import json
import os
from pathlib import Path
import signal
import sqlite3
import subprocess
import sys
import time

import pytest

from fuzzy_closeness import runner

CLI = Path(__file__).resolve().parents[1] / 'experiments/runner.py'


def spawn(root, *args):
    return subprocess.Popen([sys.executable, str(CLI), '--root', str(root), *args],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def wait_for(path, predicate, timeout=10):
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


def results(path):
    with runner.connection(path / 'state.sqlite', True) as db:
        return [tuple(row) for row in db.execute('select id,result,checksum from units order by idx')]


def test_forced_recovery_and_monitor(tmp_path):
    baseline = runner.create(tmp_path, 'baseline', 8)
    runner.execute(baseline)
    proc = spawn(tmp_path, 'start', '--run-id', 'interrupted', '--count', '8', '--delay', '.15', '--unknown-total')
    path = tmp_path / 'interrupted'
    try:
        first = wait_for(path, lambda s: s['counts'].get('done', 0) >= 2 and s['counts'].get('running') == 1)
        assert first['total'] is None
        later = wait_for(path, lambda s: s['heartbeat'] > first['heartbeat'])
        assert later['checkpoint'] <= later['heartbeat']
        with pytest.raises(RuntimeError, match='coordinator'):
            runner.execute(path)
        proc.kill()
        proc.wait(timeout=5)
        assert runner.status(path)['state'] == 'stale/unknown'
        runner.execute(path)
        assert results(path) == results(baseline)
        assert runner.status(path)['state'] == 'finished-unvalidated'
        runner.inspect(path)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def test_real_pause_resume(tmp_path):
    proc = spawn(tmp_path, 'start', '--run-id', 'pause', '--count', '4', '--delay', '.3')
    path = tmp_path / 'pause'
    try:
        wait_for(path, lambda s: s['counts'].get('running') == 1)
        runner.pause(path)
        assert runner.status(path)['state'] == 'paused'
        proc.wait(timeout=5)
        assert proc.returncode == 0
        runner.execute(path)
        assert runner.status(path)['counts'] == {'done': 4}
        runner.inspect(path)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def test_corrupt_artifact_and_manifest_rejected(tmp_path):
    path = runner.create(tmp_path, 'bad', 1)
    runner.execute(path)
    artifact = next((path / 'artifacts').iterdir())
    artifact.write_text('bad')
    with pytest.raises(RuntimeError, match='corrupt'):
        runner.inspect(path)
    manifest = path / 'manifest.json'
    data = json.loads(manifest.read_text())
    data['config']['count'] = 2
    manifest.write_text(json.dumps(data))
    with pytest.raises(RuntimeError, match='config hash'):
        runner.inspect(path)


def test_signal_pause_and_incompatible_source(tmp_path, monkeypatch):
    proc = spawn(tmp_path, 'start', '--run-id', 'signal', '--count', '3', '--delay', '.3')
    path = tmp_path / 'signal'
    try:
        wait_for(path, lambda s: s['counts'].get('running') == 1)
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=5)
        assert runner.status(path)['state'] == 'paused'
        monkeypatch.setattr(runner, 'sources', lambda: {})
        with pytest.raises(RuntimeError, match='source or environment'):
            runner.execute(path)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def test_orphan_conflict_and_no_overwrite(tmp_path):
    path = runner.create(tmp_path, 'existing', 1)
    with pytest.raises(FileExistsError):
        runner.create(tmp_path, 'existing', 1)
    with runner.connection(path / 'state.sqlite', True) as db:
        key = db.execute('select id from units').fetchone()[0]
    (path / 'artifacts' / (key + '.json')).write_text('partial')
    with pytest.raises(RuntimeError, match='orphan'):
        runner.execute(path)
    assert runner.status(path)['state'] != 'finished-unvalidated'


def test_atomic_write_failure_preserves_existing(tmp_path, monkeypatch):
    path = tmp_path / 'artifact'
    path.write_bytes(b'old')
    def fail_replace(*args):
        raise OSError('simulated disk error')
    monkeypatch.setattr(runner.os, 'replace', fail_replace)
    with pytest.raises(OSError, match='simulated'):
        runner.atomic(path, b'new')
    assert path.read_bytes() == b'old'
    assert list(tmp_path.iterdir()) == [path]


def test_killed_uncommitted_sqlite_transaction_rolls_back(tmp_path):
    path = runner.create(tmp_path, 'transaction', 2)
    code = '''import sqlite3,sys,time
c=sqlite3.connect(sys.argv[1]); c.execute("PRAGMA journal_mode=DELETE"); c.execute("PRAGMA synchronous=EXTRA")
c.execute("BEGIN IMMEDIATE"); c.execute("UPDATE units SET state='done' WHERE idx=0"); print("ready",flush=True); time.sleep(30)
'''
    proc = subprocess.Popen([sys.executable, '-c', code, str(path / 'state.sqlite')], stdout=subprocess.PIPE, text=True)
    try:
        assert proc.stdout.readline().strip() == 'ready'
        proc.kill()
        proc.wait(timeout=5)
        runner.execute(path)
        runner.inspect(path)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def test_missing_checkpoint_and_schema_mismatch(tmp_path):
    path = runner.create(tmp_path, 'missing', 0)
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, 'schema', 999)
    with pytest.raises(RuntimeError, match='schema'):
        runner.execute(path)
    (path / 'state.sqlite').unlink()
    with pytest.raises(RuntimeError, match='malformed state'):
        runner.inspect(path)
    with pytest.raises(FileNotFoundError):
        runner.execute(path)
    assert not (path / 'state.sqlite').exists()


def test_orphan_directory_fsync_failure_retried_in_fresh_process(tmp_path, monkeypatch):
    monkeypatch.delenv('PYTHONPATH', raising=False)
    path = runner.create(tmp_path, 'sync', 1)
    code = '''import os,stat,sys
from fuzzy_closeness import runner as r
real = r.os.fsync
def fail_dir(fd):
    if stat.S_ISDIR(os.fstat(fd).st_mode):
        raise OSError('injected directory fsync failure')
    return real(fd)
r.os.fsync = fail_dir
try: r.execute(sys.argv[1])
except OSError as e: print(e); sys.exit(2)
'''
    child_env = os.environ.copy()
    child_env['PYTHONPATH'] = str(CLI.parent.parent / 'src')
    for _ in range(2):
        proc = subprocess.run([sys.executable, '-c', code, str(path)], capture_output=True, text=True,
                              env=child_env)
        assert proc.returncode == 2, proc.stderr
        assert 'directory fsync failure' in proc.stdout
        with runner.connection(path / 'state.sqlite', True) as db:
            assert db.execute('select state from units').fetchone()[0] == 'running'
    assert len(list((path / 'artifacts').glob('*.json'))) == 1
    proc = spawn(tmp_path, 'resume', '--run-id', 'sync')
    stdout, stderr = proc.communicate(timeout=10)
    assert proc.returncode == 0, stderr
    assert json.loads(stdout)['state'] == 'finished-unvalidated'
    runner.inspect(path)


@pytest.mark.parametrize('mutation', [
    "UPDATE meta SET value='\"finished-unvalidated\"' WHERE key='state'",
    "UPDATE meta SET value='true' WHERE key='source_exhausted'",
    "UPDATE meta SET value='\"paused\"' WHERE key='state'; UPDATE units SET state='running', attempts=1",
    "UPDATE units SET artifact='unexpected' WHERE idx=0",
    "UPDATE meta SET value='\"running\"' WHERE key='state'",
])
def test_inconsistent_lifecycle_rejected(tmp_path, mutation):
    path = runner.create(tmp_path, 'invalid', 1)
    with runner.connection(path / 'state.sqlite') as db:
        for sql in mutation.split(';'):
            db.execute(sql)
    with pytest.raises(RuntimeError):
        runner.inspect(path)
    with pytest.raises(RuntimeError):
        runner.execute(path)


def test_finished_exhausted_with_pending_rejected_by_validate(tmp_path):
    path = runner.create(tmp_path, 'inconsistent', 1)
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, 'state', 'finished-unvalidated')
        runner.setmeta(db, 'source_exhausted', True)
        runner.setmeta(db, 'heartbeat', time.time())
    proc = spawn(tmp_path, 'validate', '--run-id', 'inconsistent')
    out, err = proc.communicate(timeout=10)
    assert proc.returncode != 0 and not out
    assert 'unfinished' in err


def test_thread_execution_rejected_before_ownership(tmp_path):
    import threading
    path = runner.create(tmp_path, 'thread', 1)
    errors = []
    def call():
        try:
            runner.execute(path)
        except Exception as exc:
            errors.append(exc)
    thread = threading.Thread(target=call)
    thread.start()
    thread.join()
    assert len(errors) == 1 and 'main thread' in str(errors[0])
    assert runner.status(path)['state'] == 'created'
    runner.execute(path)
    runner.inspect(path)


def test_list_isolates_malformed_runs(tmp_path):
    runner.create(tmp_path, 'healthy', 0)
    malformed = runner.create(tmp_path, 'json', 0)
    (malformed / 'manifest.json').write_text('{')
    missing = runner.create(tmp_path, 'missing-meta', 0)
    with runner.connection(missing / 'state.sqlite') as db:
        db.execute("delete from meta where key='state'")
    schema = runner.create(tmp_path, 'schema', 0)
    with runner.connection(schema / 'state.sqlite') as db:
        runner.setmeta(db, 'schema', 999)
    proc = spawn(tmp_path, 'list')
    out, err = proc.communicate(timeout=10)
    assert proc.returncode == 0, err
    by_id = {item['run_id']: item for item in json.loads(out)}
    assert by_id['healthy']['state'] == 'created'
    assert all(by_id[key]['state'] == 'unreadable' for key in ('json', 'missing-meta', 'schema'))


def test_progress_is_derived_rebuilt_and_never_resume_authority(tmp_path):
    path = runner.create(tmp_path, 'snapshot', 2)
    snapshot = path / 'progress.json'
    assert json.loads(snapshot.read_text())['state'] == 'created'
    snapshot.write_text('{"state":"finished-unvalidated", "counts":{"done":999}}')
    assert runner.status(path)['state'] == 'created'
    runner.execute(path)
    saved = json.loads(snapshot.read_text())
    assert saved['state'] == 'finished-unvalidated'
    assert saved['counts'] == {'done': 2}
    assert saved['last_event'] == runner.status(path)['last_event']
    snapshot.unlink()
    assert runner.status(path)['counts'] == {'done': 2}


def test_progress_write_failure_does_not_lose_authoritative_results(tmp_path, monkeypatch):
    real = runner.atomic
    def fail_snapshot(path, data):
        if Path(path).name == 'progress.json':
            raise OSError('injected snapshot failure')
        return real(path, data)
    monkeypatch.setattr(runner, 'atomic', fail_snapshot)
    path = runner.create(tmp_path, 'no-snapshot', 1)
    runner.execute(path)
    assert not (path / 'progress.json').exists()
    assert runner.status(path)['counts'] == {'done': 1}
    runner.inspect(path)


def test_manifest_provenance_and_environment_mismatch(tmp_path, monkeypatch):
    path = runner.create(tmp_path, 'provenance', 0)
    manifest = json.loads((path / 'manifest.json').read_text())
    assert 'revision' in manifest['git'] and 'status_porcelain_selected_paths' in manifest['git']
    assert 'src/fuzzy_closeness/__init__.py' in manifest['sources']
    assert len(manifest['environment']['python_executable_sha256']) == 64
    assert manifest['environment']['distributions']
    old = runner.environment
    monkeypatch.setattr(runner, 'environment', lambda: {**old(), 'platform': 'changed'})
    with pytest.raises(RuntimeError, match='source or environment'):
        runner.execute(path)
    runner.inspect(path, compatible=False)


def test_changed_loaded_runner_source_refused(monkeypatch):
    monkeypatch.setattr(runner, 'LOADED_RUNNER_HASH', 'different')
    with pytest.raises(RuntimeError, match='loaded runner source changed'):
        runner.sources()


def test_signal_install_failure_restores_handler_before_ownership(tmp_path, monkeypatch):
    path = runner.create(tmp_path, 'signal-install', 1)
    real = signal.signal
    original = signal.getsignal(signal.SIGINT)
    def install(sig, handler):
        if sig == signal.SIGTERM:
            raise ValueError('signal install refused')
        return real(sig, handler)
    monkeypatch.setattr(runner.signal, 'signal', install)
    with pytest.raises(ValueError, match='signal install refused'):
        runner.execute(path)
    assert signal.getsignal(signal.SIGINT) == original
    assert runner.status(path)['state'] == 'created'


def crash_with_hot_journal(path, owner_override=None):
    code = '''import os,sys
from fuzzy_closeness import runner as r
original_connection = r.connection
def connection(path, readonly=False):
    db = original_connection(path, readonly)
    if not readonly:
        db.execute('pragma cache_size=2')
    return db
r.connection = connection
original_event = r.event
def event(db, kind, detail=''):
    if kind == 'unit-start' and sys.argv[2] != 'null':
        import json
        r.setmeta(db, 'owner', json.loads(sys.argv[2]))
    original_event(db, kind, detail)
    if kind == 'unit-done' and db.execute("select count(*) from units where state='done'").fetchone()[0] == 2:
        os._exit(99)
r.event = event
r.execute(sys.argv[1])
'''
    child_env = os.environ.copy()
    child_env['PYTHONPATH'] = str(CLI.parent.parent / 'src')
    child = subprocess.run([sys.executable, '-c', code, str(path), json.dumps(owner_override)],
                           env=child_env, capture_output=True, text=True, timeout=20)
    assert child.returncode == 99, child.stderr
    assert (path / 'state.sqlite-journal').is_file()
    with pytest.raises(sqlite3.OperationalError, match='readonly'):
        with runner.connection(path / 'state.sqlite', True) as db:
            db.execute('select count(*) from units').fetchone()


def test_hot_journal_recovers_only_after_lock_and_compatibility(tmp_path, monkeypatch):
    path = runner.create(tmp_path, 'hot', 2)
    crash_with_hot_journal(path)
    journal = path / 'state.sqlite-journal'
    before = journal.read_bytes()
    with runner.lock(path):
        with pytest.raises(RuntimeError, match='coordinator'):
            runner.execute(path)
    assert journal.read_bytes() == before
    with monkeypatch.context() as m:
        m.setattr(runner, 'sources', lambda: {})
        with pytest.raises(RuntimeError, match='source or environment'):
            runner.execute(path)
    assert journal.read_bytes() == before
    proc = spawn(tmp_path, 'resume', '--run-id', 'hot')
    out, err = proc.communicate(timeout=20)
    assert proc.returncode == 0, err
    assert json.loads(out)['counts'] == {'done': 2}
    with runner.connection(path / 'state.sqlite', True) as db:
        assert [tuple(row) for row in db.execute('select idx,attempts from units order by idx')] == [(0, 1), (1, 2)]
        assert db.execute("select count(*) from events where kind='unit-done'").fetchone()[0] == 2
    runner.inspect(path)


def test_hot_journal_foreign_owner_never_resumes_work(tmp_path):
    path = runner.create(tmp_path, 'foreign', 2)
    crash_with_hot_journal(path, {**runner.identity(), 'host': 'foreign-host'})
    proc = spawn(tmp_path, 'resume', '--run-id', 'foreign')
    out, err = proc.communicate(timeout=20)
    assert proc.returncode != 0 and not out
    assert 'foreign host' in json.loads(err)['error']
    with runner.connection(path / 'state.sqlite', True) as db:
        assert [tuple(row) for row in db.execute('select idx,state,attempts from units order by idx')] == [
            (0, 'done', 1), (1, 'running', 1)]


def test_hot_journal_live_previous_owner_never_resumes_work(tmp_path):
    path = runner.create(tmp_path, 'live-owner', 2)
    crash_with_hot_journal(path, runner.identity())
    proc = spawn(tmp_path, 'resume', '--run-id', 'live-owner')
    out, err = proc.communicate(timeout=20)
    assert proc.returncode != 0 and not out
    assert 'previous owner process is still alive' in json.loads(err)['error']
    with runner.connection(path / 'state.sqlite', True) as db:
        assert [tuple(row) for row in db.execute('select idx,state,attempts from units order by idx')] == [
            (0, 'done', 1), (1, 'running', 1)]


@pytest.mark.parametrize(('key', 'value'), [('checkpoint', 'oops'), ('checkpoint', None),
                                           ('checkpoint', True), ('heartbeat', 'oops')])
def test_bad_timestamps_rejected_as_json(tmp_path, key, value):
    path = runner.create(tmp_path, 'bad', 0)
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, key, value)
    for command in ('status', 'validate'):
        proc = spawn(tmp_path, command, '--run-id', 'bad')
        out, err = proc.communicate(timeout=10)
        assert proc.returncode != 0 and not out
        assert f'invalid {key} timestamp' in json.loads(err)['error']
    proc = spawn(tmp_path, 'list')
    out, err = proc.communicate(timeout=10)
    assert proc.returncode == 0, err
    assert json.loads(out)[0]['state'] == 'unreadable'


@pytest.mark.parametrize('attempts', ['bad', -1, 0.5, 2**63 - 1])
def test_malformed_attempts_json_errors_and_no_resume(tmp_path, attempts):
    path = runner.create(tmp_path, 'attempt', 1)
    with runner.connection(path / 'state.sqlite') as db:
        db.execute('update units set attempts=?', (attempts,))
    for command in ('validate', 'resume'):
        proc = spawn(tmp_path, command, '--run-id', 'attempt')
        out, err = proc.communicate(timeout=10)
        assert proc.returncode != 0 and not out
        assert 'invalid unit attempts' in json.loads(err)['error']
    with runner.connection(path / 'state.sqlite', True) as db:
        assert tuple(db.execute('select state,attempts from units').fetchone()) == ('pending', attempts)


@pytest.mark.parametrize('mutation', [
    "delete from events",
    "delete from events where kind='unit-start'",
    "delete from events where kind='unit-done'",
    "update events set detail='unknown' where kind='unit-done'",
    "delete from events where kind='finished-unvalidated'",
])
def test_corrupt_event_history_rejected_by_validate(tmp_path, mutation):
    path = runner.create(tmp_path, 'history', 1)
    runner.execute(path)
    with runner.connection(path / 'state.sqlite') as db:
        db.execute(mutation)
    proc = spawn(tmp_path, 'validate', '--run-id', 'history')
    out, err = proc.communicate(timeout=10)
    assert proc.returncode != 0 and not out
    assert 'event' in json.loads(err)['error']


@pytest.mark.parametrize(('key', 'value'), [('count', 'bad'), ('count', -1), ('count', True),
                                           ('delay', -1), ('unknown_total', 'yes'), ('seed', 1)])
def test_invalid_manifest_config_returns_json(tmp_path, key, value):
    path = runner.create(tmp_path, 'config', 1)
    manifest_path = path / 'manifest.json'
    manifest = json.loads(manifest_path.read_text())
    manifest['config'][key] = value
    manifest_path.write_text(json.dumps(manifest))
    for command in ('status', 'validate', 'resume'):
        proc = spawn(tmp_path, command, '--run-id', 'config')
        out, err = proc.communicate(timeout=10)
        assert proc.returncode != 0 and not out
        assert 'invalid synthetic config' in json.loads(err)['error']


def test_invalid_owner_metadata_status_is_json(tmp_path):
    path = runner.create(tmp_path, 'owner', 0)
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, 'state', 'running')
        runner.setmeta(db, 'heartbeat', time.time())
        runner.setmeta(db, 'owner', 'bad')
    proc = spawn(tmp_path, 'status', '--run-id', 'owner')
    out, err = proc.communicate(timeout=10)
    assert proc.returncode != 0 and not out
    assert 'valid owner' in json.loads(err)['error']


def cli(root, *args):
    proc = subprocess.run([sys.executable, str(CLI), '--root', str(root), *args], capture_output=True, text=True,
                          timeout=30)
    return proc.returncode, proc.stdout, proc.stderr


def strict_json(text):
    def reject(token):
        raise AssertionError(f'non-strict JSON constant {token}')
    return json.loads(text, parse_constant=reject)


def assert_json_error(code, out, err, expected=None, exit_code=1):
    assert code == exit_code and not out, (code, out, err)
    lines = err.strip().splitlines()
    assert len(lines) == 1, err
    message = strict_json(lines[0])['error']
    if expected:
        assert expected in message, message
    return message


@pytest.mark.parametrize('column', ['attempts', 'artifact', 'checksum', 'result'])
def test_missing_unit_column_is_controlled_failure(tmp_path, column):
    path = runner.create(tmp_path, 'cols', 1)
    with runner.connection(path / 'state.sqlite') as db:
        db.execute(f'alter table units drop column {column}')
    for command in ('validate', 'resume'):
        assert_json_error(*cli(tmp_path, command, '--run-id', 'cols'), 'malformed state')
    with runner.connection(path / 'state.sqlite', True) as db:
        assert db.execute("select value from meta where key='state'").fetchone()[0] == '"created"'
    assert not (path / 'owner.lock').exists() or runner.status(path)['owner'] is None


def test_blob_unit_state_does_not_hide_healthy_runs(tmp_path):
    runner.create(tmp_path, 'healthy', 0)
    blob = runner.create(tmp_path, 'blob', 1)
    with runner.connection(blob / 'state.sqlite') as db:
        db.execute('update units set state=?', (b'\xff',))
    assert_json_error(*cli(tmp_path, 'status', '--run-id', 'blob'), 'invalid work unit state')
    assert_json_error(*cli(tmp_path, 'validate', '--run-id', 'blob'), 'invalid work unit')
    code, out, err = cli(tmp_path, 'list')
    assert code == 0, err
    by_id = {item['run_id']: item for item in strict_json(out)}
    assert by_id['healthy']['state'] == 'created'
    assert by_id['blob']['state'] == 'unreadable'


@pytest.mark.parametrize('raw', ['NaN', 'Infinity', '-Infinity', '1e999', '[NaN]', '{"a":Infinity}', '1', 'true'])
def test_corrupt_current_never_emits_non_strict_json(tmp_path, raw):
    runner.create(tmp_path, 'healthy', 0)
    path = runner.create(tmp_path, 'current', 1)
    with runner.connection(path / 'state.sqlite') as db:
        db.execute("update meta set value=? where key='current'", (raw,))
    assert_json_error(*cli(tmp_path, 'status', '--run-id', 'current'), 'invalid current')
    code, out, err = cli(tmp_path, 'list')
    assert code == 0, err
    by_id = {item['run_id']: item for item in strict_json(out)}
    assert by_id['current']['state'] == 'unreadable' and by_id['healthy']['state'] == 'created'


def test_dump_is_strict():
    spec = importlib_spec()
    with pytest.raises(ValueError):
        spec.dump({'x': float('nan')})


def importlib_spec():
    import importlib.util
    spec = importlib.util.spec_from_file_location('runner_cli', CLI)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.mark.parametrize('command', ['resume', 'validate', 'status', 'pause'])
def test_nonexistent_run_creates_nothing_and_does_not_poison_id(tmp_path, command):
    assert_json_error(*cli(tmp_path, command, '--run-id', 'ghost'))
    assert not (tmp_path / 'ghost').exists()
    runner.create(tmp_path, 'ghost', 0)


def test_run_directory_without_manifest_gets_no_owner_lock(tmp_path):
    (tmp_path / 'stub').mkdir()
    assert_json_error(*cli(tmp_path, 'resume', '--run-id', 'stub'))
    assert list((tmp_path / 'stub').iterdir()) == []
    with pytest.raises(FileNotFoundError):
        runner.execute(tmp_path / 'absent')
    assert not (tmp_path / 'absent').exists()


@pytest.mark.parametrize('args', [(), ('start',), ('start', '--run-id', 'x', '--count', 'abc'),
                                  ('resume',), ('status', '--bogus'), ('frobnicate',),
                                  ('start', '--run-id', 'x', '--count', '1', '--delay', 'slow')])
def test_usage_errors_are_json_with_nonzero_exit(tmp_path, args):
    code, out, err = cli(tmp_path, *args)
    message = assert_json_error(code, out, err, exit_code=2)
    assert message
    assert 'usage' in strict_json(err)
    assert list(tmp_path.iterdir()) == []


def test_help_still_exits_zero(tmp_path):
    code, out, _ = cli(tmp_path, '--help')
    assert code == 0 and 'usage' in out


def finished(tmp_path, count=2, name='h'):
    path = runner.create(tmp_path, name, count)
    runner.execute(path)
    runner.inspect(path)
    return path


def edit(path, *statements):
    with runner.connection(path / 'state.sqlite') as db:
        for sql in statements:
            db.execute(*sql) if isinstance(sql, tuple) else db.execute(sql)


def test_artifact_symlink_escaping_run_directory_rejected(tmp_path):
    path = finished(tmp_path, 1)
    artifact = next((path / 'artifacts').iterdir())
    outside = tmp_path / 'outside.json'
    outside.write_bytes(artifact.read_bytes())
    artifact.unlink()
    artifact.symlink_to(outside)
    with pytest.raises(RuntimeError, match='symlink'):
        runner.inspect(path)
    assert_json_error(*cli(tmp_path, 'validate', '--run-id', 'h'), 'symlink')


def test_artifact_symlink_inside_run_and_artifacts_dir_symlink_rejected(tmp_path):
    path = finished(tmp_path, 1)
    artifact = next((path / 'artifacts').iterdir())
    inside = path / 'copy.json'
    inside.write_bytes(artifact.read_bytes())
    artifact.unlink()
    artifact.symlink_to(inside)
    with pytest.raises(RuntimeError, match='symlink'):
        runner.inspect(path)
    artifact.unlink()
    inside.rename(artifact)
    runner.inspect(path)
    elsewhere = tmp_path / 'elsewhere'
    (path / 'artifacts').rename(elsewhere)
    (path / 'artifacts').symlink_to(elsewhere)
    with pytest.raises(RuntimeError, match='symlink'):
        runner.inspect(path)


def test_dangling_artifact_symlink_is_controlled(tmp_path):
    path = finished(tmp_path, 1)
    artifact = next((path / 'artifacts').iterdir())
    artifact.unlink()
    artifact.symlink_to(tmp_path / 'nowhere')
    with pytest.raises(RuntimeError, match='symlink'):
        runner.inspect(path)


def event_times(path, times):
    with runner.connection(path / 'state.sqlite') as db:
        seqs = [r[0] for r in db.execute('select seq from events order by seq')]
        assert len(seqs) == len(times)
        for seq, value in zip(seqs, times):
            db.execute('update events set time=? where seq=?', (value, seq))


def test_non_monotonic_event_times_rejected(tmp_path):
    path = finished(tmp_path, 1)
    created = json.loads((path / 'manifest.json').read_text())['created']
    n = len(runner.connection(path / 'state.sqlite', True).execute('select seq from events').fetchall())
    event_times(path, [created + 100 - 10 * i for i in range(n)])
    with pytest.raises(RuntimeError, match='monotonic'):
        runner.inspect(path)
    event_times(path, [created + 10 * i for i in range(n)])
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, 'checkpoint', created + 1)
        runner.setmeta(db, 'heartbeat', created + 1)
    runner.inspect(path)
    event_times(path, [created + 10 * i for i in range(n - 1)] + [created + 5])
    with pytest.raises(RuntimeError, match='monotonic'):
        runner.inspect(path)


@pytest.mark.parametrize('value', [0, 1, -1, 1e11, 1e12])
def test_absurd_event_times_rejected(tmp_path, value):
    path = finished(tmp_path, 1)
    edit(path, ('update events set time=? where kind=?', (value, 'finished-unvalidated')))
    with pytest.raises(RuntimeError, match='event'):
        runner.inspect(path)
    assert_json_error(*cli(tmp_path, 'validate', '--run-id', 'h'), 'event')


@pytest.mark.parametrize('key', ['checkpoint', 'heartbeat'])
@pytest.mark.parametrize('value', [0, 1, 1e11])
def test_absurd_meta_timestamps_rejected(tmp_path, key, value):
    path = finished(tmp_path, 1)
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, key, value)
    with pytest.raises(RuntimeError, match=f'invalid {key} timestamp'):
        runner.inspect(path)
    with pytest.raises(RuntimeError, match=f'invalid {key} timestamp'):
        runner.status(path)


def test_checkpoint_after_last_event_and_absurd_manifest_time_rejected(tmp_path):
    path = finished(tmp_path, 1)
    with runner.connection(path / 'state.sqlite') as db:
        runner.setmeta(db, 'checkpoint', time.time() + 1000)
    with pytest.raises(RuntimeError, match='checkpoint is later'):
        runner.inspect(path)
    path = finished(tmp_path, 1, 'm')
    manifest = json.loads((path / 'manifest.json').read_text())
    manifest['created'] = 0
    (path / 'manifest.json').write_text(json.dumps(manifest))
    with pytest.raises(RuntimeError, match='creation time'):
        runner.inspect(path, compatible=False)


@pytest.mark.parametrize('mutation', [
    "delete from events where kind='resume'",
    "update events set kind='paused' where kind='resume'",
    "update events set detail=(select id from units where idx=1) where kind='unit-start' and detail=(select id from units where idx=0)",
    "update events set kind='resume' where kind='finished-unvalidated'",
    "insert into events(time,kind,detail) select max(time),'resume','' from events",
    "insert into events(time,kind,detail) select max(time),'unit-start',(select id from units where idx=0) from events",
])
def test_resume_history_inconsistent_with_attempts_rejected(tmp_path, mutation):
    path = finished(tmp_path, 2)
    if 'unit-start' in mutation and 'insert' in mutation:
        edit(path, 'update units set attempts=2 where idx=0')
    edit(path, mutation)
    with pytest.raises(RuntimeError, match='event'):
        runner.inspect(path)


def test_unit_events_after_crash_need_new_resume(tmp_path):
    path = runner.create(tmp_path, 'crash', 2)
    runner.execute(path)
    with runner.connection(path / 'state.sqlite') as db:
        ids = [r[0] for r in db.execute('select id from units order by idx')]
        # Model a coordinator that crashed during unit 1 and was resumed once.
        db.execute("delete from events where kind='finished-unvalidated'")
        db.execute("update units set state='running',artifact=null,checksum=null,result=null where idx=1")
        db.execute("delete from events where kind='unit-done' and detail=?", (ids[1],))
        runner.setmeta(db, 'state', 'running')
        runner.setmeta(db, 'owner', {**runner.identity(), 'pid': 1, 'start': 'x'})
        runner.setmeta(db, 'current', ids[1])
        runner.setmeta(db, 'source_exhausted', False)
        runner.setmeta(db, 'checkpoint', db.execute("select time from events where kind='unit-done'").fetchone()[0])
    (next(p for p in (path / 'artifacts').iterdir() if ids[1] in p.name)).unlink()
    runner.inspect(path, compatible=False)
    runner.execute(path)
    runner.inspect(path)
    with runner.connection(path / 'state.sqlite', True) as db:
        kinds = [r[0] for r in db.execute('select kind from events order by seq')]
    assert kinds.count('resume') == 2 and kinds[-1] == 'finished-unvalidated'


MUTATED_COLUMNS = ('id', 'idx', 'state', 'attempts', 'artifact', 'checksum', 'result')
HOSTILE = [b'\xff\x00', 1.5, 'text', None, -1, 2**62, float('inf'), 'NaN', '']


@pytest.mark.parametrize('base', ['created', 'finished'])
def test_every_read_failure_is_a_controlled_error(tmp_path, base):
    template = tmp_path / 'template'
    template.mkdir()
    path = finished(template, 2) if base == 'finished' else runner.create(template, 'h', 2)
    snapshot = (path / 'state.sqlite').read_bytes()
    with runner.connection(path / 'state.sqlite', True) as db:
        meta_keys = [r[0] for r in db.execute('select key from meta')]
    cases = [('units', c, v) for c in MUTATED_COLUMNS for v in HOSTILE]
    cases += [('meta', k, v) for k in meta_keys for v in (b'\xff', 'NaN', 'Infinity', '[', '', '1e999', '{}', '[]', 'null')]
    cases += [('events', c, v) for c in ('seq', 'time', 'kind', 'detail') for v in HOSTILE]
    for table, column, value in cases:
        (path / 'state.sqlite').write_bytes(snapshot)
        with runner.connection(path / 'state.sqlite') as db:
            try:
                if table == 'meta':
                    db.execute('update meta set value=? where key=?', (value, column))
                else:
                    db.execute(f'update {table} set {column}=? where rowid=(select max(rowid) from {table})', (value,))
            except sqlite3.IntegrityError:
                continue
        for func in (runner.inspect, runner.status):
            try:
                result = func(path)
                if func is runner.status:
                    json.dumps(result, allow_nan=False)
            except RuntimeError:
                pass
