"""Synthetic-only backup and restore tests."""
import json
import os
from pathlib import Path
import shutil
import signal
import sqlite3
import subprocess
import sys
import time

import pytest

from fuzzy_closeness import backup, runner


@pytest.fixture
def finished(tmp_path):
    source = runner.create(tmp_path / 'runs', 'synthetic', 3)
    runner.execute(source)
    return source


def destination(tmp_path, parent):
    directory = tmp_path / parent
    directory.mkdir()
    return directory / 'synthetic'


def test_backup_and_restore_committed_artifacts(finished, tmp_path):
    orphan = finished / 'artifacts' / 'orphan'
    orphan.write_bytes(b'uncommitted but preserved')
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    restored = backup.restore(copy, destination(tmp_path, 'restored'))
    assert runner.inspect(restored, compatible=False)['run_id'] == 'synthetic'
    assert (restored / 'artifacts' / 'orphan').read_bytes() == orphan.read_bytes()
    with sqlite3.connect(finished / 'state.sqlite') as original, sqlite3.connect(restored / 'state.sqlite') as result:
        assert original.execute('select * from units order by idx').fetchall() == result.execute('select * from units order by idx').fetchall()
        assert result.execute('pragma integrity_check').fetchone() == ('ok',)


def test_refuses_existing_destination(finished, tmp_path):
    dest = destination(tmp_path, 'backups')
    dest.mkdir()
    (dest / 'keep').write_text('original')
    with pytest.raises(FileExistsError):
        backup.backup(finished, dest)
    assert (dest / 'keep').read_text() == 'original'


def test_refuses_created_run(tmp_path):
    source = runner.create(tmp_path / 'runs', 'synthetic', 1)
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError, match='quiescent'):
        backup.backup(source, dest)
    assert not dest.exists()


def test_paused_run_can_be_backed_up(finished, tmp_path):
    with runner.connection(finished / 'state.sqlite') as db:
        with db:
            runner.setmeta(db, 'state', 'paused')
            runner.setmeta(db, 'source_exhausted', False)
            db.execute("delete from events where kind='finished-unvalidated'")
            runner.event(db, 'paused')
    result = backup.backup(finished, destination(tmp_path, 'backups'))
    assert runner.status(result)['state'] == 'paused'


def test_refuses_locked_run(finished, tmp_path):
    dest = destination(tmp_path, 'backups')
    with runner.lock(finished):
        with pytest.raises(RuntimeError, match='lock'):
            backup.backup(finished, dest)
    assert not dest.exists()


@pytest.mark.parametrize('damage', ['artifact', 'symlink', 'sidecar', 'database'])
def test_refuses_damage(finished, tmp_path, damage):
    artifact = next((finished / 'artifacts').iterdir())
    if damage == 'artifact':
        artifact.write_text('bad')
    elif damage == 'symlink':
        (finished / 'artifacts' / 'link').symlink_to(artifact)
    elif damage == 'sidecar':
        (finished / 'state.sqlite-journal').write_bytes(b'unknown')
    else:
        (finished / 'state.sqlite').write_bytes(b'not sqlite')
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError):
        backup.backup(finished, dest)
    assert not dest.exists()
    assert list(dest.parent.iterdir()) == []


def test_publication_failure_keeps_original(finished, tmp_path, monkeypatch):
    dest = destination(tmp_path, 'backups')
    def fail(*args):
        raise OSError('simulated disk failure')
    monkeypatch.setattr(backup, '_publish_noreplace', fail)
    with pytest.raises(OSError, match='simulated'):
        backup.backup(finished, dest)
    assert not dest.exists()
    assert runner.inspect(finished, compatible=False)
    assert list(dest.parent.iterdir()) == []


def test_atomic_no_replace_race(finished, tmp_path, monkeypatch):
    dest = destination(tmp_path, 'backups')
    publish = backup._publish_noreplace
    def race(stage, target):
        target.mkdir()
        (target / 'keep').write_text('racer')
        publish(stage, target)
    monkeypatch.setattr(backup, '_publish_noreplace', race)
    with pytest.raises(OSError):
        backup.backup(finished, dest)
    assert (dest / 'keep').read_text() == 'racer'
    assert list(dest.parent.iterdir()) == [dest]


@pytest.mark.parametrize('owner', ['foreign', 'live'])
def test_owner_fails_closed(finished, tmp_path, owner):
    with runner.connection(finished / 'state.sqlite') as db:
        with db:
            runner.setmeta(db, 'state', 'running')
            runner.setmeta(db, 'source_exhausted', False)
            identity = runner.identity() if owner == 'live' else {'host': 'foreign', 'boot': 'unknown', 'pid': 1, 'start': '1'}
            runner.setmeta(db, 'owner', identity)
            db.execute("delete from events where kind='finished-unvalidated'")
            runner.event(db, 'resume')
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError, match='quiescent'):
        backup.backup(finished, dest)
    assert not dest.exists()


def test_restore_rejects_corrupted_backup(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    next((copy / 'artifacts').iterdir()).write_text('corrupt')
    dest = destination(tmp_path, 'restored')
    with pytest.raises(RuntimeError, match='corrupt'):
        backup.restore(copy, dest)
    assert not dest.exists()


def test_restore_rejects_corrupt_orphan(finished, tmp_path):
    (finished / 'artifacts' / 'orphan').write_bytes(b'original')
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    (copy / 'artifacts' / 'orphan').write_bytes(b'changed')
    dest = destination(tmp_path, 'restored')
    with pytest.raises(RuntimeError, match='inventory'):
        backup.restore(copy, dest)
    assert not dest.exists()


def listing(path):
    return sorted((p.relative_to(path).as_posix(), p.stat().st_mtime_ns, p.stat().st_size)
                  for p in [path, *path.rglob('*')])


def set_wal(source):
    connection = sqlite3.connect(source / 'state.sqlite')
    connection.execute('pragma journal_mode=wal')
    connection.close()
    assert not (source / 'state.sqlite-wal').exists()
    assert (source / 'state.sqlite').read_bytes()[18:20] == b'\x02\x02'


def stop_if_sqlite_opened(monkeypatch):
    def fail(*args, **kwargs):
        raise AssertionError('SQLite connection opened before rejection')
    monkeypatch.setattr(runner, 'connection', fail)
    monkeypatch.setattr(sqlite3, 'connect', fail)


# D1: WAL header

def test_wal_header_rejected_before_sqlite_opens(finished, tmp_path, monkeypatch):
    set_wal(finished)
    before = listing(finished)
    content = (finished / 'state.sqlite').read_bytes()
    stop_if_sqlite_opened(monkeypatch)
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError, match='WAL'):
        backup.backup(finished, dest)
    assert not dest.exists()
    assert list(dest.parent.iterdir()) == []
    assert not (finished / 'state.sqlite-wal').exists()
    assert not (finished / 'state.sqlite-shm').exists()
    assert (finished / 'state.sqlite').read_bytes() == content
    assert [name for name, *_ in listing(finished)] == [name for name, *_ in before] + ['owner.lock'] * (not (finished / 'owner.lock').exists())


def test_wal_header_backup_cannot_be_restored(finished, tmp_path, monkeypatch):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    set_wal(copy)
    stop_if_sqlite_opened(monkeypatch)
    dest = destination(tmp_path, 'restored')
    with pytest.raises(RuntimeError, match='WAL'):
        backup.restore(copy, dest)
    assert not dest.exists()
    assert not (copy / 'state.sqlite-wal').exists()


def test_backup_publishes_no_sidecars(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    assert sorted(p.name for p in copy.iterdir()) == ['artifacts', 'backup-inventory.json', 'manifest.json', 'state.sqlite']
    assert sorted(p.name for p in finished.iterdir() if p.name.startswith('state.sqlite')) == ['state.sqlite']


def test_source_disturbed_during_copy_is_not_published(finished, tmp_path, monkeypatch):
    original = runner.connection
    def disturb(path, readonly=False):
        (finished / 'state.sqlite-wal').write_bytes(b'')
        return original(path, readonly)
    monkeypatch.setattr(runner, 'connection', disturb)
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError, match='sidecar'):
        backup.backup(finished, dest)
    assert list(dest.parent.iterdir()) == []


# Owners and hot journals

def test_dead_owner_fails_closed(finished, tmp_path):
    child = subprocess.Popen([sys.executable, '-c', 'pass'])
    child.wait()
    with runner.connection(finished / 'state.sqlite') as db:
        with db:
            runner.setmeta(db, 'state', 'running')
            runner.setmeta(db, 'source_exhausted', False)
            identity = runner.identity() | {'pid': child.pid, 'start': '1'}
            runner.setmeta(db, 'owner', identity)
            db.execute("delete from events where kind='finished-unvalidated'")
            runner.event(db, 'resume')
    assert runner.status(finished)['state'] == 'stale/unknown'
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError, match='quiescent'):
        backup.backup(finished, dest)
    assert list(dest.parent.iterdir()) == []


def test_sigkilled_coordinator_is_locked_then_stale(tmp_path):
    source = runner.create(tmp_path / 'runs', 'synthetic', 200, delay=0.05)
    code = 'import sys; from fuzzy_closeness import runner; runner.execute(sys.argv[1])'
    env = dict(os.environ, PYTHONPATH=str(Path(backup.__file__).parents[1]))
    child = subprocess.Popen([sys.executable, '-c', code, str(source)], env=env,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        deadline = time.monotonic() + 20
        while runner.status(source)['state'] != 'running':
            assert child.poll() is None and time.monotonic() < deadline
            time.sleep(0.05)
        dest = destination(tmp_path, 'backups')
        with pytest.raises(RuntimeError, match='lock'):
            backup.backup(source, dest)
        child.send_signal(signal.SIGKILL)
        child.wait()
        with pytest.raises(RuntimeError, match='quiescent'):
            backup.backup(source, dest)
        assert list(dest.parent.iterdir()) == []
    finally:
        child.kill()
        child.wait()


def test_genuine_hot_journal_is_refused_untouched(finished, tmp_path):
    hot = tmp_path / 'hot' / 'synthetic'
    hot.parent.mkdir()
    holder = sqlite3.connect(finished / 'state.sqlite', isolation_level=None)
    try:
        holder.execute('pragma journal_mode=delete')
        holder.execute('pragma cache_size=1')
        holder.execute('begin')
        holder.execute("update events set detail=detail || ?", ('x' * 5000,))
        holder.execute("insert into events(time,kind,detail) select time,kind,detail from events")
        holder.execute("update meta set value=value")
        assert (finished / 'state.sqlite-journal').stat().st_size > 0
        shutil.copytree(finished, hot)
    finally:
        holder.execute('rollback')
        holder.close()
    journal = hot / 'state.sqlite-journal'
    assert journal.stat().st_size > 0
    before = {p.name: p.read_bytes() for p in hot.iterdir() if p.is_file()}
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError, match='sidecar'):
        backup.backup(hot, dest)
    assert {p.name: p.read_bytes() for p in hot.iterdir() if p.is_file() and p.name != 'owner.lock'} == \
        {k: v for k, v in before.items() if k != 'owner.lock'}
    assert not dest.exists()


# D2: unknown top-level entries

@pytest.mark.parametrize('entry', ['inputs', 'validation.json', 'events.jsonl', 'stray.txt', 'run.log'])
def test_unknown_top_level_entries_refuse_backup(finished, tmp_path, entry):
    if entry == 'inputs':
        (finished / 'inputs').mkdir()
        (finished / 'inputs' / 'data.csv').write_text('x')
    else:
        (finished / entry).write_text('{}')
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError, match=entry):
        backup.backup(finished, dest)
    assert list(dest.parent.iterdir()) == []


def test_unknown_top_level_entry_refuses_restore(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    (copy / 'inputs').mkdir()
    dest = destination(tmp_path, 'restored')
    with pytest.raises(RuntimeError, match='inputs'):
        backup.restore(copy, dest)
    assert list(dest.parent.iterdir()) == []


def test_derived_files_are_ignored_not_copied(finished, tmp_path):
    (finished / 'pause.request').write_text('pause\n')
    assert (finished / 'progress.json').exists()
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    assert sorted(p.name for p in copy.iterdir()) == ['artifacts', 'backup-inventory.json', 'manifest.json', 'state.sqlite']


def test_derived_atomic_temp_files_are_ignored(finished, tmp_path):
    (finished / ('.progress.json.' + '0' * 32 + '.tmp')).write_text('partial')
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    assert sorted(p.name for p in copy.iterdir()) == ['artifacts', 'backup-inventory.json', 'manifest.json', 'state.sqlite']
    (finished / '.manifest.json.tmp').write_text('x')
    with pytest.raises(RuntimeError, match='unsupported top-level'):
        backup.backup(finished, destination(tmp_path, 'second'))


def test_derived_entry_must_be_regular_file(finished, tmp_path):
    (finished / 'progress.json').unlink()
    (finished / 'progress.json').symlink_to(finished / 'manifest.json')
    with pytest.raises(RuntimeError, match='regular'):
        backup.backup(finished, destination(tmp_path, 'backups'))


def test_stage_check_rejects_unexpected_entries(finished, tmp_path):
    stage = tmp_path / 'stage'
    stage.mkdir()
    for name in backup.COPIED:
        (stage / name).write_text('')
    backup._check_entries(stage, backup.COPIED)
    (stage / 'state.sqlite-wal').write_text('')
    with pytest.raises(RuntimeError, match='wal'):
        backup._check_entries(stage, backup.COPIED)


def test_empty_directory_added_to_backup_is_detected(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    (copy / 'artifacts' / 'sub').mkdir()
    dest = destination(tmp_path, 'restored')
    with pytest.raises(RuntimeError, match='inventory'):
        backup.restore(copy, dest)
    assert not dest.exists()


def test_empty_artifact_directory_round_trips(finished, tmp_path):
    (finished / 'artifacts' / 'empty').mkdir()
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    restored = backup.restore(copy, destination(tmp_path, 'restored'))
    assert (restored / 'artifacts' / 'empty').is_dir()


# D3: read-only storage and locking

@pytest.mark.skipif(os.geteuid() == 0, reason='root ignores directory permissions')
def test_restore_from_read_only_backup_does_not_mutate_it(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    before = listing(copy)
    for path in [copy, *copy.rglob('*')]:
        path.chmod(0o555 if path.is_dir() else 0o444)
    try:
        restored = backup.restore(copy, destination(tmp_path, 'restored'))
        assert listing(copy) == before
        assert not (copy / 'owner.lock').exists()
        assert runner.inspect(restored, compatible=False)['run_id'] == 'synthetic'
    finally:
        for path in [copy, *copy.rglob('*')]:
            path.chmod(0o755 if path.is_dir() else 0o644)


@pytest.mark.skipif(os.geteuid() == 0, reason='root ignores directory permissions')
def test_backup_from_read_only_source_without_lock_fails_controlled(finished, tmp_path):
    (finished / 'owner.lock').unlink(missing_ok=True)
    finished.chmod(0o555)
    try:
        dest = destination(tmp_path, 'backups')
        with pytest.raises(RuntimeError, match='owner.lock'):
            backup.backup(finished, dest)
        assert list(dest.parent.iterdir()) == []
    finally:
        finished.chmod(0o755)


@pytest.mark.skipif(os.geteuid() == 0, reason='root ignores file permissions')
def test_backup_from_read_only_source_with_existing_lock(finished, tmp_path):
    (finished / 'owner.lock').touch()
    (finished / 'owner.lock').chmod(0o444)
    finished.chmod(0o555)
    try:
        result = backup.backup(finished, destination(tmp_path, 'backups'))
        assert runner.status(result)['state'] == 'finished-unvalidated'
    finally:
        finished.chmod(0o755)


def test_restore_never_creates_owner_lock(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    backup.restore(copy, destination(tmp_path, 'restored'))
    assert not (copy / 'owner.lock').exists()


def test_restore_of_locked_backup_is_refused(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    dest = destination(tmp_path, 'restored')
    fd = os.open(copy, os.O_RDONLY | os.O_DIRECTORY)
    import fcntl
    fcntl.flock(fd, fcntl.LOCK_EX)
    try:
        with pytest.raises(RuntimeError, match='lock'):
            backup.restore(copy, dest)
    finally:
        os.close(fd)
    assert list(dest.parent.iterdir()) == []
    with runner.lock(copy):
        with pytest.raises(RuntimeError, match='lock'):
            backup.restore(copy, dest)


def test_owner_lock_symlink_refused(finished, tmp_path):
    (finished / 'owner.lock').unlink(missing_ok=True)
    (finished / 'owner.lock').symlink_to(finished / 'manifest.json')
    with pytest.raises(RuntimeError, match='owner.lock'):
        backup.backup(finished, destination(tmp_path, 'backups'))


# D4: staging directories

def test_no_stage_left_after_success(finished, tmp_path):
    dest = destination(tmp_path, 'backups')
    backup.backup(finished, dest)
    assert list(dest.parent.iterdir()) == [dest]


def test_abandoned_stage_is_reported_not_deleted(finished, tmp_path):
    dest = destination(tmp_path, 'backups')
    stale = dest.parent / (backup.STAGE_PREFIX + 'dead')
    stale.mkdir()
    (stale / 'partial').write_text('x')
    with pytest.warns(RuntimeWarning, match='abandoned'):
        backup.backup(finished, dest)
    assert (stale / 'partial').read_text() == 'x'


def test_stage_of_live_backup_is_not_reported(finished, tmp_path):
    import fcntl
    dest = destination(tmp_path, 'backups')
    live = dest.parent / (backup.STAGE_PREFIX + 'live')
    live.mkdir()
    fd = os.open(live, os.O_RDONLY | os.O_DIRECTORY)
    fcntl.flock(fd, fcntl.LOCK_EX)
    try:
        assert backup._abandoned_stages(dest.parent) == []
    finally:
        os.close(fd)
    assert backup._abandoned_stages(dest.parent) == [live]


# D5: failure after publication

def test_post_publication_fsync_failure_is_distinguishable(finished, tmp_path, monkeypatch):
    dest = destination(tmp_path, 'backups')
    parent = dest.parent.resolve()
    real = runner.sync_directory
    def fail(path):
        if Path(path).resolve() == parent:
            raise OSError(5, 'simulated parent fsync failure')
        return real(path)
    monkeypatch.setattr(runner, 'sync_directory', fail)
    with pytest.raises(backup.PublicationUncertainError, match='durability') as info:
        backup.backup(finished, dest)
    assert isinstance(info.value, OSError)
    assert info.value.published == parent / 'synthetic'
    assert (dest / 'manifest.json').is_file()
    assert list(parent.iterdir()) == [parent / 'synthetic']
    with pytest.raises(FileExistsError):
        backup.backup(finished, dest)
    monkeypatch.setattr(runner, 'sync_directory', real)
    assert runner.inspect(dest, compatible=False)['run_id'] == 'synthetic'


def test_pre_publication_failure_is_not_uncertain(finished, tmp_path, monkeypatch):
    dest = destination(tmp_path, 'backups')
    monkeypatch.setattr(backup, '_publish_noreplace', lambda *a: (_ for _ in ()).throw(OSError('x')))
    with pytest.raises(OSError) as info:
        backup.backup(finished, dest)
    assert not isinstance(info.value, backup.PublicationUncertainError)


# D6: controlled errors

def test_restore_without_inventory_is_controlled(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    (copy / 'backup-inventory.json').unlink()
    dest = destination(tmp_path, 'restored')
    with pytest.raises(RuntimeError, match='not a backup'):
        backup.restore(copy, dest)
    assert list(dest.parent.iterdir()) == []


def test_boolean_inventory_version_rejected(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    inventory = copy / 'backup-inventory.json'
    data = json.loads(inventory.read_text())
    data['version'] = True
    inventory.write_text(json.dumps(data))
    with pytest.raises(RuntimeError, match='inventory'):
        backup.restore(copy, destination(tmp_path, 'restored'))


def test_inventory_wrong_shape_rejected(finished, tmp_path):
    copy = backup.backup(finished, destination(tmp_path, 'backups'))
    (copy / 'backup-inventory.json').write_text('[]')
    with pytest.raises(RuntimeError, match='inventory'):
        backup.restore(copy, destination(tmp_path, 'restored'))


def test_garbled_database_body_is_controlled_error(finished, tmp_path):
    content = bytearray((finished / 'state.sqlite').read_bytes())
    content[100:] = b'\xff' * (len(content) - 100)
    (finished / 'state.sqlite').write_bytes(bytes(content))
    dest = destination(tmp_path, 'backups')
    with pytest.raises(RuntimeError):
        backup.backup(finished, dest)
    assert list(dest.parent.iterdir()) == []


# --- schema 2 (adapter) runs: inputs/, validation reports, lifecycle states --------------------------------

from test_runner_adapters import PILOT, PILOT_UNITS, canon, pause_after  # noqa: E402
from fuzzy_closeness import adapters  # noqa: E402


def adapter_run(tmp_path, name='adapter', stop_after=None, monkeypatch=None):
    path = runner.create_run(tmp_path / 'runs', name, 'pilot-fixture', PILOT)
    if stop_after:
        with monkeypatch.context() as m:
            pause_after(m, path, stop_after)
            runner.execute(path)
    else:
        runner.execute(path)
    return path


def dest2(tmp_path, parent, name='adapter'):
    directory = tmp_path / parent
    directory.mkdir(exist_ok=True)
    return directory / name


def test_schema2_complete_run_round_trips_with_inputs_and_report(tmp_path):
    source = adapter_run(tmp_path)
    runner.validate(source, write_report=True)
    assert (source / 'events.jsonl').exists() and (source / 'progress.json').exists()
    copy = backup.backup(source, dest2(tmp_path, 'backups'))
    assert sorted(p.name for p in copy.iterdir()) == ['artifacts', 'backup-inventory.json', 'inputs', 'manifest.json',
                                                      'state.sqlite', 'validation.json']
    inventory = json.loads((copy / 'backup-inventory.json').read_text())
    assert inventory['version'] == 2 and inventory['schema'] == 2
    assert 'validation.json' in inventory['sha256'] and any(k.startswith('inputs/') for k in inventory['sha256'])
    restored = backup.restore(copy, dest2(tmp_path, 'restored'))
    assert sorted(p.name for p in restored.iterdir()) == ['artifacts', 'inputs', 'manifest.json', 'state.sqlite',
                                                          'validation.json']
    assert canon(restored) == canon(source)
    assert runner.status(restored)['state'] == 'complete'
    runner.inspect(restored)  # the same code and environment: full compatibility check passes too
    report = runner.validate(restored)  # re-evaluates every unit from the restored persisted graphs
    assert report['passed'] and report['adapter_validation']['notes']['units_reevaluated'] == PILOT_UNITS
    assert runner.refresh_derived(restored)['state'] == 'complete'  # derived files are rebuilt, not copied
    assert (restored / 'events.jsonl').read_bytes() == (source / 'events.jsonl').read_bytes()


def test_schema2_paused_backup_restores_and_resumes_to_the_uninterrupted_result(tmp_path, monkeypatch):
    reference = adapter_run(tmp_path, 'reference')
    paused = adapter_run(tmp_path, 'adapter', stop_after=7, monkeypatch=monkeypatch)
    copy = backup.backup(paused, dest2(tmp_path, 'backups'))
    restored = backup.restore(copy, dest2(tmp_path, 'restored'))
    assert runner.status(restored)['counts'] == {'done': 7, 'pending': 1}
    runner.execute(restored)
    assert canon(restored) == canon(reference)
    assert runner.validate(restored, write_report=True)['passed']
    assert runner.status(paused)['state'] == 'paused'  # the original is untouched


def test_schema2_failed_and_finished_with_preserved_reports_are_backed_up(tmp_path, monkeypatch):
    path = runner.create_run(tmp_path / 'runs', 'adapter', 'counter-fixture', {'total_units': 4, 'raise_indices': [1]})
    runner.execute(path)
    runner.validate(path, write_report=True)
    runner.validate(path, write_report=True)  # preserves the first (failing) report as validation.<sha12>.json
    names = sorted(p.name for p in path.glob('validation*.json'))
    assert len(names) == 2
    copy = backup.backup(path, dest2(tmp_path, 'backups'))
    assert sorted(p.name for p in copy.glob('validation*.json')) == names
    restored = backup.restore(copy, dest2(tmp_path, 'restored'))
    assert sorted(p.name for p in restored.glob('validation*.json')) == names
    assert runner.status(restored)['outcomes']['failed'] == 1
    # a failed lifecycle is quiescent too
    failing = runner.create_run(tmp_path / 'runs', 'lifecycle', 'counter-fixture', {'total_units': 3})
    with monkeypatch.context() as m, pytest.raises(RuntimeError):
        m.setattr(adapters.CounterFixture, 'produce', lambda self, c, r: (_ for _ in ()).throw(RuntimeError('boom')))
        runner.execute(failing)
    assert runner.status(failing)['state'] == 'failed'
    restored = backup.restore(backup.backup(failing, dest2(tmp_path, 'b2', 'lifecycle')), dest2(tmp_path, 'r2', 'lifecycle'))
    runner.execute(restored)
    assert runner.validate(restored, write_report=True)['passed']


def test_schema2_created_running_and_stale_runs_are_refused(tmp_path):
    created = runner.create_run(tmp_path / 'runs', 'created', 'counter-fixture', {'total_units': 2})
    with pytest.raises(RuntimeError, match='quiescent'):
        backup.backup(created, dest2(tmp_path, 'b', 'created'))
    stale = runner.create_run(tmp_path / 'runs', 'stale', 'counter-fixture', {'total_units': 2})
    with runner.connection(stale / 'state.sqlite') as db:
        with db:
            runner.setmeta(db, 'state', 'running')
            runner.setmeta(db, 'owner', {**runner.identity(), 'pid': 1, 'start': 'x'})
    with pytest.raises(RuntimeError):
        backup.backup(stale, dest2(tmp_path, 'b', 'stale'))
    assert list((tmp_path / 'b').iterdir()) == []


@pytest.mark.parametrize('damage', ['input-flip', 'input-delete', 'input-extra', 'artifact-flip', 'report-flip',
                                    'report-delete', 'stray-entry', 'inputs-missing'])
def test_schema2_restore_rejects_a_damaged_backup(tmp_path, damage):
    source = adapter_run(tmp_path)
    runner.validate(source, write_report=True)
    copy = backup.backup(source, dest2(tmp_path, 'backups'))
    first_input = next((copy / 'inputs').iterdir())
    if damage == 'input-flip':
        first_input.write_bytes(first_input.read_bytes()[:-2] + b'[]')
    elif damage == 'input-delete':
        first_input.unlink()
    elif damage == 'input-extra':
        (copy / 'inputs' / ('f' * 64 + '.json')).write_text('{}')
    elif damage == 'artifact-flip':
        artifact = next((copy / 'artifacts').iterdir())
        artifact.write_bytes(artifact.read_bytes() + b' ')
    elif damage == 'report-flip':
        report = copy / 'validation.json'
        report.write_bytes(report.read_bytes().replace(b'"passed":true', b'"passed":false'))
    elif damage == 'report-delete':
        (copy / 'validation.json').unlink()
    elif damage == 'stray-entry':
        (copy / 'run.log').write_text('x')
    else:
        shutil.rmtree(copy / 'inputs')
    dest = dest2(tmp_path, 'restored')
    with pytest.raises(RuntimeError):
        backup.restore(copy, dest)
    assert not dest.exists() and list(dest.parent.iterdir()) == []


def test_schema2_backup_refuses_a_damaged_source_and_unknown_entries(tmp_path):
    source = adapter_run(tmp_path)
    target = next((source / 'inputs').iterdir())
    original = target.read_bytes()
    target.write_bytes(original[:-2] + b'[]')
    with pytest.raises(RuntimeError, match='input'):
        backup.backup(source, dest2(tmp_path, 'b1'))
    target.write_bytes(original)
    (source / 'stray.txt').write_text('x')
    with pytest.raises(RuntimeError, match='stray.txt'):
        backup.backup(source, dest2(tmp_path, 'b2'))
    (source / 'stray.txt').unlink()
    (source / 'events.jsonl').write_bytes(b'garbage')  # derived: ignored, not copied, never a reason to refuse
    copy = backup.backup(source, dest2(tmp_path, 'b3'))
    assert not (copy / 'events.jsonl').exists()
    assert (source / 'events.jsonl').read_bytes() == b'garbage'


def test_schema1_runs_keep_refusing_schema2_only_entries(finished, tmp_path):
    for entry in ('events.jsonl', 'validation.json'):
        (finished / entry).write_text('{}')
        with pytest.raises(RuntimeError, match=entry):
            backup.backup(finished, destination(tmp_path, 'schema1-' + entry.split('.')[0]))
        (finished / entry).unlink()
