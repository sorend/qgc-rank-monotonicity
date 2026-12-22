"""Quiescent run copies (schema 1 synthetic runs and schema 2 adapter runs).

Schema 2 runs also copy ``inputs/`` and every ``validation*.json``; ``events.jsonl`` is derived from SQLite
and is rebuilt, not copied.  Both operations publish a new run directory with the original run ID.  The
destination parent must already exist, and source and destination must be on
local filesystems that implement Linux renameat2(RENAME_NOREPLACE).
"""
from __future__ import annotations

from contextlib import closing, contextmanager
import errno
import fcntl
import json
import os
import re
from pathlib import Path
import shutil
import sqlite3
import stat
import tempfile
import warnings

from . import runner

STAGE_PREFIX = '.fuzzy-closeness-stage-'
# Entries a run directory (or a backup of one) may hold. Anything else could be
# data this module would silently drop, so it is refused instead.
COPIED = ('manifest.json', 'state.sqlite', 'artifacts')
COPIED2 = COPIED + ('inputs',)  # schema 2 adds the durable inputs
DERIVED = ('owner.lock', 'progress.json', 'pause.request')  # never copied
DERIVED2 = DERIVED + ('events.jsonl',)  # rebuilt from SQLite after a restore
# Schema 2 validation reports (the current one and preserved earlier ones) are evidence and are copied.
REPORTS = re.compile(r'validation(\.[0-9a-f]{12})?\.json')
# Leftover runner.atomic temp files of derived files (e.g. after SIGKILL).
DERIVED_TEMP = re.compile(r'\.(progress\.json|pause\.request)\.[0-9a-f]{32}\.tmp')
QUIESCENT = {1: ('paused', 'finished-unvalidated'),
             2: ('paused', 'finished-unvalidated', 'failed', 'complete')}
INVENTORY = 'backup-inventory.json'
SIDECARS = ('-journal', '-wal', '-shm')


class PublicationUncertainError(OSError):
    """The new directory was published but a later step failed.

    ``published`` is the destination path. It exists and may be complete, but
    its durability is not confirmed; inspect it rather than retrying over it.
    """

    published = None


def _regular(path):
    if not stat.S_ISREG(path.lstat().st_mode):
        raise RuntimeError(f'not a regular file: {path}')


def _copy_file(source, target):
    _regular(source)
    fd = os.open(source, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as inp, target.open('xb') as out:
        if not stat.S_ISREG(os.fstat(inp.fileno()).st_mode):
            raise RuntimeError(f'not a regular file: {source}')
        shutil.copyfileobj(inp, out)
        out.flush()
        os.fsync(out.fileno())
    if runner.filehash(source) != runner.filehash(target):
        raise RuntimeError(f'copy checksum mismatch: {source}')


def _copy_artifacts(source, target):
    if not stat.S_ISDIR(source.lstat().st_mode):
        raise RuntimeError('artifacts is not a directory')
    target.mkdir()
    for entry in source.iterdir():
        mode = entry.lstat().st_mode
        if stat.S_ISDIR(mode):
            _copy_artifacts(entry, target / entry.name)
        elif stat.S_ISREG(mode):
            _copy_file(entry, target / entry.name)
        else:
            raise RuntimeError(f'unsupported artifact entry: {entry}')
    runner.sync_directory(target)


def _reports(path):
    return sorted(e.name for e in path.iterdir() if REPORTS.fullmatch(e.name))


def _inventory(path, schema=1):
    files = {}
    dirs = []
    for name in ('manifest.json', 'state.sqlite'):
        _regular(path / name)
        files[name] = runner.filehash(path / name)
    def walk(directory):
        if not stat.S_ISDIR(directory.lstat().st_mode):
            raise RuntimeError(f'not a directory: {directory}')
        dirs.append(directory.relative_to(path).as_posix())
        for entry in directory.iterdir():
            mode = entry.lstat().st_mode
            if stat.S_ISDIR(mode):
                walk(entry)
            elif stat.S_ISREG(mode):
                files[entry.relative_to(path).as_posix()] = runner.filehash(entry)
            else:
                raise RuntimeError(f'unsupported artifact entry: {entry}')
    walk(path / 'artifacts')
    if schema == 1:
        return {'version': 1, 'sha256': files, 'dirs': sorted(dirs)}
    walk(path / 'inputs')
    for name in _reports(path):
        _regular(path / name)
        files[name] = runner.filehash(path / name)
    return {'version': 2, 'schema': 2, 'sha256': files, 'dirs': sorted(dirs)}


def _check_inventory(path):
    inventory = path / INVENTORY
    if not os.path.lexists(inventory):
        raise RuntimeError(f'not a backup: missing {INVENTORY}')
    _regular(inventory)
    try:
        recorded = json.loads(inventory.read_bytes())
    except (ValueError, UnicodeError) as exc:
        raise RuntimeError('invalid backup inventory') from exc
    if type(recorded) is not dict or type(recorded.get('version')) is not int:
        raise RuntimeError('invalid backup inventory')
    if recorded != _inventory(path, runner.schema_of(path)):
        raise RuntimeError('backup inventory checksum mismatch')


def _check_entries(path, allowed, ignored=(), schema=1):
    """Refuse any top-level entry that is not explicitly known."""
    for entry in path.iterdir():
        if entry.name.startswith('state.sqlite-') and entry.name[len('state.sqlite'):] in SIDECARS:
            raise RuntimeError(f'SQLite sidecar present: {entry.name}; recovery is required before backup')
        if entry.name in ignored or DERIVED_TEMP.fullmatch(entry.name):
            if not stat.S_ISREG(entry.lstat().st_mode):
                raise RuntimeError(f'not a regular file: {entry}')
        elif entry.name in allowed or (schema == 2 and REPORTS.fullmatch(entry.name)):
            continue
        else:
            raise RuntimeError(f'unsupported top-level entry would not be backed up: {entry.name}')


def _check_header(path):
    """Require the DELETE-journal header without opening the file in SQLite."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as f:
        header = f.read(20)
    if not header.startswith(b'SQLite format 3\x00') or header[18:20] != b'\x01\x01':
        raise RuntimeError('unsupported or invalid SQLite database header (WAL mode is not supported)')


def _check_sidecars(path):
    for suffix in SIDECARS:
        if os.path.lexists(str(path / 'state.sqlite') + suffix):
            raise RuntimeError('SQLite sidecar present; recovery is required before backup')


def _validate_quiescent(path):
    for name in ('manifest.json', 'state.sqlite'):
        _regular(path / name)
    # The current runner only supports DELETE journals and recovery requires a
    # write-capable open. Never recover or change the source during copying:
    # sidecars and the header are checked before any SQLite connection exists,
    # because even a read-only connection to a WAL database creates -wal/-shm.
    _check_sidecars(path)
    _check_header(path / 'state.sqlite')
    schema = runner.schema_of(path)
    manifest = runner.inspect(path, compatible=False)
    if manifest.get('journal') != 'DELETE' or manifest.get('synchronous') != 'EXTRA':
        raise RuntimeError('unsupported checkpoint journal configuration')
    with closing(runner.connection(path / 'state.sqlite', readonly=True)) as db:
        state = runner.getmeta(db, 'state')
        if state not in QUIESCENT[schema] or runner.getmeta(db, 'owner') is not None:
            raise RuntimeError('run is not confirmed quiescent; owner may be live or unknown')
    return manifest


def _publish_noreplace(source, destination):
    runner.publish_dir_noreplace(source, destination)


def _open_lock(source, create):
    """Open owner.lock for flock; never create it when ``create`` is false.

    A read-only backup has no owner.lock and cannot get one, so a restore falls
    back to locking the directory itself. That excludes other copy operations
    but not a coordinator started inside a backup, which is misuse.
    """
    path = source / 'owner.lock'
    flags = os.O_NOFOLLOW | os.O_CLOEXEC
    try:
        return os.open(path, flags | os.O_RDWR | (os.O_CREAT if create else 0), 0o644)
    except FileNotFoundError:
        missing = True
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.EISDIR):
            raise RuntimeError('owner.lock is not a regular file') from exc
        if exc.errno not in (errno.EACCES, errno.EROFS, errno.EPERM):
            raise
        missing = not os.path.lexists(path)
    if missing:
        if create:
            raise RuntimeError('cannot create owner.lock; the source directory is not writable')
        return os.open(source, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    try:
        return os.open(path, flags | os.O_RDONLY)
    except OSError as exc:
        raise RuntimeError(f'cannot open owner.lock: {exc.strerror}') from exc


@contextmanager
def _locked(source, create):
    # Same path and native flock protocol as runner.lock, without any soft
    # fallback, but able to lock through a read-only descriptor.
    if os.sys.platform != 'linux':
        raise RuntimeError('only Linux native locking is supported')
    fd = _open_lock(source, create)
    try:
        mode = os.fstat(fd).st_mode
        if not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
            raise RuntimeError('owner.lock is not a regular file')
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise RuntimeError('another coordinator holds the run lock') from exc
        yield
    finally:
        os.close(fd)


def _abandoned_stages(parent):
    """Stage directories whose creating process no longer holds their lock."""
    found = []
    for entry in parent.iterdir():
        if not entry.name.startswith(STAGE_PREFIX):
            continue
        try:
            fd = os.open(entry, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        except OSError:
            continue
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            found.append(entry)
        except BlockingIOError:
            pass
        finally:
            os.close(fd)
    return sorted(found)


def _copy_run(source, destination, *, restoring):
    source = Path(source).absolute()
    destination = Path(destination).absolute()
    if source.is_symlink() or not source.is_dir():
        raise ValueError('source must be a real run directory')
    if destination.name != source.name:
        raise ValueError('destination must retain the original run ID')
    source = source.resolve()
    parent = destination.parent.resolve(strict=True)
    destination = parent / destination.name
    if source == destination or source in destination.parents or destination in source.parents:
        raise ValueError('source and destination must not overlap')
    if os.path.lexists(destination):
        raise FileExistsError(destination)
    leftovers = _abandoned_stages(parent)
    if leftovers:
        warnings.warn('abandoned backup staging directories (an earlier process was killed); '
                      'verify and delete them manually: ' + ', '.join(map(str, leftovers)), RuntimeWarning, stacklevel=3)
    try:
        # Backing up creates owner.lock like a coordinator would. Restoring
        # never writes to the backup, so it works from read-only storage.
        with _locked(source, create=not restoring):
            schema = runner.schema_of(source)
            copied, derived = (COPIED2, DERIVED2) if schema == 2 else (COPIED, DERIVED)
            _check_entries(source, copied + (INVENTORY,), derived, schema)
            _validate_quiescent(source)
            if restoring or os.path.lexists(source / INVENTORY):
                _check_inventory(source)
            temp = Path(tempfile.mkdtemp(prefix=STAGE_PREFIX, dir=parent))
            stage_lock = os.open(temp, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
            try:
                fcntl.flock(stage_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                stage = temp / source.name
                stage.mkdir()
                _copy_file(source / 'manifest.json', stage / 'manifest.json')
                _copy_artifacts(source / 'artifacts', stage / 'artifacts')
                if schema == 2:
                    _copy_artifacts(source / 'inputs', stage / 'inputs')
                    for name in _reports(source):
                        _copy_file(source / name, stage / name)
                with closing(runner.connection(source / 'state.sqlite', readonly=True)) as src:
                    with closing(sqlite3.connect(stage / 'state.sqlite')) as dst:
                        src.backup(dst)
                with (stage / 'state.sqlite').open('rb') as db_file:
                    os.fsync(db_file.fileno())
                _check_sidecars(source)  # the copy must not have disturbed the source
                _validate_quiescent(stage)
                if not restoring:
                    raw = (runner.canonical(_inventory(stage, schema)) + '\n').encode()
                    with (stage / INVENTORY).open('xb') as inventory:
                        inventory.write(raw)
                        inventory.flush()
                        os.fsync(inventory.fileno())
                    _check_inventory(stage)
                # Last look, after every SQLite open: exactly the expected
                # entries, so no sidecar or stray file can be published.
                _check_entries(stage, copied if restoring else copied + (INVENTORY,), schema=schema)
                runner.sync_directory(stage)
                _publish_noreplace(stage, destination)
                try:
                    runner.sync_directory(parent)
                except OSError as exc:
                    error = PublicationUncertainError(
                        exc.errno, f'published {destination} but durability is uncertain: {exc.strerror or exc}')
                    error.published = destination
                    raise error from exc
            finally:
                os.close(stage_lock)
                shutil.rmtree(temp, ignore_errors=True)
    except sqlite3.Error as exc:
        raise RuntimeError(f'SQLite database is not usable: {exc}') from exc
    return destination


def backup(source, destination):
    """Copy a quiescent run to a new destination, without replacing anything."""
    return _copy_run(source, destination, restoring=False)


def restore(source, destination):
    """Restore a quiescent backup to a new run directory, never in place."""
    return _copy_run(source, destination, restoring=True)
