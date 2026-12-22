"""Durable checkpointed runner: legacy synthetic-v1 (schema 1) and adapter-based runs (schema 2).

Schema 1 is the original synthetic-only prototype.  Schema 2 hosts registered adapters through
``adapters.py``; the coordinator here owns every durable write.  See research/r-runtime-notes.md."""
from __future__ import annotations

from contextlib import closing
from collections import Counter
import ctypes
import errno
import functools
import hashlib
import heapq
import importlib.metadata
import itertools
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import socket
import sqlite3
import stat
import subprocess
import sys
import threading
import time
import uuid

from filelock import UnixFileLock, Timeout

from . import adapters

SCHEMA = 1
UNIT_STATES = ('pending', 'running', 'done')
LIFECYCLE_STATES = ('created', 'running', 'paused', 'finished-unvalidated')
# Implausible before this (2001-09) and beyond now plus this slack; wall-clock based, so a large clock step
# makes validation fail closed rather than accept the history.
MIN_EPOCH = 1e9
CLOCK_SLACK = 86400
# Errors that malformed or hostile state can provoke while reading; they become controlled RuntimeErrors.
MALFORMED_STATE_ERRORS = (sqlite3.Error, IndexError, KeyError, TypeError, ValueError, AttributeError,
                          OverflowError, RecursionError)
ROOT = Path(__file__).resolve().parents[2]
LOADED_RUNNER_HASH = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def filehash(path):
    return digest(Path(path).read_bytes())


def now():
    return time.time()


def sync_directory(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def atomic(path, data):
    path = Path(path)
    tmp = path.with_name('.' + path.name + '.' + uuid.uuid4().hex + '.tmp')
    try:
        with tmp.open('xb') as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
        sync_directory(path.parent)
    finally:
        tmp.unlink(missing_ok=True)


def identity():
    # /proc start time distinguishes a reused PID; Linux is the supported platform.
    pid = os.getpid()
    return {'host': socket.gethostname(), 'boot': Path('/proc/sys/kernel/random/boot_id').read_text().strip(),
            'pid': pid, 'start': proc_start(pid)}


def proc_start(pid):
    try:
        text = Path(f'/proc/{pid}/stat').read_text()
        return text[text.rfind(')') + 2:].split()[19]
    except FileNotFoundError:
        return None


def check_previous_owner(owner, adopt=False):
    """Refuse a live or unprovable previous owner.  Returns None when there was none or it was dead without
    the operator's say-so, else the reason the owner was adopted (``ADOPTION_REASONS``): only with ``adopt``
    (the explicit ``resume --adopt-stale-owner``), only on the owning host, and only for an owner that is dead
    or from an earlier boot of this host (after a reboot no recorded process can be alive)."""
    if not owner:
        return None
    current = identity()
    if owner['host'] != current['host']:
        raise RuntimeError('foreign host ownership: manual investigation required (a run cannot be adopted '
                           'from another host)')
    if owner['boot'] != current['boot']:
        if adopt:
            return 'foreign boot'
        raise RuntimeError('previous owner is from another boot of this host (reboot or power loss?): '
                           'check that no other process works on this run, then resume with --adopt-stale-owner')
    if proc_start(owner['pid']) == owner['start']:
        raise RuntimeError('previous owner process is still alive')
    return 'dead owner' if adopt else None


def valid_owner(owner):
    return (isinstance(owner, dict) and set(owner) == {'host', 'boot', 'pid', 'start'}
            and type(owner['pid']) is int and 0 < owner['pid'] < 2**31
            and all(isinstance(owner[k], str) and owner[k] for k in ('host', 'boot', 'start')))


def sources():
    paths = [Path(__file__).resolve(), ROOT / 'src/fuzzy_closeness/__init__.py',
             ROOT / 'experiments/runner.py', ROOT / 'pyproject.toml', ROOT / 'uv.lock']
    result = {str(p.relative_to(ROOT)): filehash(p) for p in paths}
    if result['src/fuzzy_closeness/runner.py'] != LOADED_RUNNER_HASH:
        raise RuntimeError('loaded runner source changed on disk; restart the process')
    return result


def git_provenance():
    def git(*args):
        result = subprocess.run(['git', '-C', str(ROOT), *args], capture_output=True, text=True, check=True)
        return result.stdout.strip()
    try:
        return {'revision': git('rev-parse', 'HEAD'),
                'status_porcelain_selected_paths': git('status', '--porcelain=v1', '--untracked-files=all', '--',
                    'src/fuzzy_closeness/runner.py', 'src/fuzzy_closeness/__init__.py',
                    'experiments/runner.py', 'pyproject.toml', 'uv.lock')}
    except (OSError, subprocess.CalledProcessError) as exc:
        return {'revision': None, 'status_porcelain_selected_paths': None, 'unavailable': str(exc)}


def environment():
    if sqlite3.sqlite_version != '3.53.1':
        raise RuntimeError('SQLite 3.53.1 required')
    with sqlite3.connect(':memory:') as db:
        source_id = db.execute('select sqlite_source_id()').fetchone()[0]
        options = [r[0] for r in db.execute('pragma compile_options')]
    import _sqlite3
    distributions = sorted([d.metadata['Name'], d.version] for d in importlib.metadata.distributions()
                           if d.metadata.get('Name'))
    return {'python': sys.version, 'python_executable_sha256': filehash(Path(sys.executable).resolve()),
            'sqlite_extension_sha256': filehash(_sqlite3.__file__) if getattr(_sqlite3, '__file__', None) else None,
            'sqlite_module_origin': _sqlite3.__spec__.origin,
            'distributions': distributions, 'sqlite': sqlite3.sqlite_version, 'sqlite_source_id': source_id,
            'sqlite_compile_options': options, 'filelock': importlib.metadata.version('filelock'),
            'platform': platform.platform()}


# A writer waits this long for readers to leave (SQLite busy timeout) and then retries a locked commit for up
# to COMMIT_PATIENCE seconds in total; a reader never holds a read transaction for longer than one page.
WRITER_TIMEOUT = 30
COMMIT_PATIENCE = 600


class WriterConnection(sqlite3.Connection):
    """A commit blocked by a reader is transient: SQLite keeps the transaction open, so retry it."""

    def commit(self):
        deadline = time.monotonic() + COMMIT_PATIENCE
        while True:
            try:
                return super().commit()
            except sqlite3.OperationalError as exc:
                if 'locked' not in str(exc) and 'busy' not in str(exc) or time.monotonic() >= deadline:
                    raise
                time.sleep(0.05)

    def __exit__(self, exc_type, exc, tb):  # the context manager does not go through commit()
        if exc_type is not None:
            return super().__exit__(exc_type, exc, tb)
        try:
            self.commit()
        except BaseException:
            self.rollback()
            raise
        return False


def connection(path, readonly=False):
    if readonly:
        db = sqlite3.connect(path.as_uri() + '?mode=ro', uri=True, timeout=2)
    else:
        db = sqlite3.connect(path, timeout=WRITER_TIMEOUT, factory=WriterConnection)
        mode = db.execute('pragma journal_mode=DELETE').fetchone()[0]
        db.execute('pragma synchronous=EXTRA')
        if mode.lower() != 'delete' or db.execute('pragma synchronous').fetchone()[0] != 3:
            db.close()
            raise RuntimeError('durable DELETE/EXTRA configuration unavailable')
    db.row_factory = sqlite3.Row
    return db


def page(db, sql, params=()):
    """All rows of one query in a short read transaction of their own (no read lock is kept between pages)."""
    db.execute('BEGIN')
    try:
        return db.execute(sql, params).fetchall()
    finally:
        db.rollback()


def data_version(db):
    """Changes whenever another connection commits; compared across a paged read to detect a live writer."""
    return db.execute('pragma data_version').fetchone()[0]


def changed_since(db, version):
    """Another connection committed since ``version`` was taken (a fresh read makes SQLite notice it)."""
    page(db, 'select count(*) from sqlite_master')
    return data_version(db) != version


def event(db, kind, detail=''):
    db.execute('insert into events(time,kind,detail) values(?,?,?)', (now(), kind, detail))


def setmeta(db, key, value):
    db.execute('insert or replace into meta values(?,?)', (key, canonical(value)))


def getmeta(db, key):
    row = db.execute('select value from meta where key=?', (key,)).fetchone()
    if row is None:
        raise RuntimeError(f'missing state field {key}')
    return json.loads(row[0])


def plausible_time(value, lo=MIN_EPOCH, hi=None):
    hi = now() + CLOCK_SLACK if hi is None else hi
    # The bounds also reject non-finite floats and impractically large JSON integers.
    return type(value) in (int, float) and lo <= value <= hi


def manifest_created(manifest):
    created = manifest.get('created')
    if not plausible_time(created):
        raise RuntimeError('invalid manifest creation time')
    return created


def timestamp(db, key, lo, nullable=False):
    value = getmeta(db, key)
    if value is None and nullable:
        return None
    if not plausible_time(value, lo):
        raise RuntimeError(f'invalid {key} timestamp')
    return value


def controlled(func):
    """Report malformed on-disk state as RuntimeError instead of a raw sqlite/type/index error."""
    @functools.wraps(func)
    def wrapper(*args, **kwargs):
        try:
            return func(*args, **kwargs)
        except MALFORMED_STATE_ERRORS as exc:
            label = func.__name__.removesuffix('_v1').removesuffix('_v2')
            raise RuntimeError(f'{label} found malformed state: {type(exc).__name__}: {exc}') from exc
    return wrapper


def read_regular(path, limit=None, follow=True):
    """Bytes of a regular file.  O_NONBLOCK and an fstat check mean a FIFO or device in a run directory is
    refused instead of blocking the reader forever."""
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC | (0 if follow else os.O_NOFOLLOW))
    with os.fdopen(fd, 'rb') as f:
        if not stat.S_ISREG(os.fstat(f.fileno()).st_mode):
            raise OSError(errno.EINVAL, 'not a regular file', str(path))
        return f.read() if limit is None else f.read(limit)


def read_artifact(path):
    try:
        return read_regular(path, follow=False)
    except OSError as exc:
        raise RuntimeError('missing or corrupt committed artifact') from exc


def runpath(root, run_id):
    if not run_id or any(c not in 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_' for c in run_id):
        raise ValueError('run ID must contain only letters, digits, hyphens and underscores')
    return Path(root).resolve() / run_id


def lock(path):
    # UnixFileLock explicitly selects native flock instead of a soft fallback.
    if sys.platform != 'linux':
        raise RuntimeError('only Linux native locking is supported')
    return UnixFileLock(str(path / 'owner.lock'), timeout=0)


def create(root, run_id, count, delay=0.0, unknown=False):
    if (type(count) is not int or not 0 <= count <= 2**63 - 1
            or type(delay) not in (int, float) or not 0 <= delay <= 1e12
            or type(unknown) is not bool):
        raise ValueError('invalid synthetic count or delay')
    env = environment()
    source = sources()
    path = runpath(root, run_id)
    path.parent.mkdir(parents=True, exist_ok=True)
    sync_directory(path.parent.parent)
    path.mkdir()  # never replace a run, including a partially created one
    sync_directory(path.parent)
    (path / 'artifacts').mkdir()
    sync_directory(path)
    config = {'count': count, 'delay': delay, 'unknown_total': unknown, 'seed': 0}
    manifest = {'schema': SCHEMA, 'adapter': 'synthetic-v1', 'run_id': run_id, 'task_id': 'R',
                'created': now(), 'config': config, 'config_sha256': digest(canonical(config).encode()),
                'sources': source, 'git': git_provenance(), 'environment': env, 'cwd': os.getcwd(), 'command': sys.argv,
                'input_hashes': {}, 'work_plan': 'synthetic integer indices 0..count-1',
                'journal': 'DELETE', 'synchronous': 'EXTRA'}
    raw = (canonical(manifest) + '\n').encode()
    atomic(path / 'manifest.json', raw)
    with connection(path / 'state.sqlite') as db:
        db.executescript('''CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT NOT NULL);
        CREATE TABLE units(id TEXT PRIMARY KEY, idx INTEGER UNIQUE NOT NULL, state TEXT NOT NULL,
            attempts INTEGER NOT NULL DEFAULT 0, artifact TEXT, checksum TEXT, result TEXT);
        CREATE TABLE events(seq INTEGER PRIMARY KEY AUTOINCREMENT, time REAL NOT NULL, kind TEXT NOT NULL, detail TEXT NOT NULL);''')
        for k, v in {'schema': SCHEMA, 'manifest_hash': digest(raw), 'state': 'created', 'owner': None,
                     'heartbeat': None, 'checkpoint': now(), 'source_exhausted': False, 'current': None}.items():
            setmeta(db, k, v)
        for i in range(count):
            key = digest(canonical({'adapter': 'synthetic-v1', 'index': i, 'seed': 0}).encode())
            db.execute('insert into units(id,idx,state) values(?,?,?)', (key, i, 'pending'))
        event(db, 'created')
    publish_progress(path)
    return path


def read_manifest(path, compatible=True):
    raw = read_regular(path / 'manifest.json')
    manifest = json.loads(raw)
    if not isinstance(manifest, dict):
        raise RuntimeError('invalid manifest')
    if (type(manifest['schema']) is not int or manifest['schema'] != SCHEMA
            or manifest['adapter'] != 'synthetic-v1' or manifest['run_id'] != path.name):
        raise RuntimeError('unsupported manifest or run identity')
    config = manifest['config']
    if (not isinstance(config, dict) or set(config) != {'count', 'delay', 'unknown_total', 'seed'}
            or type(config['count']) is not int or not 0 <= config['count'] <= 2**63 - 1
            or type(config['delay']) not in (int, float) or not 0 <= config['delay'] <= 1e12
            or type(config['unknown_total']) is not bool or type(config['seed']) is not int or config['seed'] != 0):
        raise RuntimeError('invalid synthetic config')
    if digest(canonical(manifest['config']).encode()) != manifest['config_sha256']:
        raise RuntimeError('config hash mismatch')
    if compatible and (manifest['sources'] != sources() or manifest['environment'] != environment()):
        raise RuntimeError('source or environment mismatch; resume refused')
    return raw, manifest


@controlled
def inspect_v1(path, compatible=True):
    path = Path(path).resolve()
    raw, manifest = read_manifest(path, compatible)
    created_at = manifest_created(manifest)
    with closing(connection(path / 'state.sqlite', True)) as db:
        db.execute('BEGIN')
        schema = getmeta(db, 'schema')
        if type(schema) is not int or schema != SCHEMA or getmeta(db, 'manifest_hash') != digest(raw):
            raise RuntimeError('checkpoint schema or manifest mismatch')
        if db.execute('pragma integrity_check').fetchone()[0] != 'ok':
            raise RuntimeError('SQLite integrity failure')
        rows = db.execute('select id,idx,state,attempts,artifact,checksum,result from units order by idx').fetchall()
        if len(rows) != manifest['config']['count'] or [r['idx'] for r in rows] != list(range(len(rows))):
            raise RuntimeError('work plan coverage mismatch')
        for row in rows:
            expected = digest(canonical({'adapter': 'synthetic-v1', 'index': row['idx'], 'seed': 0}).encode())
            if type(row['idx']) is not int or row['id'] != expected or row['state'] not in UNIT_STATES:
                raise RuntimeError('invalid work unit')
            if (type(row['attempts']) is not int or not 0 <= row['attempts'] < 2**63 - 1
                    or (row['state'] != 'pending' and row['attempts'] < 1)):
                raise RuntimeError('invalid unit attempts')
            if row['state'] != 'done' and any(row[k] is not None for k in ('artifact', 'checksum', 'result')):
                raise RuntimeError('uncommitted unit has result fields')
            if row['state'] == 'done':
                expected_result = canonical({'index': row['idx'], 'value': row['idx'] ** 2})
                expected_path = f"artifacts/{row['id']}.json"
                if row['artifact'] != expected_path or row['result'] != expected_result:
                    raise RuntimeError('committed result mismatch')
                artifact = path / expected_path
                if artifact.is_symlink() or artifact.resolve() != path / expected_path:
                    raise RuntimeError('committed artifact is a symlink or escapes the run directory')
                data = read_artifact(artifact)
                if digest(data) != row['checksum'] or data != expected_result.encode():
                    raise RuntimeError('missing or corrupt committed artifact')
        state = getmeta(db, 'state')
        checkpoint = timestamp(db, 'checkpoint', created_at)
        timestamp(db, 'heartbeat', created_at, nullable=state == 'created')
        owner, current, exhausted = (getmeta(db, k) for k in ('owner', 'current', 'source_exhausted'))
        running = [row for row in rows if row['state'] == 'running']
        if state not in LIFECYCLE_STATES or type(exhausted) is not bool:
            raise RuntimeError('invalid lifecycle metadata')
        if exhausted != (state == 'finished-unvalidated'):
            raise RuntimeError('source exhaustion inconsistent with lifecycle')
        if state == 'running':
            if not valid_owner(owner):
                raise RuntimeError('running state lacks valid owner')
            if len(running) > 1 or (running[0]['id'] if running else None) != current:
                raise RuntimeError('running unit/current mismatch')
        elif owner is not None or current is not None or running:
            raise RuntimeError('non-running state has owner or running unit')
        if state == 'created' and any(row['state'] != 'pending' or row['attempts'] != 0 for row in rows):
            raise RuntimeError('created state has attempted work')
        if state == 'finished-unvalidated' and any(row['state'] != 'done' for row in rows):
            raise RuntimeError('finished state has unfinished units')
        events = db.execute('select seq,time,kind,detail from events order by seq').fetchall()
        if not events or events[0]['kind'] != 'created':
            raise RuntimeError('missing initial created event')
        unit_rows = {row['id']: row for row in rows}
        order = [row['id'] for row in rows]
        starts, dones = Counter(), Counter()
        last_start, done_seq = {}, {}
        created = 0
        # Coordinator grammar: created, then sessions of resume, alternating unit-start X/unit-done X
        # (lowest unfinished index first), optionally ending in paused or finished-unvalidated. A crash
        # leaves a session open, which only a later resume can follow.
        session_open, open_unit, finished, next_idx, previous_time = False, None, False, 0, created_at
        for item in events:
            if (type(item['seq']) is not int or item['seq'] <= 0
                    or not plausible_time(item['time'], created_at) or not isinstance(item['detail'], str)):
                raise RuntimeError('invalid event fields')
            if item['time'] < previous_time:
                raise RuntimeError('event times are not monotonic with sequence')
            previous_time = item['time']
            kind, detail = item['kind'], item['detail']
            if finished:
                raise RuntimeError('event history continues after finish')
            if kind == 'created':
                created += 1
                if item is not events[0]:
                    raise RuntimeError('invalid created event count')
            elif kind == 'resume':
                session_open, open_unit = True, None
            elif kind in ('unit-start', 'unit-done'):
                if detail not in unit_rows:
                    raise RuntimeError('event references unknown unit')
                if not session_open:
                    raise RuntimeError('event history has unit work outside a resumed session')
                if kind == 'unit-start':
                    while next_idx < len(order) and dones[order[next_idx]]:
                        next_idx += 1
                    if open_unit is not None or next_idx >= len(order) or detail != order[next_idx]:
                        raise RuntimeError('event history has unit-start out of order')
                    open_unit = detail
                    starts[detail] += 1
                    last_start[detail] = item['seq']
                else:
                    if open_unit != detail:
                        raise RuntimeError('event history has unit-done without its start')
                    open_unit = None
                    dones[detail] += 1
                    done_seq[detail] = item['seq']
            elif kind in ('paused', 'finished-unvalidated'):
                if not session_open or (kind == 'finished-unvalidated' and open_unit is not None):
                    raise RuntimeError('event history ends a session that is not in progress')
                session_open, open_unit, finished = False, None, kind == 'finished-unvalidated'
            else:
                raise RuntimeError('invalid event kind')
        if created != 1:
            raise RuntimeError('invalid created event count')
        if checkpoint > events[-1]['time']:
            raise RuntimeError('checkpoint is later than the last event')
        if session_open != (state == 'running') or any(row['id'] != open_unit for row in running):
            raise RuntimeError('event history inconsistent with lifecycle state or running unit')
        if (sum(item['kind'] == 'finished-unvalidated' for item in events) != (state == 'finished-unvalidated')
                or (state in ('created', 'paused', 'finished-unvalidated') and events[-1]['kind'] != state)):
            raise RuntimeError('lifecycle event history mismatch')
        for unit_id, row in unit_rows.items():
            if (starts[unit_id] != row['attempts'] or dones[unit_id] != (row['state'] == 'done')
                    or (dones[unit_id] and last_start[unit_id] >= done_seq[unit_id])):
                raise RuntimeError('unit event history mismatch')
        return manifest


@controlled
def status_v1(path):
    path = Path(path).resolve()
    _, manifest = read_manifest(path, compatible=False)
    created_at = manifest_created(manifest)
    with closing(connection(path / 'state.sqlite', True)) as db:
        db.execute('BEGIN')
        schema = getmeta(db, 'schema')
        if type(schema) is not int or schema != SCHEMA:
            raise RuntimeError('unsupported checkpoint schema')
        counts = dict(db.execute('select state,count(*) from units group by state').fetchall())
        if any(type(key) is not str or key not in UNIT_STATES for key in counts):
            raise RuntimeError('invalid work unit state')
        state = getmeta(db, 'state')
        if state not in LIFECYCLE_STATES:
            raise RuntimeError('invalid lifecycle metadata')
        heartbeat = timestamp(db, 'heartbeat', created_at, nullable=state == 'created')
        checkpoint = timestamp(db, 'checkpoint', created_at)
        current = getmeta(db, 'current')
        if current is not None and not isinstance(current, str):
            raise RuntimeError('invalid current unit')
        owner = getmeta(db, 'owner')
        if state == 'running':
            if not valid_owner(owner):
                raise RuntimeError('running state lacks valid owner')
            try:
                check_previous_owner(owner)
                state = 'stale/unknown'
            except RuntimeError:
                if not owner or owner['host'] != socket.gethostname() or owner['boot'] != identity()['boot']:
                    state = 'stale/unknown'
        elif owner is not None:
            raise RuntimeError('non-running state has owner')
        exhausted = getmeta(db, 'source_exhausted')
        if type(exhausted) is not bool or exhausted != (state == 'finished-unvalidated'):
            raise RuntimeError('source exhaustion inconsistent with lifecycle')
        return {'run_id': manifest['run_id'], 'state': state, 'counts': counts,
                'total': None if manifest['config']['unknown_total'] and not exhausted else manifest['config']['count'],
                'source_exhausted': exhausted, 'current': current, 'owner': owner,
                'heartbeat': heartbeat, 'heartbeat_age': now() - heartbeat if heartbeat is not None else None,
                'checkpoint': checkpoint, 'checkpoint_age': now() - checkpoint,
                'last_event': db.execute('select max(seq) from events').fetchone()[0]}


EVENTS_FILE = 'events.jsonl'
DERIVED_ERRORS = (OSError, RuntimeError, ValueError, KeyError, TypeError, sqlite3.Error)


def publish_progress(path, final=False, holder=True):
    """Best-effort derived snapshot and event export; the database remains authoritative on any failure.

    ``holder`` says the caller is the coordinator (or another writer that holds the run lock); a monitor
    passes False and then never writes ``events.jsonl`` while an owner is live."""
    try:
        snapshot = status(path)
        snapshot['snapshot_time'] = now()
        atomic(Path(path) / 'progress.json', (canonical(snapshot) + '\n').encode())
    except DERIVED_ERRORS:
        pass
    if schema_of(path) == SCHEMA2:
        try:
            export_events(path, sync=final, holder=holder)
        except DERIVED_ERRORS:
            pass


def event_line(row):
    return (canonical({'seq': row['seq'], 'time': row['time'], 'kind': row['kind'], 'detail': row['detail']})
            + '\n').encode()


def write_all(fd, data):
    view = memoryview(data)
    while view:
        view = view[os.write(fd, view):]


def _valid_prefix(fd, target, db, full):
    """(bytes to keep, last matching event seq) of an events.jsonl against the SQLite events table."""
    size = os.fstat(fd).st_size
    if size == 0:
        return 0, 0
    if not full:  # cheap check: the file ends in a complete line that equals its database event
        window = min(size, 1 << 16)
        tail = os.pread(fd, window, size - window)
        if tail.endswith(b'\n') and (b'\n' in tail[:-1] or window == size):
            line = tail[tail[:-1].rfind(b'\n') + 1:]
            try:
                seq = json.loads(line)['seq']
                row = db.execute('select seq,time,kind,detail from events where seq=?', (seq,)).fetchone()
            except (ValueError, KeyError, TypeError, sqlite3.Error):
                row = None
            if row is not None and event_line(row) == line:
                return size, seq
    keep, last = 0, 0
    rows = db.execute('select seq,time,kind,detail from events order by seq')
    with open(target, 'rb') as f:
        for line in f:
            row = rows.fetchone()
            if row is None or not line.endswith(b'\n') or event_line(row) != line:
                break
            keep, last = keep + len(line), row['seq']
    return keep, last


def _export_events(path, full, sync):
    """(events appended, repaired) after bringing ``events.jsonl`` in line with SQLite.  The caller holds the
    run lock (or is a single writer by construction)."""
    target = path / EVENTS_FILE
    with closing(connection(path / 'state.sqlite', True)) as db:
        db.execute('BEGIN')
        existed = os.path.lexists(target)
        fd = os.open(target, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644)
        try:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                raise RuntimeError('events.jsonl is not a regular file')
            keep, last = _valid_prefix(fd, target, db, full)
            repaired = os.fstat(fd).st_size != keep
            if repaired:
                os.ftruncate(fd, keep)
            os.lseek(fd, keep, os.SEEK_SET)
            written = 0
            while True:
                rows = db.execute('select seq,time,kind,detail from events where seq>? order by seq limit 2000',
                                  (last,)).fetchall()
                if not rows:
                    break
                write_all(fd, b''.join(event_line(r) for r in rows))
                last, written = rows[-1]['seq'], written + len(rows)
            if sync or repaired or full:
                os.fsync(fd)
        finally:
            os.close(fd)
        if not existed and sync:
            sync_directory(path)
    return written, repaired


def _events_in_sync(path):
    """Cheap read-only check that ``events.jsonl`` ends exactly at the last database event."""
    target = path / EVENTS_FILE
    with closing(connection(path / 'state.sqlite', True)) as db:
        db.execute('BEGIN')
        try:
            fd = os.open(target, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
        except FileNotFoundError:
            return False
        try:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                return False
            keep, last = _valid_prefix(fd, target, db, False)
            return os.fstat(fd).st_size == keep and last == db.execute('select max(seq) from events').fetchone()[0]
        finally:
            os.close(fd)


def export_events(path, full=False, sync=True, holder=True):
    """Derived ``events.jsonl``: append database events not yet exported and repair a damaged tail.

    The SQLite events table is authoritative.  A partial last line, garbage, lines that disagree with
    the database or lines beyond it are cut off and rewritten from SQLite.  ``full`` verifies the whole
    file instead of only its last line.  Returns the number of exported events.

    Only the run-lock holder writes the file.  A caller that is not the holder (``holder=False``, the
    monitors) leaves an in-sync file alone and otherwise repairs it only if it can take the lock without
    waiting; while an owner is live it does nothing.
    """
    path = Path(path)
    if holder:
        return _export_events(path, full, sync)[0]
    if not full and _events_in_sync(path):
        return 0
    try:
        with lock(path):
            return _export_events(path, full, sync)[0]
    except Timeout:
        return 0


def refresh_derived(path):
    """Status/monitor repair: return the database status and rebuild a missing, unreadable or stale
    ``progress.json`` and a damaged ``events.jsonl`` tail from SQLite.  Best effort and derived only."""
    path = Path(path)
    snapshot = status(path)
    try:
        current = json.loads(read_regular(path / 'progress.json'))
        keys = ('state', 'last_event', 'counts', 'produced', 'outcomes', 'source_exhausted')
        stale = not isinstance(current, dict) or any(current.get(k) != snapshot.get(k) for k in keys)
    except (OSError, ValueError, RecursionError):
        stale = True
    try:
        if stale:
            publish_progress(path, holder=False)
        elif schema_of(path) == SCHEMA2:
            export_events(path, sync=False, holder=False)
    except DERIVED_ERRORS:
        pass
    return snapshot


def execute_v1(path):
    if threading.current_thread() is not threading.main_thread():
        raise RuntimeError('coordinator must run in the main thread')
    path = Path(path).resolve()
    # Taking the lock would create a missing run directory and owner.lock, poisoning the run ID.
    if not path.is_dir() or not (path / 'manifest.json').is_file():
        raise FileNotFoundError(errno.ENOENT, 'run does not exist or has no manifest', str(path))
    try:
        with lock(path):
            # A hot DELETE journal must be rolled back by SQLite before any
            # read-only connection can inspect the checkpoint. Do not create a
            # missing database or schedule work until full validation succeeds.
            _, initial_manifest = read_manifest(path)
            if initial_manifest.get('journal') != 'DELETE' or initial_manifest.get('synchronous') != 'EXTRA':
                raise RuntimeError('unsupported recovery journal configuration')
            db_path = path / 'state.sqlite'
            header = read_regular(db_path, 20)
            if not header.startswith(b'SQLite format 3\x00') or header[18:20] != b'\x01\x01':
                raise RuntimeError('unsupported or invalid SQLite database header')
            with closing(sqlite3.connect(db_path.as_uri() + '?mode=rw', uri=True, timeout=5)) as recovery:
                recovery.execute('SELECT count(*) FROM sqlite_master').fetchone()
            manifest = inspect_v1(path)
            with connection(path / 'state.sqlite') as db:
                check_previous_owner(getmeta(db, 'owner'))
                if getmeta(db, 'state') == 'finished-unvalidated':
                    raise RuntimeError('all synthetic work already finished; validation does not mark complete')
                stop = [False]
                def request_stop(signum, frame):
                    stop[0] = True
                old = {}
                try:
                    for s in (signal.SIGINT, signal.SIGTERM):
                        old[s] = signal.signal(s, request_stop)
                    with db:
                        db.execute("update units set state='pending' where state='running'")
                        setmeta(db, 'current', None)
                        setmeta(db, 'owner', identity())
                        setmeta(db, 'state', 'running')
                        setmeta(db, 'heartbeat', now())
                        event(db, 'resume')
                    publish_progress(path)
                    while True:
                        if stop[0] or (path / 'pause.request').exists():
                            with db:
                                setmeta(db, 'state', 'paused')
                                setmeta(db, 'current', None)
                                setmeta(db, 'owner', None)
                                event(db, 'paused')
                            publish_progress(path)
                            (path / 'pause.request').unlink(missing_ok=True)
                            return
                        row = db.execute("select * from units where state='pending' order by idx limit 1").fetchone()
                        if row is None:
                            with db:
                                setmeta(db, 'source_exhausted', True)
                                setmeta(db, 'state', 'finished-unvalidated')
                                setmeta(db, 'current', None)
                                setmeta(db, 'owner', None)
                                event(db, 'finished-unvalidated')
                            publish_progress(path)
                            return
                        with db:
                            db.execute("update units set state='running',attempts=attempts+1 where id=?", (row['id'],))
                            setmeta(db, 'current', row['id'])
                            setmeta(db, 'heartbeat', now())
                            event(db, 'unit-start', row['id'])
                        publish_progress(path)
                        deadline = time.monotonic() + manifest['config']['delay']
                        while time.monotonic() < deadline and not stop[0] and not (path / 'pause.request').exists():
                            time.sleep(min(0.2, max(0, deadline - time.monotonic())))
                            with db:
                                setmeta(db, 'heartbeat', now())
                            publish_progress(path)
                        if stop[0] or (path / 'pause.request').exists():
                            with db:
                                db.execute("update units set state='pending' where id=?", (row['id'],))
                                setmeta(db, 'current', None)
                            continue
                        result = canonical({'index': row['idx'], 'value': row['idx'] ** 2})
                        rel = f"artifacts/{row['id']}.json"
                        artifact = path / rel
                        if artifact.exists():
                            # An earlier rename may have failed its directory fsync.
                            # Re-establish both data and entry durability before reuse.
                            fd = os.open(artifact, os.O_RDONLY | os.O_NOFOLLOW)
                            with os.fdopen(fd, 'rb') as f:
                                if f.read() != result.encode():
                                    raise RuntimeError('conflicting orphan artifact')
                                os.fsync(f.fileno())
                            sync_directory(artifact.parent)
                        else:
                            atomic(artifact, result.encode())
                        with db:
                            db.execute("update units set state='done',artifact=?,checksum=?,result=? where id=? and state='running'",
                                       (rel, digest(result.encode()), result, row['id']))
                            setmeta(db, 'checkpoint', now())
                            setmeta(db, 'heartbeat', now())
                            setmeta(db, 'current', None)
                            event(db, 'unit-done', row['id'])
                        publish_progress(path)
                finally:
                    for s, handler in old.items():
                        signal.signal(s, handler)
    except Timeout as exc:
        raise RuntimeError('another coordinator holds the run lock') from exc


def pause(path, timeout=30):
    path = Path(path).resolve()
    snapshot = status(path)
    if snapshot['state'] != 'running':
        raise RuntimeError('run is not confirmed running')
    request_pause(path, snapshot)
    until = time.monotonic() + timeout
    while time.monotonic() < until:
        if status(path)['state'] == 'paused':
            # Wait for lock release: no coordinator can commit after acknowledgment.
            try:
                with lock(path):
                    if status(path)['state'] == 'paused':
                        return
            except Timeout:
                pass
        time.sleep(0.05)
    raise RuntimeError('pause not acknowledged; request remains pending')


def request_pause(path, snapshot=None):
    """Write a pause request.  Schema 2 binds it to the running session (owner identity and event
    sequence), so a stale request left by an earlier session never pauses a fresh resume."""
    path = Path(path).resolve()
    if schema_of(path) != SCHEMA2:
        atomic(path / 'pause.request', b'pause\n')
        return
    snapshot = snapshot if snapshot is not None else status(path)
    body = {'run_id': path.name, 'owner': snapshot['owner'], 'sequence': snapshot['last_event']}
    atomic(path / 'pause.request', (canonical(body) + '\n').encode())


def publish_dir_noreplace(source, destination):
    """Atomically publish a directory under a new name; never replaces an existing entry."""
    libc = ctypes.CDLL(None, use_errno=True)
    rename = getattr(libc, 'renameat2', None)
    if rename is None:
        raise RuntimeError('atomic no-replace directory publication unavailable')
    rename.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
    rename.restype = ctypes.c_int
    if rename(-100, os.fsencode(source), -100, os.fsencode(destination), 1) != 0:
        error = ctypes.get_errno()
        if error in (errno.ENOSYS, errno.EINVAL, errno.EOPNOTSUPP):
            raise RuntimeError('atomic no-replace directory publication unavailable')
        raise OSError(error, os.strerror(error), str(destination))


# ---------------------------------------------------------------------------
# Schema 2: adapter-based runs.  The coordinator owns every durable write; an
# adapter only describes, produces units, runs one unit and validates records.
# ---------------------------------------------------------------------------

SCHEMA2 = 2
LIFECYCLE2 = ('created', 'running', 'paused', 'failed', 'finished-unvalidated', 'complete')
UNIT_STATES2 = ('pending', 'running', 'done', 'unresolved', 'failed')
TERMINAL2 = ('done', 'unresolved', 'failed')
META2 = frozenset({'schema', 'manifest_hash', 'state', 'owner', 'heartbeat', 'checkpoint', 'source_exhausted',
                   'current', 'cursor', 'rng', 'counters', 'plan_total', 'failure'})
UNIT_COLUMNS = ('seq,id,payload,payload_sha256,inputs,state,attempts,retries,outcome,reason,result,result_sha256,'
                'artifacts')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')
MAX_BATCH_UNITS = 10000
MAX_EMPTY_BATCHES = 1000
MAX_ARTIFACT_BYTES = 1 << 30
MAX_UNIT_DELAY = 3600
MAX_UNIT_RETRIES = 3
PAGE = 1000
STAGE_PREFIX = '.stage-'
MAX_CONSECUTIVE_ABANDONS = 5
ADOPTION_REASONS = ('foreign boot', 'dead owner')


class AdmissionRefused(RuntimeError):
    """An adapter admission check refused to start or resume a run."""


class ProducerError(RuntimeError):
    """The producer returned an invalid batch or failed; its cursor did not advance."""


def schema_of(path):
    try:
        manifest = json.loads(read_regular(Path(path) / 'manifest.json'))
        value = manifest.get('schema') if isinstance(manifest, dict) else None
    except (OSError, ValueError, RecursionError):
        return SCHEMA
    return SCHEMA2 if type(value) is int and value == SCHEMA2 else SCHEMA


def publish(path, data, limit=None):
    """Publish immutable bytes: temp file, fsync, no-replace hard link, directory fsync.

    Existing identical content (a verified orphan or shared content-addressed input) is
    re-fsynced and reused; different content is an error and is never overwritten.
    """
    path = Path(path)
    if limit is not None and len(data) > limit:
        raise RuntimeError('artifact exceeds the size cap')
    if path.is_symlink():
        raise RuntimeError('refusing to publish through a symlink')
    if not path.exists():
        tmp = path.with_name('.' + path.name + '.' + uuid.uuid4().hex + '.tmp')
        try:
            with tmp.open('xb') as f:
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            try:
                os.link(tmp, path)
            except FileExistsError:
                pass
            else:
                tmp.unlink()
                sync_directory(path.parent)
                return
        finally:
            tmp.unlink(missing_ok=True)
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    except OSError as exc:
        raise RuntimeError('conflicting or unreadable existing artifact') from exc
    with os.fdopen(fd, 'rb') as f:
        if not stat.S_ISREG(os.fstat(f.fileno()).st_mode) or f.read() != data:
            raise RuntimeError('conflicting existing artifact')
        os.fsync(f.fileno())
    sync_directory(path.parent)


def verified_bytes(root, ref, label):
    """Committed bytes at ``root/ref['path']``, checked for containment, symlinks, size and checksum."""
    target = root / ref['path']
    if target.is_symlink() or target.resolve() != target:
        raise RuntimeError(f'committed {label} is a symlink or escapes the run directory')
    try:
        data = read_artifact(target)
    except RuntimeError:
        raise RuntimeError(f'missing or corrupt committed {label}') from None
    if len(data) != ref['size'] or digest(data) != ref['sha256']:
        raise RuntimeError(f'missing or corrupt committed {label}')
    return data


TEMP_NAME = re.compile(r'\.[A-Za-z0-9_.-]+\.[0-9a-f]{32}\.tmp\Z')


def sweep_temp(path):
    """Remove partial temp files left by a killed publication; they are never referenced results."""
    for sub in ('artifacts', 'inputs'):
        for entry in (path / sub).iterdir():
            if TEMP_NAME.fullmatch(entry.name) and entry.is_file() and not entry.is_symlink():
                entry.unlink()


def check_operational(workers, unit_delay, registration):
    if type(workers) is not int or workers < 1:
        raise ValueError('workers must be a positive integer')
    if workers != 1:
        raise RuntimeError('worker count > 1 is not supported: the coordinator is serial and no '
                           'worker-independence test exists yet')
    if type(unit_delay) not in (int, float) or not 0 <= unit_delay <= MAX_UNIT_DELAY:
        raise ValueError('invalid unit delay')
    if unit_delay and registration.admission != 'fixture':
        raise RuntimeError('unit delay is a fixture-only harness option')
    return {'workers': workers, 'unit_delay': float(unit_delay)}


def sources2(registration):
    adapters.check_loaded_sources()
    result = dict(sources())
    result.update(adapters.source_hashes(registration))
    return result


def admission_for(registration):
    admission = adapters.admit(registration, environment())
    if not admission.admitted:
        raise AdmissionRefused('adapter admission refused: ' + '; '.join(admission.errors))
    return admission


def guard_for(registration, record):
    """A cheap callable that raises AdmissionRefused as soon as the session's admission no longer stands."""
    def guard():
        errors = adapters.recheck_admission(registration, record)
        if errors:
            raise AdmissionRefused('admission no longer holds during the session: ' + '; '.join(errors))
    return guard


def parent_link(root, parent, registration):
    """Lineage record for a new run that continues an earlier run under a (possibly different) decision."""
    path = runpath(root, parent)
    raw, manifest = read_manifest2(path, compatible=False, deep=False)
    if manifest['adapter']['id'] != registration.adapter_id:
        raise ValueError('parent run uses a different adapter')
    return {'run_id': parent, 'manifest_sha256': digest(raw), 'admission': manifest['admission']}


def create_run(root, run_id, adapter_id, config, *, workers=1, unit_delay=0.0, version=None, parent=None):
    """Create a schema-2 run for a registered adapter.  Admission precedes any filesystem change.

    The run is assembled in a hidden staging directory and published under its run ID by one atomic
    no-replace rename, so a kill during creation never leaves an unusable run ID: the ID is either
    absent (a ``.stage-*`` leftover stays in the root, harmless and listed by ``list``) or complete.
    """
    registration = adapters.resolve(adapter_id, version)
    operational = check_operational(workers, unit_delay, registration)
    admission = admission_for(registration)
    adapter = registration.factory()
    plan = adapter.describe(config)
    if not isinstance(plan, adapters.Plan):
        raise RuntimeError('adapter did not return a plan')
    plan_dict = plan.as_dict()
    json.loads(canonical(plan_dict))
    if plan.total is not None and (type(plan.total) is not int or plan.total < 0):
        raise ValueError('invalid plan total')
    if registration.admission == 'fixture' and (
            plan.total is not None and plan.total > registration.caps['max_units']):
        raise ValueError('fixture size cap exceeded by the plan')
    env, source = environment(), sources2(registration)
    input_hashes = adapter.input_hashes()
    path = runpath(root, run_id)
    if os.path.lexists(path):
        raise FileExistsError(errno.EEXIST, 'run directory already exists', str(path))
    link = parent_link(root, parent, registration) if parent is not None else None
    path.parent.mkdir(parents=True, exist_ok=True)
    sync_directory(path.parent.parent)
    stage = path.parent / f'{STAGE_PREFIX}{run_id}-{uuid.uuid4().hex}'
    stage.mkdir()
    try:
        sync_directory(path.parent)
        for sub in ('artifacts', 'inputs'):
            (stage / sub).mkdir()
        sync_directory(stage)
        manifest = {'schema': SCHEMA2, 'run_id': run_id, 'task_id': 'R', 'created': now(),
                    'adapter': {'id': registration.adapter_id, 'version': registration.adapter_version,
                                'contract': registration.contract_version, 'kind': registration.admission,
                                'checkpoint_schema': registration.checkpoint_schema, 'caps': registration.caps},
                    'config': plan.config, 'config_sha256': digest(canonical(plan.config).encode()),
                    'plan': plan_dict, 'plan_sha256': digest(canonical(plan_dict).encode()), 'parent': link,
                    'admission': admission.record, 'operational': operational, 'sources': source,
                    'git': git_provenance(), 'environment': env, 'cwd': os.getcwd(), 'command': sys.argv,
                    'input_hashes': input_hashes, 'journal': 'DELETE', 'synchronous': 'EXTRA'}
        raw = (canonical(manifest) + '\n').encode()
        atomic(stage / 'manifest.json', raw)
        with closing(connection(stage / 'state.sqlite')) as db:
            with db:
                db.executescript('''CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE units(seq INTEGER PRIMARY KEY AUTOINCREMENT, id TEXT UNIQUE NOT NULL,
                    payload TEXT NOT NULL, payload_sha256 TEXT NOT NULL, inputs TEXT NOT NULL,
                    state TEXT NOT NULL, attempts INTEGER NOT NULL DEFAULT 0, retries INTEGER NOT NULL DEFAULT 0,
                    outcome TEXT, reason TEXT, result TEXT, result_sha256 TEXT, artifacts TEXT);
                CREATE INDEX units_state ON units(state, seq);
                CREATE TABLE events(seq INTEGER PRIMARY KEY AUTOINCREMENT, time REAL NOT NULL, kind TEXT NOT NULL,
                    detail TEXT NOT NULL);''')
                for k, v in {'schema': SCHEMA2, 'manifest_hash': digest(raw), 'state': 'created', 'owner': None,
                             'heartbeat': None, 'checkpoint': now(), 'source_exhausted': False, 'current': None,
                             'cursor': plan.initial_cursor, 'rng': plan.initial_rng,
                             'counters': {'produced': 0, 'done': 0, 'unresolved': 0, 'failed': 0},
                             'plan_total': plan.total, 'failure': None}.items():
                    setmeta(db, k, v)
                event(db, 'created')
        sync_directory(stage)
        publish_dir_noreplace(stage, path)
    except BaseException:
        if os.path.lexists(stage):  # never published: it holds no committed result
            shutil.rmtree(stage, ignore_errors=True)
        raise
    sync_directory(path.parent)
    publish_progress(path, final=True)
    return path


def check_admission_record(record, kind):
    if not isinstance(record, dict) or set(record) != set(adapters.ADMISSION_KEYS):
        raise RuntimeError('invalid admission record')
    if kind == 'fixture':
        if any(v is not None for v in record.values()):
            raise RuntimeError('invalid admission record')
        return
    for key, value in record.items():
        if not isinstance(value, str) or not value or (key.endswith('_sha256') and not HEX64.fullmatch(value)):
            raise RuntimeError('invalid admission record')


def check_provenance(manifest):
    """Shape of the fields that only describe where and how the run was made."""
    git, parent = manifest['git'], manifest['parent']
    if (manifest['task_id'] != 'R' or manifest['journal'] != 'DELETE' or manifest['synchronous'] != 'EXTRA'
            or not isinstance(manifest['cwd'], str) or not isinstance(manifest['command'], list)
            or not all(isinstance(c, str) for c in manifest['command'])
            or not isinstance(manifest['input_hashes'], dict)
            or not all(isinstance(k, str) and isinstance(v, str) and HEX64.fullmatch(v)
                       for k, v in manifest['input_hashes'].items())):
        raise RuntimeError('invalid provenance fields')
    base = {'revision', 'status_porcelain_selected_paths'}
    if (not isinstance(git, dict) or set(git) not in (base, base | {'unavailable'})
            or not all(v is None or isinstance(v, str) for v in git.values())):
        raise RuntimeError('invalid git provenance')
    if parent is not None:
        if (not isinstance(parent, dict) or set(parent) != {'run_id', 'manifest_sha256', 'admission'}
                or not isinstance(parent['run_id'], str) or not parent['run_id']
                or not isinstance(parent['manifest_sha256'], str) or not HEX64.fullmatch(parent['manifest_sha256'])):
            raise RuntimeError('invalid parent link')
        record = parent['admission']
        if not isinstance(record, dict) or set(record) != set(adapters.ADMISSION_KEYS):
            raise RuntimeError('invalid parent link')


def read_manifest2(path, compatible=True, deep=True):
    """Validated manifest.  ``deep`` resolves the registry and re-describes the plan (adapter code)."""
    raw = read_regular(path / 'manifest.json')
    manifest = adapters.strict_loads(raw)
    keys = {'schema', 'run_id', 'task_id', 'created', 'adapter', 'config', 'config_sha256', 'plan', 'plan_sha256',
            'parent', 'admission', 'operational', 'sources', 'git', 'environment', 'cwd', 'command',
            'input_hashes', 'journal', 'synchronous'}
    if (not isinstance(manifest, dict) or set(manifest) != keys or type(manifest['schema']) is not int
            or manifest['schema'] != SCHEMA2 or manifest['run_id'] != path.name):
        raise RuntimeError('unsupported manifest or run identity')
    ident, op, plan = manifest['adapter'], manifest['operational'], manifest['plan']
    if (not isinstance(ident, dict) or set(ident) != {'id', 'version', 'contract', 'kind', 'checkpoint_schema', 'caps'}
            or not all(isinstance(ident[k], str) for k in ('id', 'version', 'contract', 'kind', 'checkpoint_schema'))
            or ident['kind'] not in ('fixture', 'research')):
        raise RuntimeError('invalid adapter identity')
    if (not isinstance(op, dict) or set(op) != {'workers', 'unit_delay'} or type(op['workers']) is not int
            or op['workers'] != 1 or type(op['unit_delay']) not in (int, float)
            or not 0 <= op['unit_delay'] <= MAX_UNIT_DELAY):
        raise RuntimeError('invalid operational settings')
    if not isinstance(manifest['config'], dict) or digest(canonical(manifest['config']).encode()) != manifest['config_sha256']:
        raise RuntimeError('config hash mismatch')
    if (not isinstance(plan, dict) or plan.get('config') != manifest['config']
            or digest(canonical(plan).encode()) != manifest['plan_sha256']
            or not {'initial_cursor', 'initial_rng', 'total'} <= set(plan)
            or not (plan.get('total') is None or (type(plan['total']) is int and plan['total'] >= 0))):
        raise RuntimeError('plan hash mismatch')
    check_admission_record(manifest['admission'], ident['kind'])
    check_provenance(manifest)
    if not deep:
        return raw, manifest
    registration = adapters.resolve_key(ident['id'], ident['version'], ident['contract'])
    if (ident['kind'] != registration.admission or ident['caps'] != registration.caps
            or ident['checkpoint_schema'] != registration.checkpoint_schema):
        raise RuntimeError('manifest adapter identity differs from the registered adapter')
    if op['unit_delay'] and registration.admission != 'fixture':
        raise RuntimeError('unit delay is a fixture-only harness option')
    adapter = registration.factory()
    if adapter.describe(manifest['config']).as_dict() != plan:
        raise RuntimeError('frozen plan differs from the plan the adapter now derives; resume refused')
    if compatible and (manifest['sources'] != sources2(registration) or manifest['environment'] != environment()
                       or manifest['input_hashes'] != adapter.input_hashes()):
        raise RuntimeError('source or environment mismatch (including external input hashes); resume refused')
    return raw, manifest, registration, adapter


def _ts(meta, key, lo, nullable=False):
    value = meta[key]
    if value is None and nullable:
        return None
    if not plausible_time(value, lo):
        raise RuntimeError(f'invalid {key} timestamp')
    return value


def shape_ok(value, template):
    """``value`` has the type and shape of ``template`` (the plan's initial cursor or RNG state)."""
    if template is None:
        return value is None
    if isinstance(template, dict):
        return (type(value) is dict and set(value) == set(template)
                and all(shape_ok(value[k], template[k]) for k in template))
    if isinstance(template, list):
        return type(value) is list and len(value) == len(template) and all(shape_ok(v, t) for v, t in zip(value, template))
    return type(value) is type(template)


def artifact_prefix(unit_id, retries):
    return f'artifacts/{unit_id}.' if retries == 0 else f'artifacts/{unit_id}.r{retries}.'


def _ref_list(value, kind, unit_id, retries=0):
    if not isinstance(value, list):
        raise RuntimeError(f'invalid unit {kind} references')
    for ref in value:
        if (not isinstance(ref, dict) or set(ref) != {'name', 'path', 'sha256', 'size'}
                or not isinstance(ref['name'], str) or not adapters.NAME.fullmatch(ref['name'])
                or not isinstance(ref['sha256'], str) or not HEX64.fullmatch(ref['sha256'])
                or type(ref['size']) is not int or ref['size'] < 0
                or ref['path'] != (f"inputs/{ref['sha256']}.json" if kind == 'input'
                                   else artifact_prefix(unit_id, retries) + ref['name'])):
            raise RuntimeError(f'invalid unit {kind} references')
    if len({ref['name'] for ref in value}) != len(value):
        raise RuntimeError(f'invalid unit {kind} references')
    return value


def decode_row2(row, index):
    for col in ('payload', 'payload_sha256', 'inputs', 'state'):
        if type(row[col]) is not str:
            raise RuntimeError('invalid work unit')
    unit_id = row['id']
    if (type(row['seq']) is not int or row['seq'] != index + 1 or type(unit_id) is not str
            or not HEX64.fullmatch(unit_id) or row['state'] not in UNIT_STATES2):
        raise RuntimeError('invalid work unit')
    payload = adapters.strict_loads(row['payload'])
    if (not isinstance(payload, dict) or canonical(payload) != row['payload']
            or digest(row['payload'].encode()) != row['payload_sha256']):
        raise RuntimeError('invalid work unit payload')
    attempts, retries = row['attempts'], row['retries']
    if type(attempts) is not int or not 0 <= attempts < 2**63 - 1 or (row['state'] != 'pending' and attempts < 1):
        raise RuntimeError('invalid unit attempts')
    if type(retries) is not int or not 0 <= retries <= MAX_UNIT_RETRIES or retries > attempts:
        raise RuntimeError('invalid unit retries')
    inputs = _ref_list(adapters.strict_loads(row['inputs']), 'input', unit_id)
    if canonical(inputs) != row['inputs']:
        raise RuntimeError('invalid unit input references')
    decoded = {'seq': row['seq'], 'key': unit_id, 'payload': payload, 'state': row['state'], 'attempts': attempts,
               'retries': retries, 'inputs': inputs, 'outcome': None, 'reason': None, 'result': None,
               'artifacts': []}
    tail = [row[k] for k in ('outcome', 'reason', 'result', 'result_sha256', 'artifacts')]
    if row['state'] not in TERMINAL2:
        if any(v is not None for v in tail):
            raise RuntimeError('uncommitted unit has result fields')
        return decoded
    if row['outcome'] != row['state'] or type(row['result']) is not str or type(row['result_sha256']) is not str \
            or type(row['artifacts']) is not str:
        raise RuntimeError('committed result mismatch')
    reason = row['reason']
    if reason is not None and (type(reason) is not str or len(reason) > 2000) \
            or (row['state'] == 'failed' and not reason) or (row['state'] == 'done' and reason is not None):
        raise RuntimeError('invalid unit failure reason')
    result = adapters.strict_loads(row['result'])
    if not isinstance(result, dict) or canonical(result) != row['result'] \
            or digest(row['result'].encode()) != row['result_sha256']:
        raise RuntimeError('committed result mismatch')
    artifacts = _ref_list(adapters.strict_loads(row['artifacts']), 'artifact', unit_id, retries)
    if canonical(artifacts) != row['artifacts']:
        raise RuntimeError('invalid unit artifact references')
    named = {ref['name']: ref for ref in artifacts}
    if 'result.json' not in named or named['result.json']['sha256'] != row['result_sha256']:
        raise RuntimeError('committed result mismatch')
    decoded.update(outcome=row['outcome'], reason=reason, result=result, artifacts=artifacts)
    return decoded


def retry_detail(detail, verify):
    """Validated ``unit-retry`` event detail; ``verify`` checks each preserved artifact of the earlier attempt."""
    info = adapters.strict_loads(detail)
    if (not isinstance(info, dict) or set(info) != {'key', 'retry', 'previous', 'operator_reason'}
            or not isinstance(info['key'], str) or type(info['retry']) is not int
            or not 1 <= info['retry'] <= MAX_UNIT_RETRIES or not isinstance(info['operator_reason'], str)
            or len(info['operator_reason']) > 500 or canonical(info) != detail):
        raise RuntimeError('invalid retry event')
    prev = info['previous']
    if (not isinstance(prev, dict) or set(prev) != {'attempts', 'outcome', 'reason', 'result_sha256', 'artifacts'}
            or type(prev['attempts']) is not int or prev['attempts'] < 1 or prev['outcome'] != 'failed'
            or not isinstance(prev['reason'], str) or not prev['reason']
            or not isinstance(prev['result_sha256'], str) or not HEX64.fullmatch(prev['result_sha256'])):
        raise RuntimeError('invalid retry event')
    for ref in _ref_list(prev['artifacts'], 'artifact', info['key'], info['retry'] - 1):
        verify(ref)
    return info


def check_events2(events, order, info, state, created_at, exhausted, checkpoint, admission, verify=lambda ref: None):
    """Coordinator grammar: created; sessions of resume, produce and unit-start followed by unit-done or
    unit-abandoned; closed by paused, failed or finished-unvalidated; then only validation-failed/complete.
    Between sessions ``unit-retry`` events return failed units to pending (and reopen a finished run).
    A session that took over a crashed owner starts with ``owner-adopted`` immediately followed by ``resume``.

    ``order`` lists unit keys by seq; ``info`` maps key -> [state, attempts, retries, index].  ``events`` is
    streamed, so memory is proportional to the unit count only.
    """
    starts, dones, retried = Counter(), Counter(), Counter()
    last_start, done_seq = {}, {}
    produced = created = 0
    session_open, open_unit, open_retry, finished, completed, exhausted_seen = False, None, False, False, False, False
    retry_pending, next_idx, previous, last = [], 0, created_at, None
    first, adopting = True, False

    def close_open():
        nonlocal open_unit, open_retry
        if open_unit is not None and open_retry:
            heapq.heappush(retry_pending, info[open_unit][3])
        open_unit, open_retry = None, False

    for item in events:
        if (type(item['seq']) is not int or item['seq'] <= 0 or not plausible_time(item['time'], created_at)
                or not isinstance(item['detail'], str) or not isinstance(item['kind'], str)):
            raise RuntimeError('invalid event fields')
        if item['time'] < previous:
            raise RuntimeError('event times are not monotonic with sequence')
        previous, kind, detail, last = item['time'], item['kind'], item['detail'], item
        if completed:
            raise RuntimeError('event history continues after completion')
        if first != (kind == 'created'):
            raise RuntimeError('invalid created event count')
        if adopting and kind != 'resume':
            raise RuntimeError('an adopted owner is not followed by the resume that adopts it')
        if kind == 'created':
            created += 1
        elif kind == 'owner-adopted':
            if not session_open:
                raise RuntimeError('event history adopts an owner that is not stale')
            adoption = adapters.strict_loads(detail)
            if (not isinstance(adoption, dict) or set(adoption) != {'previous', 'by', 'why'}
                    or not valid_owner(adoption['previous']) or not valid_owner(adoption['by'])
                    or adoption['why'] not in ADOPTION_REASONS or canonical(adoption) != detail):
                raise RuntimeError('invalid owner adoption event')
            adopting = True
        elif kind == 'resume':
            if finished:
                raise RuntimeError('event history resumes after finish')
            record = adapters.strict_loads(detail)
            if (not adapters.same_admission(record, admission) or not isinstance(record, dict)
                    or set(record) != set(adapters.ADMISSION_KEYS)
                    or any((record[k] is None) != (admission[k] is None) or (isinstance(record[k], str) and k.endswith(
                        '_sha256') and not HEX64.fullmatch(record[k])) for k in record)):
                raise RuntimeError('a session ran under an admission that differs from the run record')
            close_open()
            session_open, adopting = True, False
        elif kind == 'produce':
            if not session_open or open_unit is not None or exhausted_seen:
                raise RuntimeError('event history has production outside an active session')
            produce = adapters.strict_loads(detail)
            if (not isinstance(produce, dict) or set(produce) != {'n', 'exhausted'} or type(produce['n']) is not int
                    or produce['n'] < 0 or type(produce['exhausted']) is not bool):
                raise RuntimeError('invalid production event')
            produced += produce['n']
            exhausted_seen = produce['exhausted']
        elif kind in ('unit-start', 'unit-done', 'unit-abandoned'):
            if detail not in info:
                raise RuntimeError('event references unknown unit')
            if not session_open:
                raise RuntimeError('event history has unit work outside a resumed session')
            if kind == 'unit-start':
                if open_unit is not None:
                    raise RuntimeError('event history has unit-start out of order')
                if retry_pending:
                    expected_index = retry_pending[0]
                    from_retry = True
                else:
                    while next_idx < len(order) and dones[order[next_idx]]:
                        next_idx += 1
                    expected_index, from_retry = next_idx, False
                    if next_idx >= produced:
                        raise RuntimeError('event history has unit-start out of order')
                if expected_index >= len(order) or detail != order[expected_index]:
                    raise RuntimeError('event history has unit-start out of order')
                if from_retry:
                    heapq.heappop(retry_pending)
                open_unit, open_retry = detail, from_retry
                starts[detail] += 1
                last_start[detail] = item['seq']
            else:
                if open_unit != detail:
                    raise RuntimeError('event history has unit-done without its start')
                if kind == 'unit-abandoned':
                    close_open()
                else:
                    open_unit, open_retry = None, False
                    dones[detail] += 1
                    done_seq[detail] = item['seq']
        elif kind in ('paused', 'failed'):
            if not session_open or (kind == 'failed' and not detail):
                raise RuntimeError('event history ends a session that is not in progress')
            close_open()
            session_open = False
        elif kind == 'unit-retry':
            if session_open or not exhausted_seen:
                raise RuntimeError('event history retries a unit inside a session or before exhaustion')
            retry = retry_detail(detail, verify)
            key = retry['key']
            if key not in info or dones[key] != retried[key] + 1 or retry['retry'] != retried[key] + 1:
                raise RuntimeError('event history retries a unit that did not fail')
            retried[key] += 1
            heapq.heappush(retry_pending, info[key][3])
            finished = False
        elif kind == 'finished-unvalidated':
            if not session_open or open_unit is not None or not exhausted_seen or retry_pending:
                raise RuntimeError('event history finishes before verified source exhaustion')
            session_open, finished = False, True
        elif kind in ('validation-failed', 'complete'):
            if not finished or not HEX64.fullmatch(detail):
                raise RuntimeError('event history validates an unfinished run')
            completed = kind == 'complete'
        else:
            raise RuntimeError('invalid event kind')
        first = False
    if adopting:
        raise RuntimeError('an adopted owner is not followed by the resume that adopts it')
    if created != 1 or last is None:
        raise RuntimeError('invalid created event count')
    if produced != len(order) or exhausted_seen != exhausted:
        raise RuntimeError('production events inconsistent with committed units')
    if checkpoint > last['time']:
        raise RuntimeError('checkpoint is later than the last event')
    expected_last = {'created': ('created',), 'paused': ('paused', 'unit-retry'), 'failed': ('failed',),
                     'finished-unvalidated': ('finished-unvalidated', 'validation-failed'),
                     'complete': ('complete',)}
    if session_open != (state == 'running') or (state != 'running' and last['kind'] not in expected_last[state]):
        raise RuntimeError('event history inconsistent with lifecycle state')
    for unit_id, (unit_state, attempts, retries, _) in info.items():
        terminal = unit_state in TERMINAL2
        if (starts[unit_id] != attempts or retried[unit_id] != retries
                or dones[unit_id] != int(terminal) + retried[unit_id]
                or (terminal and last_start[unit_id] >= done_seq[unit_id])):
            raise RuntimeError('unit event history mismatch')
        if unit_state == 'running' and unit_id != open_unit:
            raise RuntimeError('event history inconsistent with lifecycle state or running unit')
    return last['time']


def iter_events(db):
    last = 0
    while True:
        rows = page(db, 'select seq,time,kind,detail from events where seq>? order by seq limit 5000', (last,))
        if not rows:
            return
        for row in rows:
            yield dict(row)
        last = rows[-1]['seq']


class UnitStream:
    """Re-iterable, paged, read-only view of the committed unit records (a copy per iteration).

    Nothing but one page is held in memory, so a validation of a 189,168-unit grid needs memory for the
    unit keys only.  Every iteration re-decodes and re-checks its rows.  Each page is read in a short
    transaction of its own, so a long scan never blocks the coordinator's commits; if another connection
    commits during an iteration the scan fails closed (a run must be quiescent to be validated).
    """

    def __init__(self, path, count):
        self.path, self.count = Path(path), count

    def __len__(self):
        return self.count

    @staticmethod
    def _record(row):
        return {k: row[k] for k in ('seq', 'key', 'payload', 'state', 'outcome', 'reason', 'result', 'inputs',
                                    'artifacts', 'attempts', 'retries')}

    def __iter__(self):
        index = 0
        with closing(connection(self.path / 'state.sqlite', True)) as db:
            version = data_version(db)
            while index < self.count:
                rows = page(db, f'select {UNIT_COLUMNS} from units where seq>? and seq<=? order by seq limit ?',
                            (index, self.count, PAGE))
                if not rows:
                    raise RuntimeError('unit records vanished while being read')
                for raw in rows:
                    yield self._record(decode_row2(dict(raw), index))
                    index += 1
            if changed_since(db, version):
                raise RuntimeError('unit records changed while being read; a coordinator is writing')

    def __getitem__(self, position):
        if isinstance(position, slice):
            return tuple(itertools.islice(iter(self), *position.indices(self.count)))
        if not -self.count <= position < self.count:
            raise IndexError(position)
        position %= self.count
        with closing(connection(self.path / 'state.sqlite', True)) as db:
            row = db.execute(f'select {UNIT_COLUMNS} from units where seq=?', (position + 1,)).fetchone()
        return self._record(decode_row2(dict(row), position))


@controlled
def load_run2(path, compatible=True):
    """Read-only integrity check of every committed record, artifact and input; returns the loaded run.

    Units and events are streamed in pages, each read in a short transaction of its own (no long-lived
    read lock: a coordinator's commits are never blocked for longer than one page); only keys and counters
    are kept per unit.  If another connection commits while the run is being read, the read fails closed.
    """
    path = Path(path).resolve()
    if compatible:
        raw, manifest, registration, adapter = read_manifest2(path, True, True)
    else:
        (raw, manifest), registration, adapter = read_manifest2(path, False, False), None, None
    created_at = manifest_created(manifest)
    plan_total = manifest['plan']['total']
    caps = manifest['adapter']['caps']
    fixture = manifest['adapter']['kind'] == 'fixture'
    with closing(connection(path / 'state.sqlite', True)) as db:
        version = data_version(db)
        meta = {}
        for key, value in page(db, 'select key,value from meta'):
            if type(key) is not str or type(value) is not str:
                raise RuntimeError('invalid meta record')
            meta[key] = adapters.strict_loads(value)
        if (type(meta.get('schema')) is not int or meta['schema'] != SCHEMA2
                or meta.get('manifest_hash') != digest(raw)):
            raise RuntimeError('checkpoint schema or manifest mismatch')
        if page(db, 'pragma integrity_check')[0][0] != 'ok':
            raise RuntimeError('SQLite integrity failure')
        if set(meta) != META2:
            raise RuntimeError('unexpected or missing meta keys')
        if (not shape_ok(meta['cursor'], manifest['plan']['initial_cursor'])
                or not shape_ok(meta['rng'], manifest['plan']['initial_rng'])):
            raise RuntimeError('producer cursor or RNG state has the wrong type or shape')
        order, info, recount = [], {}, Counter()
        running, verified = [], set()
        checked_inputs = checked_artifacts = 0
        replay_max = replay_units = 0
        results = hashlib.sha256()
        last = 0
        while True:
            rows = page(db, f'select {UNIT_COLUMNS} from units where seq>? order by seq limit ?', (last, PAGE))
            if not rows:
                break
            for raw_row in rows:
                row = decode_row2(dict(raw_row), len(order))
                last = row['seq']
                results.update(canonical([row['key'], row['outcome'], raw_row['result_sha256']]).encode() + b'\n')
                if fixture and (not isinstance(caps, dict) or last > caps['max_units']):
                    raise RuntimeError('fixture size cap exceeded')
                for ref in row['inputs']:
                    if ref['sha256'] not in verified:
                        verified.add(ref['sha256'])
                        verified_bytes(path, ref, 'input')
                        checked_inputs += 1
                for ref in row['artifacts']:
                    data = verified_bytes(path, ref, 'artifact')
                    checked_artifacts += 1
                    if ref['name'] == 'result.json' and data != canonical(row['result']).encode():
                        raise RuntimeError('missing or corrupt committed artifact')
                order.append(row['key'])
                info[row['key']] = [row['state'], row['attempts'], row['retries'], len(order) - 1]
                recount[row['state']] += 1
                if row['state'] == 'running':
                    running.append(row['key'])
                wasted = row['attempts'] - row['retries'] - (1 if row['attempts'] else 0)
                replay_max, replay_units = max(replay_max, wasted), replay_units + (wasted > 0)
        if meta['plan_total'] != plan_total or (plan_total is not None and len(order) > plan_total):
            raise RuntimeError('work plan coverage mismatch')
        counters = meta['counters']
        expected = {'produced': len(order), 'done': recount['done'], 'unresolved': recount['unresolved'],
                    'failed': recount['failed']}
        if (not isinstance(counters, dict) or counters != expected
                or any(type(v) is not int for v in (counters or {}).values())):
            raise RuntimeError('committed counters differ from unique durable unit records')
        state, exhausted = meta['state'], meta['source_exhausted']
        checkpoint = _ts(meta, 'checkpoint', created_at)
        _ts(meta, 'heartbeat', created_at, nullable=state == 'created')
        if state not in LIFECYCLE2 or type(exhausted) is not bool:
            raise RuntimeError('invalid lifecycle metadata')
        owner, current = meta['owner'], meta['current']
        if state == 'running':
            if not valid_owner(owner):
                raise RuntimeError('running state lacks valid owner')
            if len(running) > 1 or (running[0] if running else None) != current:
                raise RuntimeError('running unit/current mismatch')
        elif owner is not None or current is not None or running:
            raise RuntimeError('non-running state has owner or running unit')
        failure = meta['failure']
        if (type(failure) is not str or not failure) if state == 'failed' else failure is not None:
            raise RuntimeError('failure reason inconsistent with lifecycle state')
        if state == 'created' and (order or exhausted):
            raise RuntimeError('created state has produced work')
        if exhausted and plan_total is not None and len(order) != plan_total:
            raise RuntimeError('source exhausted with incomplete known-total coverage')
        if state in ('finished-unvalidated', 'complete') and (
                not exhausted or any(info[k][0] not in TERMINAL2 for k in order)):
            raise RuntimeError('finished state has unfinished units')
        check_events2(iter_events(db), order, info, state, created_at, exhausted, checkpoint, manifest['admission'],
                      lambda ref: verified_bytes(path, ref, 'attempt artifact'))
        events_tail = page(db, 'select detail from events where kind=? order by seq desc limit 1', ('complete',))
        events_tail = events_tail[0] if events_tail else None
        produce_events = page(db, 'select count(*) from events where kind=?', ('produce',))[0][0]
        if changed_since(db, version):
            raise RuntimeError('run state changed while it was being read; a coordinator is writing, so '
                               'validate a quiescent run')
    results_sha256 = results.hexdigest()
    if state == 'complete':
        try:
            report_raw = read_artifact(path / 'validation.json')
            report = adapters.strict_loads(report_raw)
        except (RuntimeError, ValueError):
            raise RuntimeError('complete run lacks a valid validation report') from None
        if (events_tail is None or digest(report_raw) != events_tail[0] or not isinstance(report, dict)
                or report.get('passed') is not True or report.get('manifest_sha256') != digest(raw)
                or not adapters.same_admission(report.get('admission'), manifest['admission'])
                or report.get('coverage', {}).get('produced') != len(order)):
            raise RuntimeError('validation report does not support completion')
        # Reports written before the digest existed lack the field; every newer report binds the results.
        if 'results_sha256' in report and report['results_sha256'] != results_sha256:
            raise RuntimeError('committed results differ from the validated report; run validate again')

    def read_input(ref):
        if not isinstance(ref, dict) or set(ref) != {'name', 'path', 'sha256', 'size'} \
                or ref['path'] != f"inputs/{ref['sha256']}.json":
            raise RuntimeError('invalid input reference')
        return verified_bytes(path, ref, 'input')
    records = adapters.Records(units=UnitStream(path, len(order)), exhausted=exhausted, cursor=meta['cursor'],
                               rng=meta['rng'], read_input=read_input, produce_events=produce_events)
    return {'path': path, 'raw': raw, 'manifest': manifest, 'meta': meta, 'records': records, 'counts': recount,
            'results_sha256': results_sha256,
            'registration': registration, 'adapter': adapter,
            'verified': {'inputs': checked_inputs, 'artifacts': checked_artifacts},
            'replay': {'max_replays_per_unit': replay_max, 'units_replayed': replay_units}}


def adapter_checks(adapter, plan, records, deep):
    """Adapter validation (and, when ``deep``, independent recomputation); any exception is an error."""
    errors, notes = [], {}
    try:
        checked = adapter.validate(plan, records)
        errors.extend(checked.errors)
        notes.update(checked.notes)
        if deep:
            recomputed = adapter.recompute(plan, records)
            errors.extend(recomputed.errors)
            notes.update(recomputed.notes)
    except Exception as exc:
        errors.append(f'adapter validation raised {type(exc).__name__}: {exc}')
    return errors, notes


@controlled
def inspect_v2(path, compatible=True):
    return load_run2(path, compatible)['manifest']


@controlled
def status_v2(path):
    path = Path(path).resolve()
    raw, manifest = read_manifest2(path, compatible=False, deep=False)
    created_at = manifest_created(manifest)
    with closing(connection(path / 'state.sqlite', True)) as db:
        db.execute('BEGIN')
        meta = {}
        for key in ('schema', 'state', 'heartbeat', 'checkpoint', 'current', 'owner', 'source_exhausted', 'counters',
                    'plan_total', 'failure'):
            meta[key] = getmeta(db, key)
        if type(meta['schema']) is not int or meta['schema'] != SCHEMA2:
            raise RuntimeError('unsupported checkpoint schema')
        state = meta['state']
        if state not in LIFECYCLE2:
            raise RuntimeError('invalid lifecycle metadata')
        heartbeat = _ts(meta, 'heartbeat', created_at, nullable=state == 'created')
        checkpoint = _ts(meta, 'checkpoint', created_at)
        current, owner = meta['current'], meta['owner']
        if current is not None and not isinstance(current, str):
            raise RuntimeError('invalid current unit')
        if state == 'running':
            if not valid_owner(owner):
                raise RuntimeError('running state lacks valid owner')
            try:
                check_previous_owner(owner)
                state = 'stale/unknown'
            except RuntimeError:
                if not owner or owner['host'] != socket.gethostname() or owner['boot'] != identity()['boot']:
                    state = 'stale/unknown'
        elif owner is not None:
            raise RuntimeError('non-running state has owner')
        exhausted, counters = meta['source_exhausted'], meta['counters']
        if (type(exhausted) is not bool or not isinstance(counters, dict)
                or set(counters) != {'produced', 'done', 'unresolved', 'failed'}
                or any(type(v) is not int or v < 0 for v in counters.values())
                or (meta['state'] in ('finished-unvalidated', 'complete') and not exhausted)):
            raise RuntimeError('source exhaustion inconsistent with lifecycle')
        plan_total = meta['plan_total']
        if not (plan_total is None or (type(plan_total) is int and plan_total >= 0)):
            raise RuntimeError('invalid plan total')
        # Derived from the transactional counters (O(1) per progress snapshot); inspect/validate recount rows.
        terminal = sum(counters[k] for k in ('done', 'unresolved', 'failed'))
        running = 1 if current is not None else 0
        counts = {k: v for k, v in {'done': counters['done'], 'unresolved': counters['unresolved'],
                                    'failed': counters['failed'], 'running': running,
                                    'pending': counters['produced'] - terminal - running}.items() if v}
        if counters['produced'] < terminal + running:
            raise RuntimeError('committed counters are inconsistent')
        total = plan_total if plan_total is not None else (counters['produced'] if exhausted else None)
        ident = manifest['adapter']
        return {'run_id': manifest['run_id'], 'state': state, 'counts': counts,
                'adapter': {'id': ident['id'], 'version': ident['version'], 'kind': ident['kind']},
                'produced': counters['produced'], 'total': total, 'total_known': total is not None,
                'outcomes': {k: counters[k] for k in ('done', 'unresolved', 'failed')},
                'source_exhausted': exhausted, 'current': current, 'owner': owner,
                'failure': meta['failure'], 'heartbeat': heartbeat,
                'heartbeat_age': now() - heartbeat if heartbeat is not None else None,
                'checkpoint': checkpoint, 'checkpoint_age': now() - checkpoint,
                'last_event': db.execute('select max(seq) from events').fetchone()[0]}


def check_batch(batch, cursor, rng, produced, plan_total, registration):
    if not isinstance(batch, adapters.Batch) or not isinstance(batch.exhausted, bool) \
            or not isinstance(batch.units, (tuple, list)) or len(batch.units) > MAX_BATCH_UNITS:
        raise ProducerError('producer returned an invalid batch')
    for value in (batch.next_cursor, batch.next_rng):
        if adapters.strict_loads(canonical(value)) != value:
            raise ProducerError('producer cursor or RNG state is not JSON-strict')
    limit = registration.caps['max_artifact_bytes'] if registration.caps else MAX_ARTIFACT_BYTES
    seen = set()
    for unit in batch.units:
        if (not isinstance(unit, adapters.Unit) or not isinstance(unit.key, str) or not HEX64.fullmatch(unit.key)
                or unit.key in seen or not isinstance(unit.payload, dict)
                or adapters.strict_loads(canonical(unit.payload)) != unit.payload):
            raise ProducerError('producer returned an invalid or duplicate unit')
        seen.add(unit.key)
        names = [d.name for d in unit.inputs]
        if (len(set(names)) != len(names) or any(
                not isinstance(d, adapters.ArtifactDraft) or not isinstance(d.name, str)
                or not adapters.NAME.fullmatch(d.name) or not isinstance(d.data, bytes) or len(d.data) > limit
                for d in unit.inputs)):
            raise ProducerError('producer returned an invalid input artifact')
    total_after = produced + len(batch.units)
    if registration.caps and total_after > registration.caps['max_units']:
        raise ProducerError('fixture size cap exceeded')
    if plan_total is not None and (total_after > plan_total or (batch.exhausted and total_after != plan_total)):
        raise ProducerError('producer disagrees with the known total')
    if not batch.units and not batch.exhausted and batch.next_cursor == cursor and batch.next_rng == rng:
        raise ProducerError('empty nonterminal batch made no progress')


def check_outcome(outcome, limit):
    if not isinstance(outcome, adapters.Outcome) or outcome.category not in adapters.OUTCOMES \
            or not isinstance(outcome.result, dict):
        raise ValueError('invalid outcome category or result')
    text = canonical(outcome.result)
    if adapters.strict_loads(text) != outcome.result:
        raise ValueError('result is not JSON-strict')
    reason = outcome.reason
    if reason is not None and (not isinstance(reason, str) or len(reason) > 2000):
        raise ValueError('invalid outcome reason')
    if outcome.category == 'failed' and not reason:
        raise ValueError('failed outcome needs a reason')
    if outcome.category == 'done' and reason is not None:
        raise ValueError('a done outcome carries no reason')
    names = [d.name for d in outcome.artifacts]
    if (len(set(names)) != len(names) or 'result.json' in names or any(
            not isinstance(d, adapters.ArtifactDraft) or not isinstance(d.name, str)
            or not adapters.NAME.fullmatch(d.name) or not isinstance(d.data, bytes) or len(d.data) > limit
            for d in outcome.artifacts)) or len(text) > limit:
        raise ValueError('invalid artifact drafts')
    return text


def ref(name, rel, data):
    return {'name': name, 'path': rel, 'sha256': digest(data), 'size': len(data)}


def recover_and_load(path):
    """With the coordinator lock held: let SQLite roll back a hot journal, then fully validate the run
    (manifest, source, environment, every record, cursor/RNG state and the adapter's cheap checks)."""
    _, initial, registration, _ = read_manifest2(path, compatible=True, deep=True)
    admission = admission_for(registration)
    if not adapters.same_admission(admission.record, initial['admission']):
        raise AdmissionRefused('the gate decision or evidence changed since this run was admitted; '
                               'continue only by starting a new run with an explicit --parent link')
    if initial.get('journal') != 'DELETE' or initial.get('synchronous') != 'EXTRA':
        raise RuntimeError('unsupported recovery journal configuration')
    db_path = path / 'state.sqlite'
    header = read_regular(db_path, 20)
    if not header.startswith(b'SQLite format 3\x00') or header[18:20] != b'\x01\x01':
        raise RuntimeError('unsupported or invalid SQLite database header')
    with closing(sqlite3.connect(db_path.as_uri() + '?mode=rw', uri=True, timeout=5)) as recovery:
        recovery.execute('SELECT count(*) FROM sqlite_master').fetchone()
    loaded = load_run2(path, True)
    plan = loaded['adapter'].describe(loaded['manifest']['config'])
    errors, _ = adapter_checks(loaded['adapter'], plan, loaded['records'], deep=False)
    if errors:
        raise RuntimeError('adapter validation of durable records failed: ' + '; '.join(errors[:5]))
    return loaded, plan, admission


def execute_v2(path, adopt_stale_owner=False):
    path = Path(path).resolve()
    if not path.is_dir() or not (path / 'manifest.json').is_file():
        raise FileNotFoundError(errno.ENOENT, 'run does not exist or has no manifest', str(path))
    try:
        # Admission precedes the lock, SQLite recovery and any adapter code that does real work.
        _, pre = read_manifest2(path, compatible=False, deep=False)
        admission_for(adapters.resolve_key(pre['adapter']['id'], pre['adapter']['version'],
                                           pre['adapter']['contract']))
        with lock(path):
            loaded, plan, admission = recover_and_load(path)
            with connection(path / 'state.sqlite') as db:
                previous = getmeta(db, 'owner')
                why = check_previous_owner(previous, adopt_stale_owner)
                if getmeta(db, 'state') in ('finished-unvalidated', 'complete'):
                    raise RuntimeError('all work already finished; use validate --write-report to complete')
                sweep_temp(path)
                adopted = None if why is None else {'previous': previous, 'by': identity(), 'why': why}
                coordinate(path, db, loaded['manifest'], loaded['registration'], loaded['adapter'], plan,
                           admission.record, adopted)
    except Timeout as exc:
        raise RuntimeError('another coordinator holds the run lock') from exc


def retry_failed(path, keys=None, reason=''):
    """Return failed units to pending, logged and bounded; the run becomes ``paused`` and must be resumed.

    Each retry appends a ``unit-retry`` event preserving the failed attempt (reason, result checksum and
    artifact references; the failed attempt's files stay on disk untouched).  A unit may be retried
    ``MAX_UNIT_RETRIES`` times.  Failed units keep blocking ``complete`` until they succeed or are unresolved.
    """
    path = Path(path).resolve()
    if schema_of(path) != SCHEMA2:
        raise RuntimeError('retry-failed needs an adapter-based run')
    if not isinstance(reason, str) or len(reason) > 500:
        raise ValueError('reason must be text of at most 500 characters')
    if not path.is_dir() or not (path / 'manifest.json').is_file():
        raise FileNotFoundError(errno.ENOENT, 'run does not exist or has no manifest', str(path))
    _, pre = read_manifest2(path, compatible=False, deep=False)
    admission_for(adapters.resolve_key(pre['adapter']['id'], pre['adapter']['version'], pre['adapter']['contract']))
    try:
        with lock(path):
            loaded, plan, admission = recover_and_load(path)
            guard_for(loaded['registration'], admission.record)()
            with connection(path / 'state.sqlite') as db:
                check_previous_owner(getmeta(db, 'owner'))
                state = getmeta(db, 'state')
                if state not in ('paused', 'finished-unvalidated'):
                    raise RuntimeError(f'retry-failed needs a paused or finished-unvalidated run, not {state}')
                rows = db.execute("select seq,id,attempts,retries,reason,result_sha256,artifacts from units "
                                  "where state='failed' order by seq").fetchall()
                if keys is not None:
                    unknown = set(keys) - {r['id'] for r in rows}
                    if unknown:
                        raise RuntimeError('not a failed unit: ' + ', '.join(sorted(unknown)))
                    rows = [r for r in rows if r['id'] in set(keys)]
                if not rows:
                    raise RuntimeError('no failed units to retry')
                spent = [r['id'] for r in rows if r['retries'] >= MAX_UNIT_RETRIES]
                if spent:
                    raise RuntimeError(f'retry bound ({MAX_UNIT_RETRIES}) reached for unit {spent[0]}')
                counters = getmeta(db, 'counters')
                with db:
                    for r in rows:
                        db.execute("update units set state='pending',outcome=NULL,reason=NULL,result=NULL,"
                                   "result_sha256=NULL,artifacts=NULL,retries=retries+1 where seq=? and state='failed'",
                                   (r['seq'],))
                    counters['failed'] -= len(rows)
                    setmeta(db, 'counters', counters)
                    setmeta(db, 'state', 'paused')
                    setmeta(db, 'checkpoint', now())
                    for r in rows:
                        event(db, 'unit-retry', canonical({
                            'key': r['id'], 'retry': r['retries'] + 1, 'operator_reason': reason,
                            'previous': {'attempts': r['attempts'], 'outcome': 'failed', 'reason': r['reason'],
                                         'result_sha256': r['result_sha256'],
                                         'artifacts': json.loads(r['artifacts'])}}))
            publish_progress(path, final=True)
            return len(rows)
    except Timeout as exc:
        raise RuntimeError('another coordinator holds the run lock') from exc


def pause_requested(path, me, resume_seq):
    """A pause request counts only if it was written for this very session (owner and event sequence)."""
    try:
        raw = read_regular(path / 'pause.request')
    except OSError:  # absent, or not a regular file
        return False
    try:
        body = json.loads(raw)
    except (ValueError, RecursionError):
        return False
    return (isinstance(body, dict) and set(body) == {'run_id', 'owner', 'sequence'} and body['run_id'] == path.name
            and body['owner'] == me and type(body['sequence']) is int and body['sequence'] >= resume_seq)


def coordinate(path, db, manifest, registration, adapter, plan, admission, adopted=None):
    stop = [False]
    caps = registration.caps
    limit = caps['max_artifact_bytes'] if caps else MAX_ARTIFACT_BYTES
    delay = manifest['operational']['unit_delay']
    me = identity()
    session = {'resume': 0}
    guard = guard_for(registration, admission)

    def request_stop(signum, frame):
        stop[0] = True

    def stopping():
        return stop[0] or pause_requested(path, me, session['resume'])

    def beat():
        with db:
            setmeta(db, 'heartbeat', now())

    hooks = adapters.Hooks(heartbeat=beat, stop_requested=stopping)
    old = {}
    try:
        for s in (signal.SIGINT, signal.SIGTERM):
            old[s] = signal.signal(s, request_stop)
        with db:
            db.execute("update units set state='pending' where state='running'")
            setmeta(db, 'current', None)
            setmeta(db, 'owner', me)
            setmeta(db, 'state', 'running')
            setmeta(db, 'failure', None)
            setmeta(db, 'heartbeat', now())
            if adopted is not None:
                event(db, 'owner-adopted', canonical(adopted))
            event(db, 'resume', canonical(admission))
        session['resume'] = db.execute('select max(seq) from events').fetchone()[0]
        # A request left behind by an earlier session (a pause racing a finish or failure) is not for us.
        if (path / 'pause.request').exists() and not pause_requested(path, me, session['resume']):
            (path / 'pause.request').unlink(missing_ok=True)
        try:
            export_events(path, full=True)
        except DERIVED_ERRORS:
            pass
        publish_progress(path)
        try:
            run_loop(path, db, registration, adapter, plan, limit, delay, stopping, hooks, guard)
        except Exception as exc:
            reason = f'{type(exc).__name__}: {exc}'[:500] or type(exc).__name__
            try:
                with db:
                    db.execute("update units set state='pending' where state='running'")
                    setmeta(db, 'current', None)
                    setmeta(db, 'owner', None)
                    setmeta(db, 'state', 'failed')
                    setmeta(db, 'failure', reason)
                    event(db, 'failed', reason)
                publish_progress(path, final=True)
            except (sqlite3.Error, OSError):
                pass
            raise
    finally:
        for s, handler in old.items():
            signal.signal(s, handler)


def run_loop(path, db, registration, adapter, plan, limit, delay, stopping, hooks, guard):
    empties = abandoned = 0
    while True:
        if stopping():
            with db:
                setmeta(db, 'state', 'paused')
                setmeta(db, 'current', None)
                setmeta(db, 'owner', None)
                event(db, 'paused')
            publish_progress(path, final=True)
            (path / 'pause.request').unlink(missing_ok=True)
            return
        row = db.execute("select seq,id,payload,inputs,retries from units where state='pending' "
                         "order by seq limit 1").fetchone()
        if row is None:
            if getmeta(db, 'source_exhausted'):
                guard()
                with db:
                    setmeta(db, 'state', 'finished-unvalidated')
                    setmeta(db, 'current', None)
                    setmeta(db, 'owner', None)
                    event(db, 'finished-unvalidated')
                publish_progress(path, final=True)
                return
            empties = produce_batch(path, db, registration, adapter, plan, limit, empties, guard)
            continue
        cause = run_one(path, db, adapter, row, limit, delay, stopping, hooks, guard)
        abandoned = abandoned + 1 if cause else 0
        if abandoned > MAX_CONSECUTIVE_ABANDONS:
            raise RuntimeError(f'unit {row["id"]} was abandoned {abandoned} times in a row (last: {cause}); the run '
                               'stops without recording a result, so it can be resumed once the cause is fixed')


def produce_batch(path, db, registration, adapter, plan, limit, empties, guard):
    cursor, rng = getmeta(db, 'cursor'), getmeta(db, 'rng')
    counters = getmeta(db, 'counters')
    try:
        batch = adapter.produce(cursor, rng)
    except Exception as exc:
        raise ProducerError(f'producer raised {type(exc).__name__}: {exc}') from exc
    try:
        check_batch(batch, cursor, rng, counters['produced'], plan.total, registration)
    except (ValueError, TypeError, AttributeError) as exc:
        raise ProducerError(f'producer returned an invalid batch: {exc}') from exc
    empties = empties + 1 if not batch.units else 0
    if empties > MAX_EMPTY_BATCHES:
        raise ProducerError('too many consecutive empty batches')
    staged = []
    for unit in batch.units:
        if db.execute('select 1 from units where id=?', (unit.key,)).fetchone():
            raise ProducerError('producer re-emitted a committed unit key')
        refs = []
        for draft in unit.inputs:
            rel = f'inputs/{digest(draft.data)}.json'
            publish(path / rel, draft.data, limit)  # durable before the unit can be scheduled
            refs.append(ref(draft.name, rel, draft.data))
        staged.append((unit, canonical(sorted(refs, key=lambda r: r['name']))))
    guard()
    with db:
        for unit, refs in staged:
            payload = canonical(unit.payload)
            db.execute('insert into units(id,payload,payload_sha256,inputs,state) values(?,?,?,?,?)',
                       (unit.key, payload, digest(payload.encode()), refs, 'pending'))
        counters['produced'] += len(staged)
        setmeta(db, 'counters', counters)
        setmeta(db, 'cursor', batch.next_cursor)
        setmeta(db, 'rng', batch.next_rng)
        if batch.exhausted:
            setmeta(db, 'source_exhausted', True)
        setmeta(db, 'checkpoint', now())
        setmeta(db, 'heartbeat', now())
        event(db, 'produce', canonical({'n': len(staged), 'exhausted': batch.exhausted}))
    publish_progress(path)
    return empties


def run_one(path, db, adapter, row, limit, delay, stopping, hooks, guard):
    """Run one unit and commit its outcome.  Returns None, or the cause when the unit was abandoned and
    requeued without a stop request: an ``Interrupted`` or an infrastructure error (OSError, MemoryError).
    Neither is a scientific result: nothing is stored for the unit and no retry budget is spent."""
    key = row['id']
    with db:
        db.execute("update units set state='running',attempts=attempts+1 where seq=?", (row['seq'],))
        setmeta(db, 'current', key)
        setmeta(db, 'heartbeat', now())
        event(db, 'unit-start', key)
    publish_progress(path)

    def requeue():
        with db:
            db.execute("update units set state='pending' where seq=?", (row['seq'],))
            setmeta(db, 'current', None)
            event(db, 'unit-abandoned', key)

    deadline = time.monotonic() + delay
    while time.monotonic() < deadline and not stopping():
        time.sleep(min(0.2, max(0, deadline - time.monotonic())))
        hooks.heartbeat()
        publish_progress(path)
    if stopping():
        return requeue()
    refs = adapters.strict_loads(row['inputs'])
    try:
        inputs = {r['name']: verified_bytes(path, r, 'input') for r in refs}
    except RuntimeError as exc:
        raise RuntimeError(f'durable input of unit {key} unusable: {exc}') from exc
    view = adapters.UnitView(key, adapters.strict_loads(row['payload']), inputs)
    try:
        outcome = adapter.run_unit(view, hooks)
    except adapters.Interrupted:
        requeue()
        return None if stopping() else 'Interrupted'
    except (OSError, MemoryError) as exc:
        requeue()
        return None if stopping() else f'{type(exc).__name__}: {exc}'[:300]
    except Exception as exc:
        outcome = adapters.Outcome('failed', {}, (), f'{type(exc).__name__}: {exc}'[:2000])
    try:
        text = check_outcome(outcome, limit)
    except ValueError as exc:
        outcome = adapters.Outcome('failed', {}, (), f'adapter returned an invalid outcome: {exc}'[:2000])
        text = '{}'
    prefix = artifact_prefix(key, row['retries'])
    refs_out = [ref('result.json', prefix + 'result.json', text.encode())]
    publish(path / refs_out[0]['path'], text.encode(), limit)
    for draft in sorted(outcome.artifacts, key=lambda d: d.name):
        rel = prefix + draft.name
        publish(path / rel, draft.data, limit)
        refs_out.append(ref(draft.name, rel, draft.data))
    guard()
    with db:
        db.execute("update units set state=?,outcome=?,reason=?,result=?,result_sha256=?,artifacts=? "
                   "where seq=? and state='running'",
                   (outcome.category, outcome.category, outcome.reason, text, digest(text.encode()),
                    canonical(sorted(refs_out, key=lambda r: r['name'])), row['seq']))
        counters = getmeta(db, 'counters')
        counters[outcome.category] += 1
        setmeta(db, 'counters', counters)
        setmeta(db, 'checkpoint', now())
        setmeta(db, 'heartbeat', now())
        setmeta(db, 'current', None)
        event(db, 'unit-done', key)
    publish_progress(path)


def validate_v2(path, write_report=False):
    """Recompute coverage from durable records, verify every artifact and input, and independently
    re-evaluate every unit (adapter ``recompute``).

    Read-only unless ``write_report``.  Writing needs the coordinator lock, a finished-unvalidated
    run, admission and source compatibility; it verifies the whole ``events.jsonl`` against SQLite, publishes
    validation.json atomically and only then, if the report passed, records the transition to ``complete``.
    Admission is re-checked immediately before the report is written and again before the transition.  A
    ``complete`` run validates against the admission it recorded, not a currently valid gate.  The report
    carries ``results_sha256``, a digest of the ordered (key, outcome, result checksum) list, which every
    later ``inspect`` of the complete run recomputes.

    Reads are paged in short transactions and never block a coordinator's commits; they fail closed if the
    run changes while being read, so validate a quiescent run.
    """
    path = Path(path).resolve()
    if not path.is_dir() or not (path / 'manifest.json').is_file():
        raise FileNotFoundError(errno.ENOENT, 'run does not exist or has no manifest', str(path))
    if not write_report:
        return build_report2(path, None)
    _, pre = read_manifest2(path, compatible=False, deep=False)
    registration = adapters.resolve_key(pre['adapter']['id'], pre['adapter']['version'], pre['adapter']['contract'])
    admission_for(registration)
    try:
        with lock(path):
            report = build_report2(path, True)
            if report['state'] is None:
                raise RuntimeError('; '.join(report['errors']))
            if report['state'] != 'finished-unvalidated':
                raise RuntimeError('a validation report can only be written for a finished-unvalidated run')
            guard = guard_for(registration, report['admission'])
            guard()
            # As lock holder, verify the whole derived events file against SQLite (and repair it) before completion.
            report['events_jsonl'] = {'whole_file_verified': True, 'repaired': _export_events(path, True, True)[1]}
            data = (canonical(report) + '\n').encode()
            target = path / 'validation.json'
            if target.exists():
                old = read_artifact(target)
                publish(path / f'validation.{digest(old)[:12]}.json', old)
            atomic(target, data)
            guard()
            with connection(path / 'state.sqlite') as db:
                with db:
                    if report['passed']:
                        setmeta(db, 'state', 'complete')
                    setmeta(db, 'checkpoint', now())
                    event(db, 'complete' if report['passed'] else 'validation-failed', digest(data))
            publish_progress(path, final=True)
            return report
    except Timeout as exc:
        raise RuntimeError('another coordinator holds the run lock') from exc


def build_report2(path, compatible):
    raw, manifest = read_manifest2(path, compatible=False, deep=False)
    registration = adapters.resolve_key(manifest['adapter']['id'], manifest['adapter']['version'],
                                        manifest['adapter']['contract'])
    errors, loaded = [], None
    try:
        loaded = load_run2(path, compatible=bool(compatible))
    except RuntimeError as exc:
        errors.append(f'integrity: {exc}')
    report = {'run_id': manifest['run_id'], 'manifest_sha256': digest(raw), 'adapter': manifest['adapter']['id'],
              'adapter_kind': manifest['adapter']['kind'], 'validated_at': now(), 'admission': None}
    if loaded is None:
        report.update(state=None, integrity='failed', coverage=None,
                      adapter_validation={'status': 'skipped: integrity failure', 'errors': [], 'notes': {}},
                      errors=errors, passed=False, complete=False)
        return report
    meta, recount = loaded['meta'], loaded['counts']
    total = manifest['plan']['total']
    coverage = {'produced': recount.total(), 'planned_total': total, 'source_exhausted': meta['source_exhausted'],
                'pending': recount['pending'], 'running': recount['running'], 'done': recount['done'],
                'unresolved': recount['unresolved'], 'failed': recount['failed'],
                'inputs_verified': loaded['verified']['inputs'], 'artifacts_verified': loaded['verified']['artifacts'],
                'replay': loaded['replay']}
    if not meta['source_exhausted']:
        errors.append('source not exhausted')
    if recount['pending'] or recount['running']:
        errors.append('units still pending or running')
    if total is not None and recount.total() != total:
        errors.append('produced units differ from the frozen total')
    if recount['failed']:
        errors.append(f"{recount['failed']} failed units; failures block completion")
    if recount['unresolved'] and not manifest['plan']['allow_unresolved']:
        errors.append('unresolved units are not permitted by the frozen policy')
    adapter_status, adapter_errors, notes = 'skipped: adapter not admitted', [], {}
    # A complete run was admitted when it was validated; re-validating it must not need a gate that has
    # since expired or changed, so it is checked against the admission it recorded.
    admission = None if meta['state'] == 'complete' else adapters.admit(registration, environment())
    if admission is None or admission.admitted:
        if admission is None:
            report['admission'] = manifest['admission']
        else:
            report['admission'] = admission.record
            if not adapters.same_admission(admission.record, manifest['admission']):
                errors.append('the gate decision or evidence differs from the admission recorded for this run')
        try:
            adapter = registration.factory()
            plan = adapter.describe(manifest['config'])
            if plan.as_dict() != manifest['plan']:
                raise RuntimeError('plan differs from the manifest')
            adapter_errors, notes = adapter_checks(adapter, plan, loaded['records'], deep=True)
            adapter_status = 'failed' if adapter_errors else 'passed'
        except Exception as exc:
            adapter_status, adapter_errors = 'failed', [f'adapter validate raised {type(exc).__name__}: {exc}']
    else:
        errors.append('adapter validation skipped: ' + '; '.join(admission.errors))
    errors.extend(f'adapter: {e}' for e in adapter_errors)
    report.update(state=meta['state'], integrity='ok', coverage=coverage, results_sha256=loaded['results_sha256'],
                  adapter_validation={'status': adapter_status, 'errors': adapter_errors, 'notes': notes},
                  unresolved_policy=('unresolved units are counted and are never negative findings; they do not '
                                     'support universal claims' if recount['unresolved'] else None),
                  errors=errors, passed=not errors, complete=meta['state'] == 'complete')
    return report


# ---------------------------------------------------------------------------
# Public dispatch: schema 1 (synthetic-v1) or schema 2 (registered adapters)
# ---------------------------------------------------------------------------

def inspect(path, compatible=True):
    return (inspect_v2 if schema_of(path) == SCHEMA2 else inspect_v1)(path, compatible)


def status(path):
    return (status_v2 if schema_of(path) == SCHEMA2 else status_v1)(path)


def execute(path, adopt_stale_owner=False):
    if threading.current_thread() is not threading.main_thread():
        raise RuntimeError('coordinator must run in the main thread')
    if schema_of(path) != SCHEMA2:
        if adopt_stale_owner:
            raise RuntimeError('--adopt-stale-owner needs an adapter-based run')
        return execute_v1(path)
    return execute_v2(path, adopt_stale_owner)


def validate(path, write_report=False):
    if schema_of(path) != SCHEMA2:
        raise RuntimeError('validate --write-report and generic validation need an adapter-based run')
    return validate_v2(path, write_report)
