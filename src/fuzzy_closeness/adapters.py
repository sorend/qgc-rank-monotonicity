"""Adapter protocol, registry, admission, and the fixture and pilot adapters.

The coordinator in ``runner.py`` owns every durable write: lifecycle state,
counters, cursors, SQL, and published files.  Adapters only describe a plan,
produce units, run one unit, and validate durable records.  They receive no
database handle; the sole hooks are a heartbeat and a stop-request query.

Admission has two classes.  ``fixture`` adapters exist only to test the runtime
and carry hard size caps recorded in the manifest.  ``research`` adapters are
refused at start and at every resume unless an independently supplied core
R.GATE decision file and adapter evidence under ``GATE_DIR`` pass
``adapter_gate.diagnose_evidence`` plus strict-JSON and artifact-binding checks.
There is no flag or environment variable that bypasses this.  Nothing here
creates the gate files.  A run is bound to its decision ID and identity hash
(``ADMISSION_BINDING``), so a renewed gate with the same identity does not
strand it.  See ``research/r-runtime-notes.md``.
"""
from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import stat
from typing import Any, Callable, Mapping

from . import adapter_gate, enumeration, nauty, pilot, sampling

CONTRACT_VERSION = 'fcg-adapter-contract-1'
ROOT = Path(__file__).resolve().parents[2]
GATE_DIR = ROOT / 'research' / 'gate'
MAX_GATE_FILE = 1 << 20
NAME = re.compile(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,63}\Z')
OUTCOMES = ('done', 'unresolved', 'failed')
MAX_REPORTED_ERRORS = 100

# Every module of the package is runtime code (the pilot core and the backup tool are recovery evidence too).
RUNTIME_FILES = tuple(sorted(f'src/fuzzy_closeness/{p.name}' for p in (ROOT / 'src/fuzzy_closeness').glob('*.py'))
                      ) + ('experiments/runner.py',)
# Every test module that constitutes recovery or numerical-core evidence.
TEST_FILES = ('tests/conftest.py', 'tests/test_adapter_gate.py', 'tests/test_adapters.py', 'tests/test_backup.py',
              'tests/test_certificates.py', 'tests/test_diagnostics.py', 'tests/test_enumeration.py',
              'tests/test_enumeration_adapter.py', 'tests/test_nauty.py', 'tests/test_pilot.py',
              'tests/test_public_adapter.py', 'tests/test_public_graphs.py', 'tests/test_published_controls.py',
              'tests/test_reversal_certificates.py', 'tests/test_runner.py',
              'tests/test_runner_adapters.py', 'tests/test_runner_hardening.py', 'tests/test_sampling.py',
              'tests/test_sampling_adapter.py', 'tests/test_scores.py')
DEPENDENCY_FILES = ('pyproject.toml', 'uv.lock')
RUNTIME_CAPABILITIES = ('transactional-results', 'durable-inputs', 'pause-resume', 'sigkill-resume',
                        'dynamic-producer', 'single-writer')
ADMISSION_POLICY = {'policy': 'fcg-admission-1', 'modes': ['serial'],
                    'capabilities': sorted(RUNTIME_CAPABILITIES)}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha256(rel: str) -> str:
    return digest((ROOT / rel).read_bytes())


def _no_duplicates(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f'duplicate JSON key {key!r}')
        out[key] = value
    return out


def _reject_constant(token):
    raise ValueError(f'non-strict JSON constant {token}')


def _finite_float(text):
    value = float(text)
    if not math.isfinite(value):
        raise ValueError('non-finite JSON number')
    return value


def strict_loads(raw):
    """JSON with duplicate keys, NaN/Infinity and overflowing numbers rejected."""
    return json.loads(raw, object_pairs_hook=_no_duplicates, parse_constant=_reject_constant,
                      parse_float=_finite_float)


# ---------------------------------------------------------------------------
# Protocol types
# ---------------------------------------------------------------------------

class Interrupted(Exception):
    """An adapter may raise this from run_unit to abandon a unit for replay.  The coordinator bounds
    consecutive abandonments that no stop request explains (``runner.MAX_CONSECUTIVE_ABANDONS``)."""


@dataclass(frozen=True)
class ArtifactDraft:
    name: str
    data: bytes


@dataclass(frozen=True)
class Plan:
    """Frozen scientific plan.  ``total`` is None for an unknown-length source."""
    config: dict
    total: int | None
    key_scheme: str
    initial_cursor: Any
    initial_rng: Any
    allow_unresolved: bool
    max_replay: str
    rng_algorithm: str | None = None
    versions: dict = field(default_factory=dict)

    def as_dict(self) -> dict:
        return {'config': self.config, 'total': self.total, 'key_scheme': self.key_scheme,
                'initial_cursor': self.initial_cursor, 'initial_rng': self.initial_rng,
                'allow_unresolved': self.allow_unresolved, 'max_replay': self.max_replay,
                'rng_algorithm': self.rng_algorithm, 'versions': self.versions}


@dataclass(frozen=True)
class Unit:
    key: str
    payload: dict
    inputs: tuple = ()  # ArtifactDrafts published durably before the unit may run


@dataclass(frozen=True)
class Batch:
    units: tuple
    next_cursor: Any
    next_rng: Any
    exhausted: bool


@dataclass(frozen=True)
class UnitView:
    key: str
    payload: dict
    inputs: Mapping[str, bytes]  # verified against their committed checksums


@dataclass(frozen=True)
class Outcome:
    category: str  # done | unresolved | failed
    result: dict
    artifacts: tuple = ()
    reason: str | None = None


@dataclass(frozen=True)
class Hooks:
    heartbeat: Callable[[], None]
    stop_requested: Callable[[], bool]


@dataclass(frozen=True)
class Records:
    """Copies of durable records, in production order; mutating them changes nothing.

    ``units`` is a re-iterable sequence (``len``, iteration, indexing).  The coordinator streams it
    from SQLite page by page, so an adapter should iterate once and never materialize it.
    ``read_input(ref)`` returns the committed, checksum-verified bytes of an input reference
    taken from a unit record (``None`` when unavailable).  ``produce_events`` is the number of
    committed ``produce`` events (one per producer call), or ``None`` when unknown.
    """
    units: Any
    exhausted: bool
    cursor: Any
    rng: Any
    read_input: Callable[[dict], bytes] | None = None
    produce_events: int | None = None


@dataclass(frozen=True)
class Report:
    errors: tuple = ()
    notes: dict = field(default_factory=dict)


class Adapter(ABC):
    """Responsibilities only; the coordinator validates and commits everything returned."""

    @abstractmethod
    def describe(self, config: dict) -> Plan:
        """Validate and freeze ``config``; bind this instance to the plan. No scientific work."""

    @abstractmethod
    def produce(self, cursor, rng_state) -> Batch:
        """Deterministic bounded source step.  An empty batch is not exhaustion."""

    @abstractmethod
    def run_unit(self, unit: UnitView, hooks: Hooks) -> Outcome:
        """Evaluate one unit from verified durable inputs.  Exceptions become failed outcomes."""

    @abstractmethod
    def validate(self, plan: Plan, records: Records) -> Report:
        """Check durable records, including the cursor and RNG state, against the plan.  Called at every
        resume and every validation; must be cheap enough for that (no unit re-evaluation)."""

    def recompute(self, plan: Plan, records: Records) -> Report:
        """Independent re-evaluation of every committed unit from its persisted inputs.  Called by
        validation only (never at resume), so it may be expensive.  The default has nothing to recompute."""
        return Report()

    def input_hashes(self) -> dict:
        """SHA-256 of external inputs and tools the run depends on (``{name: hex}``), recorded in the manifest
        and compared at every resume.  Independent of ``describe``; the default has none."""
        return {}


# ---------------------------------------------------------------------------
# Registry
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Registration:
    adapter_id: str
    adapter_version: str
    contract_version: str
    admission: str  # 'fixture' | 'research'
    factory: Callable[[], Adapter]
    checkpoint_schema: str
    source_files: tuple
    capabilities: tuple
    caps: dict | None = None

    @property
    def key(self):
        return (self.adapter_id, self.adapter_version, self.contract_version)


REGISTRY: dict = {}


def register(registration: Registration, registry=None):
    registry = REGISTRY if registry is None else registry
    r = registration
    if (not all(isinstance(v, str) and NAME.fullmatch(v) for v in r.key)
            or r.admission not in ('fixture', 'research') or not callable(r.factory)
            or not r.source_files or not r.capabilities):
        raise ValueError('incomplete adapter descriptor')
    if r.admission == 'fixture':
        if not isinstance(r.caps, dict) or not isinstance(r.caps.get('max_units'), int) \
                or not isinstance(r.caps.get('max_artifact_bytes'), int):
            raise ValueError('fixture adapters need hard max_units and max_artifact_bytes caps')
    elif r.caps is not None:
        raise ValueError('research adapters carry no fixture caps')
    if r.key in registry:
        raise ValueError(f'duplicate adapter registration {r.key}')
    registry[r.key] = r
    return r


def resolve(adapter_id, version=None, contract=None, registry=None) -> Registration:
    registry = REGISTRY if registry is None else registry
    contract = CONTRACT_VERSION if contract is None else contract
    matches = [r for k, r in registry.items()
               if k[0] == adapter_id and (version is None or k[1] == version) and k[2] == contract]
    if len(matches) != 1:
        raise RuntimeError(f'unknown or ambiguous adapter {adapter_id!r} version {version!r} contract {contract!r}')
    return matches[0]


def resolve_key(adapter_id, version, contract, registry=None) -> Registration:
    registry = REGISTRY if registry is None else registry
    try:
        return registry[(adapter_id, version, contract)]
    except (KeyError, TypeError):
        raise RuntimeError(f'unregistered adapter {adapter_id!r} {version!r} {contract!r}') from None


# ---------------------------------------------------------------------------
# Admission
# ---------------------------------------------------------------------------

ADMISSION_KEYS = ('decision_id', 'decision_sha256', 'evidence_id', 'evidence_sha256', 'artifact_sha256',
                  'identity_sha256')
# What a run is bound to: the decision and the identity it was compared with.  The three file hashes only
# describe the bytes seen in one session, so renewing a gate (new expiry, same decision and identity) is not
# a change of admission.
ADMISSION_BINDING = ('decision_id', 'identity_sha256')
EMPTY_ADMISSION = {key: None for key in ADMISSION_KEYS}


def same_admission(a, b) -> bool:
    """Two admission records carry the same decision ID and identity hash."""
    return (isinstance(a, dict) and isinstance(b, dict)
            and all(key in a and key in b and a[key] == b[key] for key in ADMISSION_BINDING))


@dataclass(frozen=True)
class Admission:
    errors: tuple
    decision_id: str | None = None
    evidence_id: str | None = None
    decision_sha256: str | None = None
    evidence_sha256: str | None = None
    artifact_sha256: str | None = None
    identity_sha256: str | None = None

    @property
    def admitted(self):
        return not self.errors

    @property
    def record(self) -> dict:
        """The admission that authorised a session: decision/evidence IDs, the hashes of the three gate
        files as read and the identity they were compared with.  All None for fixture kinds.  A run is
        bound only to ``ADMISSION_BINDING`` of it."""
        return {key: getattr(self, key) for key in ADMISSION_KEYS}


def source_hashes(registration: Registration) -> dict:
    return {rel: file_sha256(rel) for rel in sorted(registration.source_files)}


def gate_identity(registration: Registration, environment: dict) -> dict:
    """The requested identity, computed from files on disk now (never taken from evidence)."""
    def inventory(files):
        return digest(canonical({rel: file_sha256(rel) for rel in sorted(files)}).encode())
    return {'adapter_id': registration.adapter_id, 'adapter_version': registration.adapter_version,
            'contract_version': registration.contract_version,
            'checkpoint_schema': registration.checkpoint_schema,
            'runtime_sha256': inventory(RUNTIME_FILES),
            'adapter_sha256': inventory(registration.source_files),
            'tests_sha256': inventory(TEST_FILES),
            'dependencies_sha256': inventory(DEPENDENCY_FILES),
            'environment_sha256': digest(canonical(environment).encode()),
            'policy_sha256': digest(canonical(ADMISSION_POLICY).encode())}


def _plain_path(path: Path):
    if os.path.realpath(path) != os.path.abspath(path):
        raise ValueError(f'{path.name}: path passes through a symlink')


def _read_regular(path: Path) -> bytes:
    _plain_path(path)
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as exc:
        raise ValueError(f'{path.name}: unavailable ({exc.strerror or exc})') from None
    with os.fdopen(fd, 'rb') as f:
        info = os.fstat(f.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > MAX_GATE_FILE:
            raise ValueError(f'{path.name}: not a bounded regular file')
        return f.read(MAX_GATE_FILE + 1)


def admit(registration: Registration, environment: dict, now=None) -> Admission:
    """Admission decision for starting or resuming a run of ``registration``.

    Fixture kinds are admitted (their caps are enforced by the coordinator).  Research
    kinds need the independently supplied core decision and adapter evidence files; any
    missing, malformed, ambiguous, mismatched, expired or unbound input refuses.  The
    returned errors are operator-visible; there is no override.
    """
    if registration.admission == 'fixture':
        return Admission(())
    errors = []
    try:
        core_raw = _read_regular(GATE_DIR / 'core-decision.json')
        name = '@'.join(registration.key) + '.json'
        evidence_raw = _read_regular(GATE_DIR / 'evidence' / name)
        identity = gate_identity(registration, environment)
        core, evidence = strict_loads(core_raw), strict_loads(evidence_raw)
        artifact_id = evidence.get('artifact_id') if isinstance(evidence, dict) else None
        if not isinstance(artifact_id, str) or not NAME.fullmatch(artifact_id):
            raise ValueError('evidence artifact_id is missing or not a plain name')
        artifact_path = GATE_DIR / 'artifacts' / f'{artifact_id}.json'
        artifact_raw = _read_regular(artifact_path)
        strict_loads(artifact_raw)
        checksum = evidence.get('artifact_sha256')
        if digest(artifact_raw) != checksum:
            raise ValueError('test artifact checksum does not match the evidence record')
        errors.extend(adapter_gate.diagnose_evidence(
            identity=identity, mode='serial', capabilities=sorted(set(registration.capabilities) | set(RUNTIME_CAPABILITIES)),
            core_gate=core, evidence=evidence, artifact_path=artifact_path, now=now))
        if (_read_regular(artifact_path) != artifact_raw or _read_regular(GATE_DIR / 'core-decision.json') != core_raw
                or _read_regular(GATE_DIR / 'evidence' / name) != evidence_raw):
            raise ValueError('gate files changed while being read')
        if not errors:
            return Admission((), core['decision_id'], evidence['evidence_id'], digest(core_raw), digest(evidence_raw),
                             digest(artifact_raw), digest(canonical(identity).encode()))
    except (ValueError, TypeError, AttributeError, KeyError, OSError, RecursionError) as exc:
        errors.append(f'gate input: {exc}')
    return Admission(tuple(errors))


def _expired(document, now) -> bool:
    try:
        expiry = datetime.fromisoformat(document['expires_at'].replace('Z', '+00:00'))
        return expiry.utcoffset() is None or expiry <= now
    except (KeyError, TypeError, ValueError, AttributeError, OverflowError):
        return True


def _renewed(core, evidence, artifact_raw, record) -> bool:
    """The gate files differ from the bytes seen at admission but only by a renewal: the same decision ID,
    passing and unrevoked decision and evidence, the evidence's own identity hashing to the recorded
    identity hash, and the artifact matching the checksum the evidence names."""
    return (isinstance(core, dict) and isinstance(evidence, dict)
            and core.get('decision_id') == record.get('decision_id')
            and core.get('decision') == 'pass' and core.get('revoked') is False
            and evidence.get('status') == 'pass' and evidence.get('revoked') is False
            and evidence.get('artifact_sha256') == digest(artifact_raw)
            and isinstance(evidence.get('identity'), dict)
            and digest(canonical(evidence['identity']).encode()) == record.get('identity_sha256'))


def recheck_admission(registration: Registration, record: dict, now=None) -> list:
    """Cheap per-commit re-check that the session's admission still stands.

    Re-reads the three gate files and the loaded adapter sources and compares their bytes with the
    ``record`` taken at admission; also re-tests the expiry.  Changed bytes are accepted only as a
    renewal of the same decision and identity (see ``_renewed``).  It does not recompute the
    environment hash (slow).  Returns error strings; an empty list means unchanged.
    """
    if registration.admission == 'fixture':
        return [] if record == EMPTY_ADMISSION else ['fixture run carries gate fields']
    now = datetime.now(timezone.utc) if now is None else now
    errors = []
    try:
        check_loaded_sources()
        core_raw = _read_regular(GATE_DIR / 'core-decision.json')
        evidence_raw = _read_regular(GATE_DIR / 'evidence' / ('@'.join(registration.key) + '.json'))
        core, evidence = strict_loads(core_raw), strict_loads(evidence_raw)
        artifact_id = evidence.get('artifact_id')
        if not isinstance(artifact_id, str) or not NAME.fullmatch(artifact_id):
            raise ValueError('evidence artifact_id is missing or not a plain name')
        artifact_raw = _read_regular(GATE_DIR / 'artifacts' / f'{artifact_id}.json')
        current = {'decision_sha256': digest(core_raw), 'evidence_sha256': digest(evidence_raw),
                   'artifact_sha256': digest(artifact_raw)}
        changed = [key for key, value in current.items() if record.get(key) != value]
        if changed and not _renewed(core, evidence, artifact_raw, record):
            errors.extend(f'{key[:-7]} gate file changed since admission' for key in changed)
        if _expired(core, now) or _expired(evidence, now):
            errors.append('gate decision or evidence expired')
    except (ValueError, TypeError, AttributeError, KeyError, OSError, RecursionError, RuntimeError) as exc:
        errors.append(f'gate input: {exc}')
    return errors


# ---------------------------------------------------------------------------
# Counter fixture (dynamic producer with a persisted RNG stream; infrastructure tests only)
# ---------------------------------------------------------------------------

def _encode_rng(rng: random.Random):
    version, state, gauss = rng.getstate()
    return [version, list(state), gauss]


def _decode_rng(encoded) -> random.Random:
    version, state, gauss = encoded
    rng = random.Random()
    rng.setstate((version, tuple(state), gauss))
    return rng


class CounterFixture(Adapter):
    ADAPTER_ID = 'counter-fixture'
    _cfg: dict | None = None
    CAPS = {'max_units': 64, 'max_artifact_bytes': 1 << 20}
    KEYS = {'total_units', 'batch_size', 'seed', 'empty_every', 'unknown_total',
            'unresolved_indices', 'failed_indices', 'raise_indices'}

    def describe(self, config):
        if not isinstance(config, dict) or set(config) - self.KEYS or 'total_units' not in config:
            raise ValueError('invalid counter-fixture config')
        cfg = {'total_units': config['total_units'], 'batch_size': config.get('batch_size', 3),
               'seed': config.get('seed', 0), 'empty_every': config.get('empty_every', 0),
               'unknown_total': config.get('unknown_total', False),
               'unresolved_indices': sorted(config.get('unresolved_indices', [])),
               'failed_indices': sorted(config.get('failed_indices', [])),
               'raise_indices': sorted(config.get('raise_indices', []))}
        ints = ('total_units', 'batch_size', 'seed', 'empty_every')
        if (any(type(cfg[k]) is not int for k in ints) or not 0 <= cfg['total_units'] <= self.CAPS['max_units']
                or not 1 <= cfg['batch_size'] <= 10 or cfg['seed'] < 0 or cfg['empty_every'] < 0
                or type(cfg['unknown_total']) is not bool
                or any(not isinstance(cfg[k], list) or any(type(i) is not int for i in cfg[k])
                       for k in ('unresolved_indices', 'failed_indices', 'raise_indices'))):
            raise ValueError('invalid counter-fixture config values or cap exceeded')
        self._cfg = cfg
        return Plan(config=cfg, total=None if cfg['unknown_total'] else cfg['total_units'],
                    key_scheme='counter-fixture-key-1',
                    initial_cursor={'next': 0, 'calls': 0},
                    initial_rng=_encode_rng(random.Random(cfg['seed'])), allow_unresolved=True,
                    max_replay='one unit', rng_algorithm='python-random-mt19937',
                    versions={'fixture': 1})

    def _unit(self, index, draw):
        key = digest(canonical({'v': 'counter-fixture-unit-1', 'seed': self._cfg['seed'],
                                'index': index, 'draw': draw}).encode())
        return Unit(key, {'index': index, 'draw': draw})

    def produce(self, cursor, rng_state):
        if self._cfg is None:
            raise RuntimeError('adapter is not bound to a plan; call describe first')
        cfg, calls, nxt = self._cfg, cursor['calls'], cursor['next']
        after = {'next': nxt, 'calls': calls + 1}
        if nxt >= cfg['total_units']:
            return Batch((), after, rng_state, True)
        every = cfg['empty_every']
        if every and calls % every == every - 1:
            return Batch((), after, rng_state, False)  # empty, nonterminal
        rng = _decode_rng(rng_state)
        end = min(nxt + cfg['batch_size'], cfg['total_units'])
        units = tuple(self._unit(i, rng.getrandbits(32)) for i in range(nxt, end))
        return Batch(units, {'next': end, 'calls': calls + 1}, _encode_rng(rng), False)

    @staticmethod
    def _value(draw):
        return (draw * draw) % (2 ** 61 - 1)

    def run_unit(self, unit, hooks):
        index, draw = unit.payload['index'], unit.payload['draw']
        cfg = self._cfg
        if index in cfg['raise_indices']:
            raise RuntimeError(f'configured exception for unit {index}')
        result = {'index': index, 'draw': draw, 'value': self._value(draw)}
        artifacts = (ArtifactDraft('draw.txt', str(draw).encode()),)
        if index in cfg['failed_indices']:
            return Outcome('failed', {'index': index}, artifacts, 'configured failure')
        if index in cfg['unresolved_indices']:
            return Outcome('unresolved', result, artifacts, 'configured unresolved')
        return Outcome('done', result, artifacts)

    def validate(self, plan, records):
        errors, cfg = [], plan.config
        self._cfg = cfg
        rng = random.Random(cfg['seed'])
        count = len(records.units)
        for position, record in enumerate(records.units):
            if position >= cfg['total_units']:
                errors.append('more units than the frozen plan allows')
                break
            expected = self._unit(position, rng.getrandbits(32))
            if record['key'] != expected.key or record['payload'] != expected.payload:
                errors.append(f'unit {position} differs from the deterministic source')
            elif record['state'] in ('done', 'unresolved') and record['result'] != {
                    'index': position, 'draw': expected.payload['draw'],
                    'value': self._value(expected.payload['draw'])}:
                errors.append(f'unit {position} result differs from recomputation')
        if records.exhausted and count != cfg['total_units']:
            errors.append('source exhausted with the wrong number of units')
        # The persisted cursor and RNG must be the state after exactly `count` draws.
        replay = random.Random(cfg['seed'])
        for _ in range(min(count, cfg['total_units'])):
            replay.getrandbits(32)
        cursor = records.cursor
        if not (type(cursor) is dict and set(cursor) == {'next', 'calls'}
                and all(type(v) is int for v in cursor.values()) and cursor['next'] == count
                and cursor['calls'] >= -(-count // cfg['batch_size'])
                and (not records.exhausted or cursor['calls'] >= 1)
                and (records.produce_events is None or cursor['calls'] == records.produce_events)):
            errors.append('producer cursor differs from the committed units')
        if records.rng != _encode_rng(replay):
            errors.append('producer RNG state differs from the stream position of the committed units')
        return Report(tuple(errors))


# ---------------------------------------------------------------------------
# Pilot adapters (pilot.py wrapped; fixture variant is capped infrastructure only)
# ---------------------------------------------------------------------------

class PilotAdapter(Adapter):
    """Wraps ``pilot.py``.  Random graphs are generated by the producer, committed as
    canonical content-addressed input artifacts, and only then evaluated.  Seeds derive
    from the master seed and the canonical sample spec, so order never changes a sample.

    Deduplication: the unit key includes the sample ``source``, so a labelled graph that the plan holds
    twice (for example a random sample equal to an atlas graph) is two accounted units with identical
    results.  Aggregation must deduplicate on the result's ``graph_key`` (with ``setting_id``) or state the
    weighting; ``coverage.produced`` counts units, not distinct graphs."""

    ADAPTER_ID = 'pilot'
    CAPS: dict | None = None
    KEYS = {'master_seed', 'settings', 'atlas', 'random', 'max_witnesses', 'float_tolerance'}
    POLICIES = pilot.ATLAS_POLICIES + pilot.ATLAS_OPT_IN_POLICIES
    _cfg: dict | None = None
    _graphs_cache: list | None = None

    def _normalize(self, config):
        if not isinstance(config, dict) or set(config) - self.KEYS or not {'master_seed', 'settings'} <= set(config):
            raise ValueError('invalid pilot config keys')
        seed, witnesses = config['master_seed'], config.get('max_witnesses', pilot.DEFAULT_MAX_WITNESSES)
        tolerance = config.get('float_tolerance', pilot.FLOAT_TOLERANCE)
        if (type(seed) is not int or seed < 0 or type(witnesses) is not int or witnesses < 0
                or type(tolerance) is not float or tolerance != pilot.FLOAT_TOLERANCE):
            raise ValueError('invalid master_seed/max_witnesses or float_tolerance differs from pilot.FLOAT_TOLERANCE')
        raw_settings = config['settings']
        if not isinstance(raw_settings, list) or not raw_settings:
            raise ValueError('settings must be a nonempty list')
        settings = [pilot.normalize_setting(s) for s in raw_settings]
        if len({s['id'] for s in settings}) != len(settings):
            raise ValueError('duplicate settings')
        atlas, rnd = config.get('atlas'), config.get('random')
        if atlas is not None:
            if not isinstance(atlas, dict) or set(atlas) - {'min_n', 'max_n', 'policies', 'max_orientation_edges'}:
                raise ValueError('invalid atlas config')
            atlas = {'min_n': atlas.get('min_n', 2), 'max_n': atlas.get('max_n', 7),
                     'policies': list(atlas.get('policies', pilot.ATLAS_POLICIES)),
                     'max_orientation_edges': atlas.get('max_orientation_edges', pilot.DEFAULT_MAX_ORIENTATION_EDGES)}
            if (any(type(atlas[k]) is not int for k in ('min_n', 'max_n', 'max_orientation_edges'))
                    or not 2 <= atlas['min_n'] <= atlas['max_n'] <= 7 or not atlas['policies']
                    or any(p not in self.POLICIES for p in atlas['policies'])
                    or len(set(atlas['policies'])) != len(atlas['policies'])):
                raise ValueError('invalid atlas config values')
        if rnd is not None:
            if not isinstance(rnd, dict) or set(rnd) - {'count', 'n_min', 'n_max', 'start'} or 'count' not in rnd:
                raise ValueError('invalid random config')
            rnd = {'count': rnd['count'], 'n_min': rnd.get('n_min', 4), 'n_max': rnd.get('n_max', 18),
                   'start': rnd.get('start', 0)}
            if (any(type(v) is not int for v in rnd.values()) or rnd['count'] < 0 or rnd['start'] < 0
                    or not 2 <= rnd['n_min'] <= rnd['n_max']):
                raise ValueError('invalid random config values')
        if atlas is None and rnd is None:
            raise ValueError('config selects no graphs')
        return {'master_seed': seed, 'settings': settings, 'atlas': atlas, 'random': rnd,
                'max_witnesses': witnesses, 'float_tolerance': tolerance}

    def _check_caps(self, cfg, total):
        """Overridden by the capped fixture."""

    def describe(self, config):
        cfg = self._normalize(config)
        self._cfg = cfg
        self._graphs_cache = None
        total = len(self._graphs()) * len(cfg['settings'])
        self._check_caps(cfg, total)
        return Plan(config=cfg, total=total, key_scheme='fcg-pilot-adapter-unit-1',
                    initial_cursor={'pos': 0}, initial_rng=None, allow_unresolved=True,
                    max_replay='one unit (graph-setting pair)', rng_algorithm=None,
                    versions={'pilot_core': pilot.PILOT_CORE_VERSION, 'graph_encoding': pilot.GRAPH_ENCODING_VERSION,
                              'unit_key': pilot.UNIT_KEY_VERSION, 'seed': pilot.SEED_VERSION,
                              'result': pilot.RESULT_VERSION, 'generator': pilot.RANDOM_GENERATOR,
                              'float_tolerance': pilot.FLOAT_TOLERANCE})

    def _graphs(self):
        """Deterministic sequence of (encoding, source): atlas variants, then random samples."""
        if self._cfg is None:
            raise RuntimeError('adapter is not bound to a plan; call describe first')
        if self._graphs_cache is None:
            cfg, out = self._cfg, []
            if cfg['atlas'] is not None:
                a = cfg['atlas']
                for unit in pilot.iter_atlas_units(
                        cfg['settings'][:1], policies=tuple(a['policies']), min_n=a['min_n'], max_n=a['max_n'],
                        max_orientation_edges=a['max_orientation_edges']):
                    out.append((unit['graph'], unit['source']))
            if cfg['random'] is not None:
                r = cfg['random']
                for index in range(r['start'], r['start'] + r['count']):
                    spec = pilot.sample_spec(index, r['n_min'], r['n_max'])
                    enc, seed = pilot.random_digraph(spec, cfg['master_seed'])
                    out.append((enc, {'kind': 'random', 'spec': spec, 'seed': seed,
                                      'master_seed': cfg['master_seed']}))
            self._graphs_cache = out
        return self._graphs_cache

    def _units_for(self, position):
        enc, source = self._graphs()[position]
        graph_bytes = pilot.canonical_json(enc).encode('ascii')
        graph_key = digest(graph_bytes)
        for setting in self._cfg['settings']:
            key = digest(canonical({'v': 'fcg-pilot-adapter-unit-1', 'source': source,
                                    'graph_key': graph_key, 'setting_id': setting['id']}).encode())
            yield (Unit(key, {'setting': setting, 'source': source, 'graph_key': graph_key},
                        (ArtifactDraft('graph', graph_bytes),)),
                   pilot.unit_key(enc, setting))

    def produce(self, cursor, rng_state):
        pos = cursor['pos']
        count = len(self._graphs())
        if pos >= count:
            return Batch((), cursor, rng_state, True)
        units = tuple(unit for unit, _ in self._units_for(pos))
        return Batch(units, {'pos': pos + 1}, rng_state, False)

    def run_unit(self, unit, hooks):
        graph_bytes = unit.inputs['graph']
        if digest(graph_bytes) != unit.payload['graph_key']:
            raise RuntimeError('graph input does not match its recorded key')
        enc = strict_loads(graph_bytes)
        if pilot.canonical_json(enc).encode('ascii') != graph_bytes:
            raise RuntimeError('graph input is not canonically encoded')
        work = pilot.make_unit(enc, unit.payload['setting'], unit.payload['source'])
        result = pilot.evaluate_unit(work, max_witnesses=self._cfg['max_witnesses'])
        category = 'unresolved' if result['counts']['comparisons_unresolved'] else 'done'
        return Outcome(category, result)

    def _expected_units(self):
        for position in range(len(self._graphs())):
            yield from self._units_for(position)

    def validate(self, plan, records):
        self._cfg, self._graphs_cache = plan.config, None
        errors, notes = [], {'theorem_violations': 0, 'unresolved_units': 0}
        settings, graphs = len(self._cfg['settings']), len(self._graphs())
        count = len(records.units)
        if count > graphs * settings:
            errors.append('more units than the frozen plan allows')
        # A batch commits one whole graph, so the persisted cursor is exactly the graph count so far.
        cursor = records.cursor
        if not (type(cursor) is dict and set(cursor) == {'pos'} and type(cursor['pos']) is int
                and count % settings == 0 and cursor['pos'] == count // settings):
            errors.append('producer cursor differs from the committed units')
        if records.rng is not None:
            errors.append('pilot producer carries no RNG state')
        for position, (record, (unit, pilot_key)) in enumerate(zip(records.units, self._expected_units())):
            if len(errors) >= MAX_REPORTED_ERRORS:
                errors.append('further errors omitted')
                break
            graph_ref = {i['name']: i['sha256'] for i in record['inputs']}
            if record['key'] != unit.key or record['payload'] != unit.payload \
                    or graph_ref != {'graph': unit.payload['graph_key']}:
                errors.append(f'unit {position} differs from the deterministic source')
                continue
            if record['state'] in ('done', 'unresolved'):
                result = record['result']
                counts = result.get('counts', {}) if isinstance(result, dict) else {}
                if (result.get('key') != pilot_key or result.get('graph_key') != unit.payload['graph_key']
                        or result.get('setting_id') != unit.payload['setting']['id']
                        or counts.get('comparisons') != counts.get('missing_arcs', -1) * (result.get('n', 0) - 1)
                        or result.get('witness_cap') != plan.config['max_witnesses']
                        or result.get('float_tolerance') not in (None, pilot.FLOAT_TOLERANCE)
                        or (record['state'] == 'unresolved') != bool(counts.get('comparisons_unresolved'))):
                    errors.append(f'unit {position} result inconsistent with its input or counts')
                else:
                    notes['theorem_violations'] += bool(result.get('theorem_violation'))
                    notes['unresolved_units'] += record['state'] == 'unresolved'
        if records.exhausted and count != graphs * settings:
            errors.append('source exhausted with the wrong number of units')
        return Report(tuple(errors), notes)

    def recompute(self, plan, records):
        """Re-evaluate every done/unresolved unit from its persisted graph input with the pure evaluator and
        compare canonical result bytes and their SHA-256 with the committed result and result artifact.
        Cost is one full evaluation per unit (about the original run time); there is no sampling mode."""
        self._cfg, self._graphs_cache = plan.config, None
        if records.read_input is None:
            return Report(('no input reader: persisted graphs cannot be re-read',))
        errors, evaluated = [], 0
        for position, record in enumerate(records.units):
            if len(errors) >= MAX_REPORTED_ERRORS:
                errors.append('further errors omitted')
                break
            if record['state'] not in ('done', 'unresolved'):
                continue
            try:
                ref = next(i for i in record['inputs'] if i['name'] == 'graph')
                graph_bytes = records.read_input(ref)
                if digest(graph_bytes) != record['payload']['graph_key']:
                    raise ValueError('persisted graph does not match the unit key')
                enc = strict_loads(graph_bytes)
                if pilot.canonical_json(enc).encode('ascii') != graph_bytes:
                    raise ValueError('persisted graph is not canonically encoded')
                fresh = pilot.evaluate_unit(pilot.make_unit(enc, record['payload']['setting'], record['payload']['source']),
                                            max_witnesses=plan.config['max_witnesses'])
                text = canonical(fresh).encode()
                category = 'unresolved' if fresh['counts']['comparisons_unresolved'] else 'done'
            except Exception as exc:
                errors.append(f'unit {position} could not be re-evaluated: {type(exc).__name__}: {exc}')
                continue
            artifact = next((a for a in record['artifacts'] if a['name'] == 'result.json'), None)
            if (text != canonical(record['result']).encode() or artifact is None
                    or artifact['sha256'] != digest(text) or artifact['size'] != len(text)):
                errors.append(f'unit {position} result differs from independent re-evaluation')
            elif category != record['state']:
                errors.append(f'unit {position} outcome category differs from independent re-evaluation')
            else:
                evaluated += 1
        return Report(tuple(errors), {'recompute_mode': 'full', 'units_reevaluated': evaluated})


class PilotFixture(PilotAdapter):
    """Capped infrastructure variant: tiny atlas range and a few seeded digraphs."""

    ADAPTER_ID = 'pilot-fixture'
    CAPS = {'max_units': 100, 'max_artifact_bytes': 1 << 20, 'max_atlas_n': 3, 'max_random_count': 5,
            'max_random_n': 5, 'max_settings': 4, 'max_witnesses': 10}
    POLICIES = pilot.ATLAS_POLICIES

    def _check_caps(self, cfg, total):
        c, a, r = self.CAPS, cfg['atlas'], cfg['random']
        if (total > c['max_units'] or len(cfg['settings']) > c['max_settings'] or cfg['max_witnesses'] > c['max_witnesses']
                or (a is not None and a['max_n'] > c['max_atlas_n'])
                or (r is not None and (r['count'] > c['max_random_count'] or r['n_max'] > c['max_random_n']))):
            raise ValueError('pilot-fixture hard size cap exceeded')


# ---------------------------------------------------------------------------
# Enumeration adapter (S4.1-S4.4): nauty shards under one setting per unit
# ---------------------------------------------------------------------------

class EnumerationAdapter(Adapter):
    """Exhaustive evaluation of a graph class through deterministic nauty shards.

    A unit is one shard ``(class, n, res/mod)`` under ONE setting; its persisted input is the shard
    specification in the unit payload (class, order, ``res``/``mod``, tool hashes, expected count when known)
    and its result an aggregate (rank tallies or expressivity classification, witnesses, coverage).  There
    is no per-graph artifact.  The producer commits the units of one shard (all settings) per batch; the
    cursor is the number of shards produced and there is no RNG.  Isomorphism classes are enumerated once by
    nauty, so there is nothing to deduplicate within a class; the three classes overlap (connected graphs are
    among all graphs) and are different runs.  ``validate`` recomputes every unit by regenerating its shard
    with nauty; per-``(class, n, setting)`` graph counts are checked against the known OEIS totals once every
    shard of that order is committed.  Theorem violations and a violated linear control fail the unit loudly.
    """

    ADAPTER_ID = 'enumeration'
    CAPS: dict | None = None
    _cfg: dict | None = None
    _tool: dict | None = None

    def _check_caps(self, cfg, total):
        """Overridden by the capped fixture."""

    def input_hashes(self):
        ident = nauty.tool_identity()
        return {'nauty-geng': ident['geng_sha256'], 'nauty-directg': ident['directg_sha256']}

    def describe(self, config):
        cfg = enumeration.normalize_config(config)
        tool = nauty.tool_identity()
        self._cfg, self._tool = cfg, tool
        total = len(enumeration.shard_groups(cfg)) * len(cfg['settings'])
        self._check_caps(cfg, total)
        return Plan(config=cfg, total=total, key_scheme=enumeration.UNIT_KEY_VERSION,
                    initial_cursor={'pos': 0}, initial_rng=None, allow_unresolved=True,
                    max_replay='one unit (one shard under one setting)', rng_algorithm=None,
                    versions={'enumeration': enumeration.ENUM_VERSION, 'unit_key': enumeration.UNIT_KEY_VERSION,
                              'rank_result': enumeration.RANK_RESULT_VERSION,
                              'expressivity_result': enumeration.EXPR_RESULT_VERSION, 'nauty': tool,
                              'known_counts': {k: {str(n): c for n, c in v.items()}
                                               for k, v in nauty.KNOWN_COUNTS.items()},
                              'float_tolerance': pilot.FLOAT_TOLERANCE, 'pilot_core': pilot.PILOT_CORE_VERSION,
                              'lp': 'scipy HiGHS via certificates.discover with exact rational checkers'})

    def _groups(self):
        if self._cfg is None:
            raise RuntimeError('adapter is not bound to a plan; call describe first')
        return enumeration.shard_groups(self._cfg)

    def _units_for(self, position):
        n, res, mod = self._groups()[position]
        for setting in self._cfg['settings']:
            payload = enumeration.unit_payload(self._cfg, self._tool, n, res, mod, setting)
            yield Unit(enumeration.unit_key(payload), payload)

    def produce(self, cursor, rng_state):
        pos = cursor['pos']
        if pos >= len(self._groups()):
            return Batch((), cursor, rng_state, True)
        return Batch(tuple(self._units_for(pos)), {'pos': pos + 1}, rng_state, False)

    def run_unit(self, unit, hooks):
        result = enumeration.evaluate_shard(unit.payload, max_witnesses=self._cfg['max_witnesses'])
        reason = enumeration.violation_reason(result)
        if reason is not None:
            return Outcome('failed', result, (), reason)
        return Outcome('unresolved' if enumeration.unresolved_count(result) else 'done', result)

    def _expected(self):
        return enumeration.iter_units(self._cfg, self._tool)

    def _check_result(self, payload, result):
        """Structural and arithmetic consistency of one committed result against its payload."""
        problems = []
        cfg = self._cfg
        version = enumeration.RANK_RESULT_VERSION if payload['mode'] == 'rank' else enumeration.EXPR_RESULT_VERSION
        cov, counts = result.get('coverage'), result.get('counts')
        if (not isinstance(cov, dict) or not isinstance(counts, dict) or result.get('result_version') != version
                or result.get('key') != enumeration.unit_key(payload) or result.get('mode') != payload['mode']
                or result.get('class') != payload['class'] or result.get('n') != payload['n']
                or result.get('shard') != {'res': payload['res'], 'mod': payload['mod']}
                or result.get('setting_id') != payload['setting']['id']):
            return ['result identity differs from its unit']
        if (cov.get('generated') != cov.get('processed') or cov.get('processed') != counts.get('graphs')
                or cov.get('expected') != payload['expected_count']
                or (payload['expected_count'] is not None and cov.get('processed') != payload['expected_count'])):
            problems.append('coverage: generated, processed and expected graph counts disagree')
        if result.get('witness_cap') != cfg['max_witnesses']:
            problems.append('witness cap differs from the plan')
        if payload['mode'] == 'rank':
            directed = payload['class'] == 'digraphs'
            diagnostics = result.get('diagnostics', {})
            if (set(diagnostics) != set(pilot.DIAGNOSTICS)
                    or any(sum(t.values()) != counts.get('comparisons') for t in diagnostics.values())
                    or counts.get('gainer_events') != counts.get('absent_pairs', 0) * (1 if directed else 2)
                    or counts.get('comparisons') != counts.get('gainer_events', 0) * (payload['n'] - 1)):
                problems.append('rank tallies are inconsistent with the comparison counts')
            if result.get('theorem_violation') or result.get('theorem_check', {}).get('status') == 'VIOLATION':
                problems.append('a theorem violation is recorded in a unit that did not fail')
        else:
            classes = result.get('classes', {})
            if set(classes) != set(enumeration.LP_CLASSES) or any(
                    sum(c.values()) != counts.get('graphs') for c in classes.values()):
                problems.append('classification counts do not add up to the graph count')
            elif result.get('linear_control') != (payload['setting']['quantifier'] == enumeration.LINEAR_CONTROL):
                problems.append('linear-control flag differs from the setting')
            elif result['linear_control'] and any(c['separated'] for c in classes.values()):
                problems.append('linear control has certified separations')
            elif classes['nonnegative']['separated'] < classes['free']['separated']:
                problems.append('free-sign separations exceed nonnegative separations')
        return problems

    def validate(self, plan, records):
        self._cfg, self._tool = plan.config, plan.versions['nauty']
        errors, notes = [], {'theorem_violations': 0, 'unresolved_units': 0, 'graphs_by_n': {}}
        settings, groups = len(self._cfg['settings']), len(self._groups())
        count = len(records.units)
        if count > groups * settings:
            errors.append('more units than the frozen plan allows')
        cursor = records.cursor
        if not (type(cursor) is dict and set(cursor) == {'pos'} and type(cursor['pos']) is int
                and count % settings == 0 and cursor['pos'] == count // settings):
            errors.append('producer cursor differs from the committed units')
        if records.rng is not None:
            errors.append('enumeration producer carries no RNG state')
        sums: dict = {}
        for position, (record, payload) in enumerate(zip(records.units, self._expected())):
            if len(errors) >= MAX_REPORTED_ERRORS:
                errors.append('further errors omitted')
                break
            if record['key'] != enumeration.unit_key(payload) or record['payload'] != payload or record['inputs']:
                errors.append(f'unit {position} differs from the deterministic source')
                continue
            result = record['result']
            if record['state'] == 'failed' and isinstance(result, dict) and result.get('theorem_violation'):
                notes['theorem_violations'] += 1
            if record['state'] not in ('done', 'unresolved') or not isinstance(result, dict):
                continue
            problems = self._check_result(payload, result)
            if problems:
                errors.extend(f'unit {position}: {p}' for p in problems)
                continue
            unresolved = enumeration.unresolved_count(result)
            if (record['state'] == 'unresolved') != bool(unresolved):
                errors.append(f'unit {position}: outcome category differs from its unresolved count')
            notes['unresolved_units'] += record['state'] == 'unresolved'
            seen = sums.setdefault((payload['n'], payload['setting']['id']),
                                   {'shards': 0, 'mod': payload['mod'], 'graphs': 0, 'total': payload['class_total']})
            seen['shards'] += 1
            seen['graphs'] += result['counts']['graphs']
        for (n, setting_id), seen in sorted(sums.items()):
            notes['graphs_by_n'].setdefault(str(n), seen['graphs'] if seen['shards'] == seen['mod'] else None)
            if seen['shards'] == seen['mod'] and seen['total'] is not None and seen['graphs'] != seen['total']:
                errors.append(f'n={n} {setting_id}: {seen["graphs"]} graphs over all shards, known class size '
                              f'{seen["total"]}')
        if records.exhausted and count != groups * settings:
            errors.append('source exhausted with the wrong number of units')
        return Report(tuple(errors), notes)

    def recompute(self, plan, records):
        """Regenerate every committed shard with nauty, re-evaluate it, compare canonical result bytes, and
        re-verify every stored witness with code that shares no BFS or scorer with the evaluator."""
        self._cfg, self._tool = plan.config, plan.versions['nauty']
        errors, evaluated, witnesses = [], 0, 0
        for position, record in enumerate(records.units):
            if len(errors) >= MAX_REPORTED_ERRORS:
                errors.append('further errors omitted')
                break
            result = record['result']
            if record['state'] not in ('done', 'unresolved') and not (
                    record['state'] == 'failed' and isinstance(result, dict) and result.get('result_version')):
                continue
            payload = record['payload']
            try:
                fresh = enumeration.evaluate_shard(payload, max_witnesses=plan.config['max_witnesses'])
                text = canonical(fresh).encode()
                category = ('failed' if enumeration.violation_reason(fresh) is not None else
                            'unresolved' if enumeration.unresolved_count(fresh) else 'done')
            except Exception as exc:
                errors.append(f'unit {position} could not be re-evaluated: {type(exc).__name__}: {exc}')
                continue
            artifact = next((a for a in record['artifacts'] if a['name'] == 'result.json'), None)
            if (text != canonical(result).encode() or artifact is None
                    or artifact['sha256'] != digest(text) or artifact['size'] != len(text)):
                errors.append(f'unit {position} result differs from independent re-evaluation')
                continue
            if category != record['state']:
                errors.append(f'unit {position} outcome category differs from independent re-evaluation')
                continue
            bad = []
            if result['mode'] == 'rank':
                for name in enumeration.WITNESS_DIAGNOSTICS:
                    found = list(result['witnesses'][name])
                    if result['minimum_witnesses'][name] is not None:
                        found.append(result['minimum_witnesses'][name])
                    for w in found:
                        witnesses += 1
                        bad += enumeration.verify_rank_witness(w, result['class'], payload['setting'], name)
            else:
                for w in result['smallest_witness'].values():
                    if w is not None:
                        witnesses += 1
                        bad += enumeration.verify_expressivity_witness(w, payload['setting'])
            if bad:
                errors.append(f'unit {position} witness verification failed: {bad[0]}')
            else:
                evaluated += 1
        return Report(tuple(errors), {'recompute_mode': 'full', 'units_reevaluated': evaluated,
                                      'witnesses_verified': witnesses})


class EnumerationFixture(EnumerationAdapter):
    """Capped infrastructure variant: tiny classes, few settings and shards."""

    ADAPTER_ID = 'enumeration-fixture'
    CAPS = {'max_units': 100, 'max_artifact_bytes': 1 << 20, 'max_n': 5, 'max_settings': 4, 'max_shards': 4,
            'max_witnesses': 10}

    def _check_caps(self, cfg, total):
        c = self.CAPS
        if (total > c['max_units'] or len(cfg['settings']) > c['max_settings'] or cfg['n_max'] > c['max_n']
                or any(m > c['max_shards'] for m in cfg['shards'].values())
                or cfg['max_witnesses'] > c['max_witnesses']):
            raise ValueError('enumeration-fixture hard size cap exceeded')


# ---------------------------------------------------------------------------
# Sampling adapter (S4.5): seeded random graph batches under one setting per unit
# ---------------------------------------------------------------------------

class SamplingAdapter(Adapter):
    """Seeded ER / Barabasi-Albert / SBM / geometric samples with documented directed policies.

    The producer generates one *batch* (consecutive replicates of one variant), commits it as ONE canonical
    input artifact ``batch`` (every sample's spec, seed and graph) and, in the same transaction, the batch's
    units (one per setting).  A unit evaluates every graph of its batch under one setting with the pilot
    evaluator (directed samples) or the undirected edge-addition evaluator, keeping per-graph results (the unit
    of replication is the graph).  Seeds derive from the master seed and the canonical spec, so order and
    resumption cannot change a sample; the cursor is the number of batches produced and there is no RNG state.
    Deduplication: replicates are independent draws and each is an accounted sample even when two draws give
    the same labelled graph (small ``n``, extreme density); aggregate on ``graph_key`` per setting or state the
    weighting.  Theorem violations fail the unit loudly.
    """

    ADAPTER_ID = 'sampling'
    CAPS: dict | None = None
    _cfg: dict | None = None
    _batches: list | None = None

    def _check_caps(self, cfg, total):
        """Overridden by the capped fixture."""

    def describe(self, config):
        cfg = sampling.normalize_config(config)
        self._cfg, self._batches = cfg, list(sampling.iter_batches(cfg))
        total = len(self._batches) * len(cfg['settings'])
        self._check_caps(cfg, total)
        return Plan(config=cfg, total=total, key_scheme=sampling.UNIT_KEY_VERSION, initial_cursor={'pos': 0},
                    initial_rng=None, allow_unresolved=True,
                    max_replay=f'one unit (a batch of up to {cfg["batch_size"]} graphs under one setting)',
                    rng_algorithm='python-random per-sample derived seeds (no continued stream)',
                    versions={'sampling': sampling.SAMPLING_VERSION, 'generator': sampling.GENERATOR,
                              'result': sampling.RESULT_VERSION, 'graph_encoding': pilot.GRAPH_ENCODING_VERSION,
                              'seed': pilot.SEED_VERSION, 'pilot_core': pilot.PILOT_CORE_VERSION,
                              'float_tolerance': pilot.FLOAT_TOLERANCE})

    def _batch_bytes(self, position):
        if self._cfg is None:
            raise RuntimeError('adapter is not bound to a plan; call describe first')
        return sampling.build_batch(self._batches[position], self._cfg['master_seed'])

    def _unit(self, position, data, setting):
        batch_key = digest(data)
        payload = {'setting': setting, 'batch_index': position, 'batch_key': batch_key,
                   'graphs': len(self._batches[position])}
        key = digest(canonical({'v': sampling.UNIT_KEY_VERSION, 'batch_key': batch_key,
                                'setting_id': setting['id']}).encode())
        return key, payload

    def produce(self, cursor, rng_state):
        pos = cursor['pos']
        if self._batches is None:
            raise RuntimeError('adapter is not bound to a plan; call describe first')
        if pos >= len(self._batches):
            return Batch((), cursor, rng_state, True)
        data = self._batch_bytes(pos)
        units = tuple(Unit(key, payload, (ArtifactDraft('batch', data),))
                      for key, payload in (self._unit(pos, data, s) for s in self._cfg['settings']))
        return Batch(units, {'pos': pos + 1}, rng_state, False)

    def _evaluate(self, data, payload):
        if digest(data) != payload['batch_key']:
            raise RuntimeError('batch input does not match its recorded key')
        batch = sampling.batch_payload(data)
        return sampling.evaluate_batch(batch, payload['setting'], max_witnesses=self._cfg['max_witnesses'])

    def run_unit(self, unit, hooks):
        result = self._evaluate(unit.inputs['batch'], unit.payload)
        reason = sampling.violation_reason(result)
        if reason is not None:
            return Outcome('failed', result, (), reason)
        return Outcome('unresolved' if result['unresolved_total'] else 'done', result)

    def validate(self, plan, records):
        self._cfg, self._batches = plan.config, list(sampling.iter_batches(plan.config))
        errors, notes = [], {'theorem_violations': 0, 'unresolved_units': 0, 'graphs': 0}
        settings = self._cfg['settings']
        count = len(records.units)
        if count > len(self._batches) * len(settings):
            errors.append('more units than the frozen plan allows')
        cursor = records.cursor
        if not (type(cursor) is dict and set(cursor) == {'pos'} and type(cursor['pos']) is int
                and count % len(settings) == 0 and cursor['pos'] == count // len(settings)):
            errors.append('producer cursor differs from the committed units')
        if records.rng is not None:
            errors.append('sampling producer carries no RNG state')
        data = None
        for position, record in enumerate(records.units):
            if len(errors) >= MAX_REPORTED_ERRORS:
                errors.append('further errors omitted')
                break
            batch_pos, s = divmod(position, len(settings))
            if s == 0:
                data = self._batch_bytes(batch_pos)  # regenerated from the specs, never read from disk
            key, payload = self._unit(batch_pos, data, settings[s])
            refs = {i['name']: i['sha256'] for i in record['inputs']}
            if record['key'] != key or record['payload'] != payload or refs != {'batch': payload['batch_key']}:
                errors.append(f'unit {position} differs from the deterministic source')
                continue
            result = record['result']
            if record['state'] == 'failed' and isinstance(result, dict) and result.get('theorem_violations'):
                notes['theorem_violations'] += 1
            if record['state'] not in ('done', 'unresolved') or not isinstance(result, dict):
                continue
            if (result.get('result_version') != sampling.RESULT_VERSION or result.get('setting_id') != payload['setting']['id']
                    or result.get('graphs') != payload['graphs'] or len(result.get('graph_results', ())) != payload['graphs']
                    or result.get('witness_cap') != self._cfg['max_witnesses']
                    or result.get('theorem_violations')
                    or (record['state'] == 'unresolved') != bool(result.get('unresolved_total'))):
                errors.append(f'unit {position} result inconsistent with its input or counts')
                continue
            notes['unresolved_units'] += record['state'] == 'unresolved'
            if s == 0:
                notes['graphs'] += payload['graphs']
        if records.exhausted and count != len(self._batches) * len(settings):
            errors.append('source exhausted with the wrong number of units')
        return Report(tuple(errors), notes)

    def recompute(self, plan, records):
        """Re-read every persisted batch, check it equals the batch regenerated from its specs, re-evaluate
        every unit and compare canonical result bytes and the result artifact checksum."""
        self._cfg, self._batches = plan.config, list(sampling.iter_batches(plan.config))
        if records.read_input is None:
            return Report(('no input reader: persisted batches cannot be re-read',))
        errors, evaluated, checked = [], 0, {}
        for position, record in enumerate(records.units):
            if len(errors) >= MAX_REPORTED_ERRORS:
                errors.append('further errors omitted')
                break
            result = record['result']
            if record['state'] not in ('done', 'unresolved') and not (
                    record['state'] == 'failed' and isinstance(result, dict) and result.get('result_version')):
                continue
            try:
                ref = next(i for i in record['inputs'] if i['name'] == 'batch')
                data = records.read_input(ref)
                batch_pos = record['payload']['batch_index']
                if batch_pos not in checked:
                    checked[batch_pos] = data == self._batch_bytes(batch_pos)
                if not checked[batch_pos]:
                    raise ValueError('persisted batch differs from the batch regenerated from its specs')
                fresh = self._evaluate(data, record['payload'])
                text = canonical(fresh).encode()
                category = ('failed' if sampling.violation_reason(fresh) is not None else
                            'unresolved' if fresh['unresolved_total'] else 'done')
            except Exception as exc:
                errors.append(f'unit {position} could not be re-evaluated: {type(exc).__name__}: {exc}')
                continue
            artifact = next((a for a in record['artifacts'] if a['name'] == 'result.json'), None)
            if (text != canonical(result).encode() or artifact is None
                    or artifact['sha256'] != digest(text) or artifact['size'] != len(text)):
                errors.append(f'unit {position} result differs from independent re-evaluation')
            elif category != record['state']:
                errors.append(f'unit {position} outcome category differs from independent re-evaluation')
            else:
                evaluated += 1
        return Report(tuple(errors), {'recompute_mode': 'full', 'units_reevaluated': evaluated,
                                      'batches_regenerated': len(checked)})


class SamplingFixture(SamplingAdapter):
    """Capped infrastructure variant: a handful of tiny graphs and settings."""

    ADAPTER_ID = 'sampling-fixture'
    CAPS = {'max_units': 100, 'max_artifact_bytes': 1 << 20, 'max_graphs': 20, 'max_n': 12, 'max_settings': 4,
            'max_witnesses': 5}

    def _check_caps(self, cfg, total):
        c = self.CAPS
        graphs = sampling.count_specs(cfg)
        if (total > c['max_units'] or graphs > c['max_graphs'] or len(cfg['settings']) > c['max_settings']
                or max(n for d in cfg['designs'] for n in d['n']) > c['max_n']
                or cfg['max_witnesses'] > c['max_witnesses']):
            raise ValueError('sampling-fixture hard size cap exceeded')


_PILOT_FILES = ('src/fuzzy_closeness/adapters.py', 'src/fuzzy_closeness/pilot.py',
                'src/fuzzy_closeness/scores.py', 'src/fuzzy_closeness/diagnostics.py',
                'src/fuzzy_closeness/certificates.py', 'src/fuzzy_closeness/adapter_gate.py')
_ENUMERATION_FILES = _PILOT_FILES + ('src/fuzzy_closeness/nauty.py', 'src/fuzzy_closeness/enumeration.py')
_SAMPLING_FILES = _ENUMERATION_FILES + ('src/fuzzy_closeness/sampling.py',)

register(Registration('counter-fixture', '1', CONTRACT_VERSION, 'fixture', CounterFixture, 'counter-fixture-ckpt-1',
                      ('src/fuzzy_closeness/adapters.py',), ('dynamic-producer', 'transactional-results'),
                      CounterFixture.CAPS))
register(Registration('pilot-fixture', '1', CONTRACT_VERSION, 'fixture', PilotFixture, 'pilot-ckpt-1',
                      _PILOT_FILES, ('dynamic-producer', 'durable-inputs', 'transactional-results'),
                      PilotFixture.CAPS))
register(Registration('pilot', '1', CONTRACT_VERSION, 'research', PilotAdapter, 'pilot-ckpt-1',
                      _PILOT_FILES, ('dynamic-producer', 'durable-inputs', 'transactional-results')))
register(Registration('enumeration-fixture', '1', CONTRACT_VERSION, 'fixture', EnumerationFixture, 'enumeration-ckpt-1',
                      _ENUMERATION_FILES, ('dynamic-producer', 'transactional-results'), EnumerationFixture.CAPS))
register(Registration('enumeration', '1', CONTRACT_VERSION, 'research', EnumerationAdapter, 'enumeration-ckpt-1',
                      _ENUMERATION_FILES, ('dynamic-producer', 'transactional-results')))
register(Registration('sampling-fixture', '1', CONTRACT_VERSION, 'fixture', SamplingFixture, 'sampling-ckpt-1',
                      _SAMPLING_FILES, ('dynamic-producer', 'durable-inputs', 'transactional-results'),
                      SamplingFixture.CAPS))
register(Registration('sampling', '1', CONTRACT_VERSION, 'research', SamplingAdapter, 'sampling-ckpt-1',
                      _SAMPLING_FILES, ('dynamic-producer', 'durable-inputs', 'transactional-results')))


def _public_factory():
    from .public_adapter import PublicAdapter
    return PublicAdapter()


def _public_fixture_factory():
    from .public_adapter import PublicFixture
    return PublicFixture()


_PUBLIC_FILES = ('src/fuzzy_closeness/adapters.py', 'src/fuzzy_closeness/pilot.py', 'src/fuzzy_closeness/scores.py',
                 'src/fuzzy_closeness/diagnostics.py', 'src/fuzzy_closeness/certificates.py',
                 'src/fuzzy_closeness/adapter_gate.py', 'src/fuzzy_closeness/public_graphs.py',
                 'src/fuzzy_closeness/public_adapter.py')
register(Registration('public-fixture', '1', CONTRACT_VERSION, 'fixture', _public_fixture_factory,
                      'public-graphs-ckpt-1', _PUBLIC_FILES,
                      ('dynamic-producer', 'durable-inputs', 'transactional-results'),
                      {'max_units': 200, 'max_artifact_bytes': 1 << 20, 'max_graphs': 4, 'max_nodes': 64,
                       'max_settings': 6}))
register(Registration('public-graphs', '1', CONTRACT_VERSION, 'research', _public_factory,
                      'public-graphs-ckpt-1', _PUBLIC_FILES,
                      ('dynamic-producer', 'durable-inputs', 'transactional-results')))

LOADED_HASHES = {rel: file_sha256(rel) for rel in sorted({f for r in REGISTRY.values() for f in r.source_files}
                                                     | set(RUNTIME_FILES))}


def check_loaded_sources():
    """Reject adapter source that changed on disk after this process imported it."""
    for rel, loaded in LOADED_HASHES.items():
        if file_sha256(rel) != loaded:
            raise RuntimeError(f'loaded adapter source {rel} changed on disk; restart the process')
