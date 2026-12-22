"""Diagnostic checks for proposed adapter evidence, not an execution gate.

No result from this module authorizes a research run. Its inputs must be supplied
by a future independent coordinator; it cannot authenticate those inputs.
"""

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re


CASES = frozenset({
    'admission', 'baseline-restart', 'publication-commit', 'dynamic-producer',
    'rng-concurrency', 'input-identity-schema', 'lifecycle-monitoring',
    'ownership-io', 'validation-restoration',
})
IDENTITY_FIELDS = frozenset({
    'adapter_id', 'adapter_version', 'contract_version', 'checkpoint_schema',
    'runtime_sha256', 'adapter_sha256', 'tests_sha256', 'dependencies_sha256',
    'environment_sha256', 'policy_sha256',
})
_HASH = re.compile(r'[0-9a-f]{64}\Z')


def _text(value):
    return isinstance(value, str) and bool(value.strip())


def _strings(value):
    return (isinstance(value, list) and bool(value)
            and all(_text(item) for item in value) and len(set(value)) == len(value))


def _identity(value, label, errors):
    if not isinstance(value, dict) or set(value) != IDENTITY_FIELDS:
        errors.append(f'{label}: missing or unexpected identity fields')
        return False
    for key, item in value.items():
        if not _text(item) or (key.endswith('_sha256') and not _HASH.fullmatch(item)):
            errors.append(f'{label}: invalid {key}')
    return True


def _expiry(record, label, now, errors):
    try:
        value = record['expires_at']
        if not isinstance(value, str):
            raise ValueError
        expiry = datetime.fromisoformat(value.replace('Z', '+00:00'))
        if expiry.utcoffset() is None or expiry <= now:
            raise ValueError
    except (KeyError, TypeError, ValueError, OverflowError):
        errors.append(f'{label}: missing, invalid or expired expiry')


def diagnose_evidence(*, identity, mode, capabilities, core_gate, evidence,
                      artifact_path, now=None):
    """Return diagnostic strings only; an empty tuple is not an approval.

    Evidence is a proposed version-1 dictionary; see r-adapter-gate-notes.md.
    Hashes and identities are comparisons of caller-provided claims, not proof
    of provenance, inventory completeness, or execution. Never import adapters.
    """
    errors = []
    now = datetime.now(timezone.utc) if now is None else now
    if not isinstance(now, datetime) or now.utcoffset() is None:
        return ('clock: timezone-aware datetime required',)
    identity_valid = _identity(identity, 'requested identity', errors)
    if not _text(mode):
        errors.append('requested mode: nonempty string required')
    if not _strings(capabilities):
        errors.append('requested capabilities: nonempty unique string list required')

    if not isinstance(core_gate, dict):
        errors.append('core gate: missing or malformed')
    else:
        if core_gate.get('schema_version') != 1 or type(core_gate.get('schema_version')) is not int:
            errors.append('core gate: unsupported schema')
        if core_gate.get('decision') != 'pass' or core_gate.get('revoked') is not False:
            errors.append('core gate: not passing or revocation unknown')
        if not _text(core_gate.get('decision_id')) or not _text(core_gate.get('authority')):
            errors.append('core gate: missing independent decision reference')
        _expiry(core_gate, 'core gate', now, errors)
        if identity_valid and (core_gate.get('runtime_sha256') != identity['runtime_sha256']
                               or core_gate.get('policy_sha256') != identity['policy_sha256']):
            errors.append('core gate: runtime or policy identity mismatch')
        supported = core_gate.get('capabilities')
        if not _strings(supported) or not _strings(capabilities) or not set(capabilities) <= set(supported):
            errors.append('core gate: unsupported or malformed capabilities')
        modes = core_gate.get('modes')
        if not _strings(modes) or not _text(mode) or mode not in modes:
            errors.append('core gate: unsupported or malformed mode')

    if not isinstance(evidence, dict):
        errors.append('adapter evidence: missing or malformed')
        return tuple(errors)
    if evidence.get('schema_version') != 1 or type(evidence.get('schema_version')) is not int:
        errors.append('adapter evidence: unsupported schema')
    if evidence.get('status') != 'pass' or evidence.get('revoked') is not False:
        errors.append('adapter evidence: not passing or revocation unknown')
    if evidence.get('kind') != 'adapter-recovery':
        errors.append('adapter evidence: synthetic or unknown evidence kind')
    _expiry(evidence, 'adapter evidence', now, errors)
    evidence_identity = evidence.get('identity')
    if _identity(evidence_identity, 'evidence identity', errors) and identity_valid:
        for key in sorted(IDENTITY_FIELDS):
            if evidence_identity[key] != identity[key]:
                errors.append(f'adapter evidence: {key} mismatch')
    for key in ('evidence_id', 'test_source', 'environment', 'tested_limits'):
        if not _text(evidence.get(key)):
            errors.append(f'adapter evidence: missing {key}')
    if not _strings(evidence.get('commands')):
        errors.append('adapter evidence: missing or malformed commands')
    modes = evidence.get('modes')
    if not _strings(modes) or not _text(mode) or mode not in modes:
        errors.append('adapter evidence: unsupported or malformed mode')
    if not _strings(evidence.get('capabilities')) or not _strings(capabilities) or not set(capabilities) <= set(evidence['capabilities']):
        errors.append('adapter evidence: unsupported or malformed capabilities')

    checksum = evidence.get('artifact_sha256')
    if not _text(evidence.get('artifact_id')) or not isinstance(checksum, str) or not _HASH.fullmatch(checksum):
        errors.append('adapter evidence: missing or malformed artifact identity')
        return tuple(errors)
    try:
        raw = Path(artifact_path).read_bytes()
        if hashlib.sha256(raw).hexdigest() != checksum:
            errors.append('adapter evidence: artifact checksum mismatch')
            return tuple(errors)
        artifact = json.loads(raw)
    except (OSError, TypeError, ValueError, RecursionError):
        errors.append('adapter evidence: artifact unavailable or malformed')
        return tuple(errors)
    if not isinstance(artifact, dict) or type(artifact.get('schema_version')) is not int or artifact.get('schema_version') != 1:
        errors.append('test artifact: unsupported or malformed schema')
        return tuple(errors)
    if artifact.get('evidence_id') != evidence.get('evidence_id') or artifact.get('identity') != evidence_identity:
        errors.append('test artifact: evidence or identity mismatch')
    results = artifact.get('results')
    if not isinstance(results, list):
        errors.append('test artifact: missing results')
        return tuple(errors)
    seen = set()
    for result in results:
        if not isinstance(result, dict) or not _text(result.get('case')) or not _text(result.get('mode')):
            errors.append('test artifact: malformed result')
            continue
        key = (result['case'], result['mode'])
        if key in seen:
            errors.append(f'test artifact: duplicate result {key}')
        seen.add(key)
        if result.get('status') != 'pass':
            errors.append(f'test artifact: nonpassing result {key}')
    if _strings(modes):
        for declared_mode in modes:
            for case in sorted(CASES):
                if (case, declared_mode) not in seen:
                    errors.append(f'test artifact: missing {case} for mode {declared_mode}')
    return tuple(errors)
