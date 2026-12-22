import copy
from datetime import datetime, timezone
import hashlib
import json

import pytest

from fuzzy_closeness import adapter_gate as gate


NOW = datetime(2026, 1, 1, tzinfo=timezone.utc)


@pytest.fixture
def example(tmp_path):
    identity = {key: ('a' * 64 if key.endswith('_sha256') else 'fixture')
                for key in gate.IDENTITY_FIELDS}
    core = dict(schema_version=1, decision='pass', revoked=False,
                decision_id='fixture-core', authority='fixture-reviewer',
                expires_at='2027-01-01T00:00:00Z', runtime_sha256='a' * 64,
                policy_sha256='a' * 64, modes=['serial'], capabilities=['pause'])
    evidence = dict(schema_version=1, status='pass', revoked=False,
                    kind='adapter-recovery', expires_at='2027-01-01T00:00:00Z',
                    identity=copy.deepcopy(identity), evidence_id='fixture-evidence',
                    test_source='fixture tests', environment='fixture environment',
                    tested_limits='fixture limits', commands=['pytest fixture'],
                    modes=['serial'], capabilities=['pause'], artifact_id='fixture-artifact')
    artifact = dict(schema_version=1, evidence_id='fixture-evidence',
                    identity=copy.deepcopy(identity),
                    results=[dict(case=case, mode='serial', status='pass')
                             for case in sorted(gate.CASES)])
    path = tmp_path / 'results.json'

    def save():
        raw = json.dumps(artifact).encode()
        path.write_bytes(raw)
        evidence['artifact_sha256'] = hashlib.sha256(raw).hexdigest()

    save()
    args = dict(identity=identity, mode='serial', capabilities=['pause'],
                core_gate=core, evidence=evidence, artifact_path=path, now=NOW)
    return args, artifact, save


def test_consistent_fixture_is_not_authorization(example):
    args, _, _ = example
    assert gate.diagnose_evidence(**args) == ()
    assert 'not an approval' in gate.diagnose_evidence.__doc__


@pytest.mark.parametrize('field,value', [
    ('core_gate', None), ('evidence', None), ('mode', 'parallel'),
    ('capabilities', ['unknown']), ('artifact_path', '/nonexistent'),
    ('now', datetime(2026, 1, 1)),
])
def test_missing_or_unsupported_inputs_rejected(example, field, value):
    args, _, _ = example
    args[field] = value
    assert gate.diagnose_evidence(**args)


@pytest.mark.parametrize('field,value', [
    ('decision', 'unknown'), ('revoked', True), ('revoked', None),
    ('expires_at', '2025-01-01T00:00:00Z'), ('expires_at', 'bad'),
    ('runtime_sha256', 'b' * 64), ('policy_sha256', 'b' * 64),
    ('capabilities', []), ('authority', ''), ('schema_version', True),
])
def test_core_gate_rejections(example, field, value):
    args, _, _ = example
    args['core_gate'][field] = value
    assert gate.diagnose_evidence(**args)


@pytest.mark.parametrize('field,value', [
    ('status', 'partial'), ('revoked', True), ('kind', 'synthetic'),
    ('expires_at', '2025-01-01T00:00:00Z'), ('commands', []),
    ('test_source', ''), ('tested_limits', ''), ('artifact_sha256', 'x'),
    ('modes', ['parallel']), ('capabilities', []),
])
def test_evidence_rejections(example, field, value):
    args, _, _ = example
    args['evidence'][field] = value
    assert gate.diagnose_evidence(**args)


@pytest.mark.parametrize('field', sorted(gate.IDENTITY_FIELDS))
def test_each_identity_is_bound(example, field):
    args, _, _ = example
    args['identity'][field] = 'b' * 64 if field.endswith('_sha256') else 'different'
    assert any(field in error for error in gate.diagnose_evidence(**args))


@pytest.mark.parametrize('status', ['fail', 'skipped', 'xfailed', 'partial', None])
def test_nonpassing_results_rejected(example, status):
    args, artifact, save = example
    artifact['results'][0]['status'] = status
    save()
    assert any('nonpassing' in error for error in gate.diagnose_evidence(**args))


def test_missing_duplicate_and_other_mode_coverage(example):
    args, artifact, save = example
    artifact['results'].pop()
    artifact['results'].append(copy.deepcopy(artifact['results'][0]))
    args['evidence']['modes'].append('parallel')
    save()
    errors = gate.diagnose_evidence(**args)
    assert any('duplicate' in error for error in errors)
    assert any('missing' in error and 'serial' in error for error in errors)
    assert any('missing' in error and 'parallel' in error for error in errors)


def test_artifact_checksum_and_identity(example):
    args, artifact, save = example
    args['artifact_path'].write_text('corrupt')
    assert any('checksum mismatch' in e for e in gate.diagnose_evidence(**args))
    artifact['identity']['adapter_id'] = 'different'
    save()
    assert any('identity mismatch' in e for e in gate.diagnose_evidence(**args))


def test_malformed_results_and_identity(example):
    args, artifact, save = example
    del args['identity']['adapter_id']
    artifact['results'] = [None, {'case': [], 'mode': 'serial'}]
    save()
    errors = gate.diagnose_evidence(**args)
    assert any('identity fields' in e for e in errors)
    assert any('malformed result' in e for e in errors)
