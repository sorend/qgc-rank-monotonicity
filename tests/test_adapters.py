"""Adapter protocol, registry and admission tests.

Admission tests build a throwaway ``toy-research`` registration and a *fabricated* gate directory under
pytest's tmp dir to exercise the plumbing.  They never create ``research/gate`` and prove nothing about R.GATE.
"""
import dataclasses
from datetime import datetime, timezone
import hashlib
import inspect
import json
import os
from pathlib import Path
import shutil
import sqlite3

import pytest

from fuzzy_closeness import adapter_gate, adapters, pilot, runner
from test_runner_adapters import canon

ROOT = Path(__file__).resolve().parents[1]
S1 = {'quantifier': {'family': 'power', 'p': '1'}, 'discount': {'family': 'harmonic'}}
S2 = {'quantifier': {'family': 'power', 'p': '2'}, 'discount': {'family': 'exponential', 'delta': '1/2'}}
PILOT = {'master_seed': 11, 'settings': [S1, S2], 'atlas': {'min_n': 2, 'max_n': 3},
         'random': {'count': 5, 'n_min': 4, 'n_max': 5}}
FUTURE = '2099-01-01T00:00:00Z'


# --- registry ---------------------------------------------------------------------------------------

def registration(**changes):
    base = dict(adapter_id='x-adapter', adapter_version='1', contract_version=adapters.CONTRACT_VERSION,
                admission='fixture', factory=adapters.CounterFixture, checkpoint_schema='x-1',
                source_files=('src/fuzzy_closeness/adapters.py',), capabilities=('dynamic-producer',),
                caps={'max_units': 3, 'max_artifact_bytes': 10})
    base.update(changes)
    return adapters.Registration(**base)


def test_registry_is_keyed_and_rejects_duplicates_and_incomplete_descriptors():
    assert {key[0] for key in adapters.REGISTRY} >= {'counter-fixture', 'pilot-fixture', 'pilot', 'enumeration',
                                                      'enumeration-fixture', 'sampling', 'sampling-fixture',
                                                      'public-graphs', 'public-fixture'}
    assert all(key[2] == adapters.CONTRACT_VERSION for key in adapters.REGISTRY)
    registry = {}
    adapters.register(registration(), registry)
    with pytest.raises(ValueError, match='duplicate'):
        adapters.register(registration(), registry)
    adapters.register(registration(adapter_version='2'), registry)  # a different version is a different key
    for bad in (registration(caps=None), registration(caps={'max_units': 3}), registration(admission='trusted'),
                registration(admission='research'), registration(source_files=()), registration(adapter_id=''),
                registration(adapter_id='bad id'), registration(factory=None)):
        with pytest.raises(ValueError):
            adapters.register(bad, {})
    adapters.register(registration(admission='research', caps=None), {})


def test_unknown_adapter_ids_versions_and_contracts_are_refused():
    with pytest.raises(RuntimeError, match='unknown'):
        adapters.resolve('no-such-adapter')
    with pytest.raises(RuntimeError, match='unknown'):
        adapters.resolve('pilot', version='9')
    with pytest.raises(RuntimeError, match='unknown'):
        adapters.resolve('pilot', contract='other-contract')
    with pytest.raises(RuntimeError, match='unregistered'):
        adapters.resolve_key('pilot', '1', 'other-contract')
    assert adapters.resolve('pilot').admission == 'research'
    assert adapters.resolve('pilot-fixture').admission == 'fixture'
    assert adapters.resolve('pilot-fixture').caps['max_atlas_n'] == 3


def test_adapters_receive_no_database_or_state_handles():
    assert {f.name for f in dataclasses.fields(adapters.Hooks)} == {'heartbeat', 'stop_requested'}
    assert {f.name for f in dataclasses.fields(adapters.UnitView)} == {'key', 'payload', 'inputs'}
    assert 'db' not in str(inspect.signature(adapters.Adapter.run_unit))
    assert [m for m in vars(adapters.Adapter) if not m.startswith('_')] == [
        'describe', 'produce', 'run_unit', 'validate', 'recompute', 'input_hashes']  # the last two are not abstract
    adapter = adapters.CounterFixture()
    plan = adapter.describe({'total_units': 2})
    with pytest.raises(dataclasses.FrozenInstanceError):
        plan.total = 5
    batch = adapter.produce(plan.initial_cursor, plan.initial_rng)
    with pytest.raises(dataclasses.FrozenInstanceError):
        batch.exhausted = True


def test_records_passed_to_validate_are_copies(tmp_path):
    path = runner.create_run(tmp_path, 'copy', 'counter-fixture', {'total_units': 2})
    runner.execute(path)
    loaded = runner.load_run2(path, False)
    loaded['records'].units[0]['payload']['index'] = 99
    assert runner.load_run2(path, False)['records'].units[0]['payload']['index'] == 0


def test_strict_json_rejects_duplicates_constants_and_overflow():
    assert adapters.strict_loads('{"a":[1,2.5]}') == {'a': [1, 2.5]}
    for text in ('{"a":1,"a":2}', '{"a":NaN}', '[Infinity]', '-Infinity', '1e999', '{"a":{"b":1,"b":1}}'):
        with pytest.raises(ValueError):
            adapters.strict_loads(text)


# --- admission: fabricated gate for a toy research adapter --------------------------------------------

TOY = registration(adapter_id='toy-research', admission='research', caps=None, checkpoint_schema='toy-1')


@pytest.fixture
def toy(tmp_path, monkeypatch):
    registry = dict(adapters.REGISTRY)
    adapters.register(TOY, registry)
    monkeypatch.setattr(adapters, 'REGISTRY', registry)
    gate = tmp_path / 'gate'
    monkeypatch.setattr(adapters, 'GATE_DIR', gate)
    return gate


def write_gate(gate, registration_=TOY, *, core=None, evidence=None, artifact=None, raw=None):
    identity = adapters.gate_identity(registration_, runner.environment())
    capabilities = sorted(set(registration_.capabilities) | set(adapters.RUNTIME_CAPABILITIES))
    core_doc = dict(schema_version=1, decision='pass', revoked=False, decision_id='fabricated-core',
                    authority='test-fabricated', expires_at=FUTURE, runtime_sha256=identity['runtime_sha256'],
                    policy_sha256=identity['policy_sha256'], modes=['serial'], capabilities=capabilities)
    artifact_doc = dict(schema_version=1, evidence_id='fabricated-evidence', identity=identity,
                        results=[dict(case=c, mode='serial', status='pass') for c in sorted(adapter_gate.CASES)])
    artifact_doc.update(artifact or {})
    artifact_raw = json.dumps(artifact_doc).encode()
    evidence_doc = dict(schema_version=1, status='pass', revoked=False, kind='adapter-recovery',
                        expires_at=FUTURE, identity=identity, evidence_id='fabricated-evidence',
                        test_source='fabricated', environment='fabricated', tested_limits='fabricated',
                        commands=['fabricated'], modes=['serial'], capabilities=capabilities,
                        artifact_id='fabricated-results', artifact_sha256=hashlib.sha256(artifact_raw).hexdigest())
    core_doc.update(core or {})
    evidence_doc.update(evidence or {})
    for sub in ('evidence', 'artifacts'):
        (gate / sub).mkdir(parents=True, exist_ok=True)
    (gate / 'core-decision.json').write_bytes((raw or {}).get('core', json.dumps(core_doc).encode()))
    (gate / 'evidence' / ('@'.join(registration_.key) + '.json')).write_bytes(
        (raw or {}).get('evidence', json.dumps(evidence_doc).encode()))
    (gate / 'artifacts' / 'fabricated-results.json').write_bytes((raw or {}).get('artifact', artifact_raw))
    return gate


def admission_errors(reg=TOY):
    return adapters.admit(reg, runner.environment()).errors


def test_fabricated_gate_admits_toy_research_adapter_plumbing_only(toy, tmp_path):
    assert admission_errors()  # nothing there yet
    write_gate(toy)
    admission = adapters.admit(TOY, runner.environment())
    assert admission.admitted and admission.decision_id == 'fabricated-core'
    path = runner.create_run(tmp_path / 'runs', 'toy', 'toy-research', {'total_units': 3})
    recorded = json.loads((path / 'manifest.json').read_text())['admission']
    assert recorded == admission.record and recorded['decision_id'] == 'fabricated-core'
    assert recorded['evidence_id'] == 'fabricated-evidence'
    assert recorded['decision_sha256'] == hashlib.sha256((toy / 'core-decision.json').read_bytes()).hexdigest()
    runner.execute(path)
    assert runner.validate(path, write_report=True)['passed']
    assert runner.status(path)['state'] == 'complete'


@pytest.mark.parametrize('kwargs, needle', [
    (dict(core={'decision': 'fail'}), 'core gate'),
    (dict(core={'revoked': True}), 'core gate'),
    (dict(core={'expires_at': '2000-01-01T00:00:00Z'}), 'expir'),
    (dict(core={'runtime_sha256': '0' * 64}), 'identity mismatch'),
    (dict(core={'policy_sha256': '0' * 64}), 'identity mismatch'),
    (dict(core={'modes': ['parallel']}), 'mode'),
    (dict(core={'capabilities': ['pause-resume']}), 'capabilities'),
    (dict(evidence={'status': 'fail'}), 'not passing'),
    (dict(evidence={'revoked': True}), 'revocation'),
    (dict(evidence={'kind': 'synthetic'}), 'synthetic'),
    (dict(evidence={'expires_at': '2000-01-01T00:00:00Z'}), 'expir'),
    (dict(evidence={'artifact_sha256': '0' * 64}), 'checksum'),
    (dict(evidence={'artifact_id': '../escape'}), 'artifact_id'),
    (dict(evidence={'artifact_id': 'other-results'}), 'unavailable'),
    (dict(evidence={'identity': {'adapter_sha256': '0' * 64}}), 'identity'),
    (dict(artifact={'results': []}), 'missing'),
    (dict(artifact={'evidence_id': 'someone-elses'}), 'mismatch'),
    (dict(artifact={'results': [dict(case=c, mode='serial', status='skipped')
                                for c in sorted(adapter_gate.CASES)]}), 'nonpassing'),
], ids=lambda value: str(value)[:40] if not isinstance(value, dict) else '/'.join(value))
def test_every_inconsistent_gate_input_refuses_start_and_resume(toy, tmp_path, kwargs, needle):
    if 'identity' in kwargs.get('evidence', {}):
        identity = adapters.gate_identity(TOY, runner.environment())
        kwargs = {**kwargs, 'evidence': {'identity': {**identity, **kwargs['evidence']['identity']}}}
    write_gate(toy)
    path = runner.create_run(tmp_path / 'runs', 'toy', 'toy-research', {'total_units': 3})
    assert not admission_errors()
    before = (path / 'state.sqlite').read_bytes()
    write_gate(toy, **kwargs)
    errors = admission_errors()
    assert errors and needle in ' '.join(errors), errors
    with pytest.raises(runner.AdmissionRefused):
        runner.create_run(tmp_path / 'runs', 'again', 'toy-research', {'total_units': 3})
    assert not (tmp_path / 'runs' / 'again').exists()
    with pytest.raises(runner.AdmissionRefused):
        runner.execute(path)
    assert (path / 'state.sqlite').read_bytes() == before and not (path / 'owner.lock').exists()
    with pytest.raises(runner.AdmissionRefused):
        runner.validate(path, write_report=True)
    # diagnostics keep working without adapter code or admission
    assert runner.status(path)['state'] == 'created'
    assert runner.inspect(path, compatible=False)['run_id'] == 'toy'
    report = runner.validate(path)
    assert not report['passed'] and report['integrity'] == 'ok'


@pytest.mark.parametrize('raw_key, text', [
    ('core', b'{"schema_version":1,"schema_version":1}'),
    ('core', b'{"schema_version":NaN}'),
    ('core', b'[]'),
    ('core', b'\xff\xfe'),
    ('core', b'x' * (adapters.MAX_GATE_FILE + 1)),
    ('evidence', b'{"artifact_id":"a","artifact_id":"b"}'),
    ('artifact', b'{"results":[],"results":[]}'),
])
def test_malformed_or_ambiguous_gate_files_refuse(toy, raw_key, text):
    write_gate(toy, raw={raw_key: text})
    assert admission_errors()


def test_duplicate_key_artifact_with_matching_checksum_is_refused(toy):
    identity = adapters.gate_identity(TOY, runner.environment())
    results = [dict(case=c, mode='serial', status='pass') for c in sorted(adapter_gate.CASES)]
    body = json.dumps(dict(schema_version=1, evidence_id='fabricated-evidence', identity=identity, results=results))
    ambiguous = ('{"schema_version":999,' + body[1:]).encode()  # same key twice, last value wins in json.loads
    sha = hashlib.sha256(ambiguous).hexdigest()
    write_gate(toy, evidence={'artifact_sha256': sha}, raw={'artifact': ambiguous})
    errors = admission_errors()
    assert errors and 'duplicate' in ' '.join(errors)


def test_symlinked_or_missing_gate_inputs_refuse(toy, tmp_path):
    write_gate(toy)
    assert not admission_errors()
    core = toy / 'core-decision.json'
    real = tmp_path / 'real-core.json'
    real.write_bytes(core.read_bytes())
    core.unlink()
    core.symlink_to(real)
    assert any('symlink' in e or 'unavailable' in e for e in admission_errors())
    core.unlink()
    real.rename(core)
    assert not admission_errors()
    moved = tmp_path / 'moved-gate'
    toy.rename(moved)
    toy.symlink_to(moved)
    assert any('symlink' in e for e in admission_errors())
    toy.unlink()
    moved.rename(toy)
    (toy / 'evidence' / ('@'.join(TOY.key) + '.json')).unlink()
    assert admission_errors()


def test_evidence_for_another_adapter_or_version_cannot_authorize(toy):
    other = registration(adapter_id='toy-other', admission='research', caps=None)
    registry = dict(adapters.REGISTRY)
    adapters.register(other, registry)
    adapters.REGISTRY.clear()
    adapters.REGISTRY.update(registry)
    write_gate(toy, other)
    # evidence written for toy-other, copied under toy-research's filename
    (toy / 'evidence' / ('@'.join(TOY.key) + '.json')).write_bytes(
        (toy / 'evidence' / ('@'.join(other.key) + '.json')).read_bytes())
    (toy / 'core-decision.json').write_bytes((toy / 'core-decision.json').read_bytes())
    errors = adapters.admit(TOY, runner.environment()).errors
    assert errors and any('adapter_id mismatch' in e or 'identity' in e for e in errors)


def test_fixture_evidence_cannot_authorize_the_research_pilot(tmp_path, monkeypatch):
    gate = tmp_path / 'gate'
    monkeypatch.setattr(adapters, 'GATE_DIR', gate)
    fixture = adapters.resolve('pilot-fixture')
    research = adapters.resolve('pilot')
    write_gate(gate, fixture)
    (gate / 'evidence' / ('@'.join(research.key) + '.json')).write_bytes(
        (gate / 'evidence' / ('@'.join(fixture.key) + '.json')).read_bytes())
    errors = adapters.admit(research, runner.environment()).errors
    assert errors and any('adapter_id mismatch' in e for e in errors)
    with pytest.raises(runner.AdmissionRefused):
        runner.create_run(tmp_path / 'runs', 'p', 'pilot', PILOT)
    assert not (tmp_path / 'runs').exists()


def test_stale_identity_after_any_bound_input_changes(toy, monkeypatch):
    write_gate(toy)
    assert not admission_errors()
    for attribute, changed in (('RUNTIME_FILES', ('src/fuzzy_closeness/runner.py',)),
                               ('TEST_FILES', ('tests/test_adapters.py',)),
                               ('DEPENDENCY_FILES', ('pyproject.toml',))):
        with monkeypatch.context() as m:
            m.setattr(adapters, attribute, changed)
            assert admission_errors(), attribute
    with monkeypatch.context() as m:
        real = runner.environment()
        errors = adapters.admit(TOY, {**real, 'platform': 'elsewhere'}).errors
        assert errors and 'environment_sha256 mismatch' in ' '.join(errors)
    with monkeypatch.context() as m:
        m.setattr(adapters, 'ADMISSION_POLICY', {**adapters.ADMISSION_POLICY, 'policy': 'other'})
        assert admission_errors()
    with monkeypatch.context() as m:
        m.setattr(adapters, 'TEST_FILES', ('tests/test_missing.py',))
        assert any('gate input' in e for e in admission_errors())


def test_missing_gate_refuses_research_adapter(tmp_path, monkeypatch):
    assert adapters.GATE_DIR == ROOT / 'research' / 'gate'
    # Never depend on, or create, the repository's real gate: point the code at an empty directory.
    monkeypatch.setattr(adapters, 'GATE_DIR', tmp_path / 'no-gate')
    errors = adapters.admit(adapters.resolve('pilot'), runner.environment()).errors
    assert errors and 'core-decision.json' in ' '.join(errors)
    for fixture in ('counter-fixture', 'pilot-fixture'):
        assert adapters.admit(adapters.resolve(fixture), runner.environment()).admitted


def test_admission_has_no_override_parameter_or_environment_switch():
    assert list(inspect.signature(adapters.admit).parameters) == ['registration', 'environment', 'now']
    assert 'gate' not in str(inspect.signature(runner.create_run)) and 'force' not in str(inspect.signature(runner.create_run))
    for module in (adapters, runner):
        source = Path(module.__file__).read_text()
        assert 'os.environ' not in source and 'getenv' not in source


# --- admission audit trail: per session, per commit batch, per report ---------------------------------------

def gate_bytes(toy):
    return {name: (toy / name).read_bytes() for name in ('core-decision.json',)}


def toy_run(toy, tmp_path, name='toy', **config):
    write_gate(toy)
    return runner.create_run(tmp_path / 'runs', name, 'toy-research', {'total_units': 6, 'batch_size': 1, **config})


def test_admission_record_binds_gate_file_bytes_and_identity_per_session(toy, tmp_path):
    path = toy_run(toy, tmp_path)
    record = json.loads((path / 'manifest.json').read_text())['admission']
    assert set(record) == set(adapters.ADMISSION_KEYS) and all(isinstance(v, str) for v in record.values())
    assert record['evidence_sha256'] == hashlib.sha256((toy / 'evidence' / ('@'.join(TOY.key) + '.json')).read_bytes()).hexdigest()
    assert record['artifact_sha256'] == hashlib.sha256((toy / 'artifacts' / 'fabricated-results.json').read_bytes()).hexdigest()
    assert record['identity_sha256'] == hashlib.sha256(runner.canonical(
        adapters.gate_identity(TOY, runner.environment())).encode()).hexdigest()
    runner.execute(path)
    report = runner.validate(path, write_report=True)
    with runner.connection(path / 'state.sqlite', True) as db:
        sessions = [json.loads(r[0]) for r in db.execute("select detail from events where kind='resume'")]
    assert sessions == [record] and report['admission'] == record
    assert json.loads((path / 'validation.json').read_text())['admission'] == record
    runner.inspect(path)
    # a session record for another decision or identity, or a malformed one, is detected; different file
    # bytes under the same decision and identity (a renewal) are not a change of admission
    snapshot = (path / 'state.sqlite').read_bytes()

    def set_session(doc):
        sql_update = sqlite3.connect(path / 'state.sqlite')
        sql_update.execute("update events set detail=? where kind='resume'", (runner.canonical(doc),))
        sql_update.commit()
        sql_update.close()
    for forged in (dict(record, decision_id='someone-else'), dict(record, identity_sha256='0' * 64),
                   dict(record, decision_sha256='not-hex'), {**record, 'extra': 1}, dict(record, evidence_id=None)):
        set_session(forged)
        with pytest.raises(RuntimeError, match='admission'):
            runner.inspect(path)
    set_session(dict(record, decision_sha256='0' * 64, evidence_sha256='1' * 64, artifact_sha256='2' * 64))
    runner.inspect(path)
    (path / 'state.sqlite').write_bytes(snapshot)
    runner.inspect(path)


def test_resume_is_refused_when_the_decision_changed_without_a_new_run(toy, tmp_path, monkeypatch):
    path = toy_run(toy, tmp_path)
    real = adapters.CounterFixture.run_unit
    calls = [0]

    def run_unit(self, unit, hooks):
        calls[0] += 1
        if calls[0] == 2:
            runner.request_pause(path)
        return real(self, unit, hooks)
    with monkeypatch.context() as m:
        m.setattr(adapters.CounterFixture, 'run_unit', run_unit)
        runner.execute(path)
    assert runner.status(path)['state'] == 'paused'
    before = (path / 'state.sqlite').read_bytes()
    write_gate(toy, core={'decision_id': 'second-decision'})  # still a valid pass, but a different decision
    assert adapters.admit(TOY, runner.environment()).admitted
    with pytest.raises(runner.AdmissionRefused, match='changed since this run was admitted'):
        runner.execute(path)
    assert (path / 'state.sqlite').read_bytes() == before
    report = runner.validate(path)
    assert not report['passed'] and any('differs from the admission recorded' in e for e in report['errors'])
    # the explicit route: a new run with a parent link records the new decision and the lineage
    child = runner.create_run(tmp_path / 'runs', 'child', 'toy-research', {'total_units': 2}, parent='toy')
    manifest = json.loads((child / 'manifest.json').read_text())
    assert manifest['admission']['decision_id'] == 'second-decision'
    assert manifest['parent']['admission']['decision_id'] == 'fabricated-core'
    runner.execute(child)
    assert runner.validate(child, write_report=True)['passed']
    write_gate(toy)  # the original decision returns: the first run may continue again
    runner.execute(path)
    assert runner.validate(path, write_report=True)['passed']


@pytest.mark.parametrize('revoke', ['core', 'evidence', 'artifact', 'delete', 'expire'])
def test_decision_revoked_during_a_session_stops_the_next_commit(toy, tmp_path, monkeypatch, revoke):
    path = toy_run(toy, tmp_path)
    real, calls = adapters.CounterFixture.run_unit, [0]

    def run_unit(self, unit, hooks):
        calls[0] += 1
        if calls[0] == 3:
            if revoke == 'delete':
                (toy / 'core-decision.json').unlink()
            elif revoke == 'expire':
                write_gate(toy, core={'expires_at': '2000-01-01T00:00:00Z'})
            elif revoke == 'core':
                write_gate(toy, core={'revoked': True})
            elif revoke == 'evidence':
                write_gate(toy, evidence={'revoked': True})
            else:
                (toy / 'artifacts' / 'fabricated-results.json').write_bytes(b'{}')
        return real(self, unit, hooks)
    with monkeypatch.context() as m:
        m.setattr(adapters.CounterFixture, 'run_unit', run_unit)
        with pytest.raises(runner.AdmissionRefused, match='no longer holds'):
            runner.execute(path)
    status = runner.status(path)
    assert status['state'] == 'failed' and 'no longer holds' in status['failure']
    assert status['counts'].get('done', 0) == 2  # the unit in flight when the gate changed never committed
    with pytest.raises(runner.AdmissionRefused):
        runner.execute(path)
    runner.inspect(path, compatible=False)
    write_gate(toy)
    runner.execute(path)  # the same decision is back: resume completes
    assert runner.validate(path, write_report=True)['passed']


def test_admission_is_rechecked_before_the_report_is_written_and_before_completion(toy, tmp_path, monkeypatch):
    path = toy_run(toy, tmp_path)
    runner.execute(path)
    real_build = runner.build_report2

    def build_then_revoke(*args):
        report = real_build(*args)
        write_gate(toy, core={'revoked': True})
        return report
    with monkeypatch.context() as m:
        m.setattr(runner, 'build_report2', build_then_revoke)
        with pytest.raises(runner.AdmissionRefused):
            runner.validate(path, write_report=True)
    assert not (path / 'validation.json').exists() and runner.status(path)['state'] == 'finished-unvalidated'
    write_gate(toy)
    real_atomic = runner.atomic

    def atomic_then_revoke(target, data):
        real_atomic(target, data)
        if Path(target).name == 'validation.json':
            write_gate(toy, evidence={'revoked': True})
    with monkeypatch.context() as m:
        m.setattr(runner, 'atomic', atomic_then_revoke)
        with pytest.raises(runner.AdmissionRefused):
            runner.validate(path, write_report=True)
    assert (path / 'validation.json').exists()  # the report stays as evidence, but the run is not complete
    assert runner.status(path)['state'] == 'finished-unvalidated'
    write_gate(toy)
    assert runner.validate(path, write_report=True)['passed'] and runner.status(path)['state'] == 'complete'


def pause_toy_after(monkeypatch, path, n):
    real, calls = adapters.CounterFixture.run_unit, [0]

    def run_unit(self, unit, hooks):
        calls[0] += 1
        if calls[0] == n:
            runner.request_pause(path)
        return real(self, unit, hooks)
    monkeypatch.setattr(adapters.CounterFixture, 'run_unit', run_unit)


def resume_events(path):
    with runner.connection(path / 'state.sqlite', True) as db:
        return [json.loads(r[0]) for r in db.execute("select detail from events where kind='resume' order by seq")]


def test_a_renewed_gate_with_the_same_decision_and_identity_does_not_strand_a_run(toy, tmp_path, monkeypatch):
    path = toy_run(toy, tmp_path)
    with monkeypatch.context() as m:
        pause_toy_after(m, path, 2)
        runner.execute(path)
    assert runner.status(path)['state'] == 'paused'
    first = json.loads((path / 'manifest.json').read_text())['admission']
    write_gate(toy, core={'expires_at': '2098-01-01T00:00:00Z'}, evidence={'expires_at': '2098-01-01T00:00:00Z'})
    renewed = adapters.admit(TOY, runner.environment())
    assert renewed.admitted and renewed.decision_sha256 != first['decision_sha256']
    assert adapters.same_admission(renewed.record, first)
    runner.execute(path)  # different gate bytes, same decision and identity: not a change of admission
    sessions = resume_events(path)
    assert len(sessions) == 2 and sessions[0] == first and sessions[1] == renewed.record != first
    runner.inspect(path)
    report = runner.validate(path, write_report=True)
    assert report['passed'] and report['admission'] == renewed.record and runner.status(path)['state'] == 'complete'
    runner.inspect(path)


def test_renewing_the_gate_during_a_session_does_not_fail_it_but_a_real_change_does(toy, tmp_path, monkeypatch):
    path = toy_run(toy, tmp_path)
    real, calls = adapters.CounterFixture.run_unit, [0]

    def run_unit(self, unit, hooks):
        calls[0] += 1
        if calls[0] == 2:
            write_gate(toy, core={'expires_at': '2098-01-01T00:00:00Z'},
                       evidence={'expires_at': '2098-01-01T00:00:00Z'})
        return real(self, unit, hooks)
    with monkeypatch.context() as m:
        m.setattr(adapters.CounterFixture, 'run_unit', run_unit)
        runner.execute(path)
    assert runner.status(path)['state'] == 'finished-unvalidated'
    assert adapters.recheck_admission(TOY, json.loads((path / 'manifest.json').read_text())['admission']) == []
    record = adapters.admit(TOY, runner.environment()).record
    for change in (dict(core={'decision_id': 'other-decision'}), dict(evidence={'revoked': True}),
                   dict(core={'expires_at': '2000-01-01T00:00:00Z'})):
        write_gate(toy, **change)
        assert adapters.recheck_admission(TOY, record), change
    write_gate(toy)
    identity = adapters.gate_identity(TOY, runner.environment())
    write_gate(toy, evidence={'identity': {**identity, 'tests_sha256': '0' * 64}})  # another identity, same decision
    assert adapters.recheck_admission(TOY, record)


def test_complete_run_validates_against_its_recorded_admission_not_a_current_gate(toy, tmp_path, monkeypatch):
    path = toy_run(toy, tmp_path)
    runner.execute(path)
    report = runner.validate(path, write_report=True)
    recorded = json.loads((path / 'manifest.json').read_text())['admission']
    assert report['passed'] and runner.status(path)['state'] == 'complete'
    unfinished = runner.create_run(tmp_path / 'runs', 'unfinished', 'toy-research', {'total_units': 3})
    runner.execute(unfinished)
    for change in ('deleted', 'expired', 'identity'):
        with monkeypatch.context() as m:
            if change == 'deleted':
                shutil.rmtree(toy)
            elif change == 'expired':
                write_gate(toy, core={'expires_at': '2000-01-01T00:00:00Z'},
                           evidence={'expires_at': '2000-01-01T00:00:00Z'})
            else:
                write_gate(toy)
                m.setattr(adapters, 'TEST_FILES', adapters.TEST_FILES[:-1])  # any bound file changed: new identity
            assert not adapters.admit(TOY, runner.environment()).admitted
            again = runner.validate(path)
            assert again['passed'] and again['admission'] == recorded and again['adapter_validation']['status'] == 'passed'
            assert runner.status(path)['state'] == 'complete'
            runner.inspect(path)
            # a run that is not complete still needs a gate that holds now
            open_report = runner.validate(unfinished)
            assert not open_report['passed'] and open_report['adapter_validation']['status'].startswith('skipped')
    # restored decision with another identity or decision ID: the recorded admission still decides for a complete run
    write_gate(toy, core={'decision_id': 'second-decision'})
    assert runner.validate(path)['passed']
    assert not runner.validate(unfinished)['passed']


# --- the real research registration through the coordinator (fabricated gate; plumbing only) -------------------

S3 = {'quantifier': {'family': 'power', 'p': '1/2'}, 'discount': {'family': 'harmonic'}}
REAL = {'master_seed': 7, 'settings': [S1, S2, S3], 'atlas': {'min_n': 2, 'max_n': 4},
        'random': {'count': 6, 'n_min': 4, 'n_max': 6}}  # beyond every pilot-fixture cap
REAL_UNITS = 153


def test_real_pilot_registration_runs_through_the_coordinator_pauses_and_validates(tmp_path, monkeypatch):
    gate = tmp_path / 'gate'
    monkeypatch.setattr(adapters, 'GATE_DIR', gate)
    real = adapters.resolve('pilot')
    with pytest.raises(runner.AdmissionRefused):
        runner.create_run(tmp_path / 'runs', 'real', 'pilot', REAL)
    with pytest.raises(ValueError, match='cap'):
        runner.create_run(tmp_path / 'runs', 'real', 'pilot-fixture', REAL)
    write_gate(gate, real)  # fabricated: it admits the real registration for this test only
    a = runner.create_run(tmp_path / 'runs', 'a', 'pilot', REAL)
    manifest = json.loads((a / 'manifest.json').read_text())
    assert manifest['adapter']['kind'] == 'research' and manifest['adapter']['caps'] is None
    assert manifest['admission']['decision_id'] == 'fabricated-core' and manifest['plan']['total'] == REAL_UNITS
    with pytest.raises(RuntimeError, match='fixture-only'):
        runner.create_run(tmp_path / 'runs', 'delay', 'pilot', REAL, unit_delay=0.1)
    runner.execute(a)
    outcomes = runner.status(a)['outcomes']
    assert outcomes['failed'] == 0 and outcomes['done'] + outcomes['unresolved'] == REAL_UNITS
    report = runner.validate(a, write_report=True)
    notes = report['adapter_validation']['notes']
    assert report['passed'] and report['coverage']['produced'] == REAL_UNITS and notes['recompute_mode'] == 'full'
    assert notes['units_reevaluated'] == REAL_UNITS
    assert runner.status(a)['state'] == 'complete'
    runner.inspect(a)
    # pause in the middle of a different run and resume: identical canonical rows and files
    b = runner.create_run(tmp_path / 'runs', 'b', 'pilot', REAL)
    real_run, calls = adapters.PilotAdapter.run_unit, [0]

    def run_unit(self, unit, hooks):
        outcome = real_run(self, unit, hooks)
        calls[0] += 1
        if calls[0] == 40:
            runner.request_pause(b)
        return outcome
    with monkeypatch.context() as m:
        m.setattr(adapters.PilotAdapter, 'run_unit', run_unit)
        runner.execute(b)
    assert runner.status(b)['state'] == 'paused' and runner.status(b)['produced'] < REAL_UNITS
    runner.execute(b)
    assert canon(b) == canon(a)
    assert runner.validate(b, write_report=True)['passed']


def test_recheck_is_cheap_and_fixture_runs_carry_no_gate_fields(tmp_path):
    fixture = adapters.resolve('counter-fixture')
    assert adapters.recheck_admission(fixture, adapters.EMPTY_ADMISSION) == []
    assert adapters.recheck_admission(fixture, {**adapters.EMPTY_ADMISSION, 'decision_id': 'x'})
    path = runner.create_run(tmp_path, 'fx', 'counter-fixture', {'total_units': 2})
    assert json.loads((path / 'manifest.json').read_text())['admission'] == adapters.EMPTY_ADMISSION
    assert runner.guard_for(fixture, adapters.EMPTY_ADMISSION)() is None


def test_evidence_identity_binds_every_runtime_module_and_every_test_module():
    runtime = {p.name for p in (ROOT / 'src/fuzzy_closeness').glob('*.py')}
    assert {Path(f).name for f in adapters.RUNTIME_FILES if f.startswith('src/')} == runtime
    assert 'experiments/runner.py' in adapters.RUNTIME_FILES
    tests = {p.name for p in (ROOT / 'tests').glob('*.py')}
    assert {Path(f).name for f in adapters.TEST_FILES} == tests, 'a new test module must be added to TEST_FILES'
    for required in ('test_pilot.py', 'test_scores.py', 'test_diagnostics.py', 'test_certificates.py', 'test_runner.py',
                     'test_runner_adapters.py', 'test_runner_hardening.py', 'test_adapters.py', 'test_backup.py'):
        assert f'tests/{required}' in adapters.TEST_FILES
    assert all((ROOT / f).is_file() for f in adapters.RUNTIME_FILES + adapters.TEST_FILES)
    # the loaded-source check covers the runtime files too
    assert set(adapters.RUNTIME_FILES) <= set(adapters.LOADED_HASHES)


def test_changing_any_test_or_runtime_file_changes_the_identity(monkeypatch):
    base = adapters.gate_identity(TOY, runner.environment())
    real = adapters.file_sha256
    for rel in (*adapters.RUNTIME_FILES, *adapters.TEST_FILES):
        with monkeypatch.context() as m:
            m.setattr(adapters, 'file_sha256', lambda r, rel=rel: '0' * 64 if r == rel else real(r))
            changed = adapters.gate_identity(TOY, runner.environment())
        key = 'runtime_sha256' if rel in adapters.RUNTIME_FILES else 'tests_sha256'
        assert changed[key] != base[key], rel


# --- pilot adapter -----------------------------------------------------------------------------------

def all_units(adapter, plan):
    adapter.describe(plan.config)
    cursor, rng, units = plan.initial_cursor, plan.initial_rng, []
    while True:
        batch = adapter.produce(cursor, rng)
        units.extend(batch.units)
        cursor, rng = batch.next_cursor, batch.next_rng
        if batch.exhausted:
            return units


def test_pilot_fixture_plan_is_frozen_capped_and_deterministic():
    first, second = adapters.PilotFixture(), adapters.PilotFixture()
    plan = first.describe(PILOT)
    assert plan.total == 38 and plan.allow_unresolved and plan.config['float_tolerance'] == pilot.FLOAT_TOLERANCE
    assert second.describe(plan.config).as_dict() == plan.as_dict()  # describe is idempotent on its output
    units_a, units_b = all_units(first, plan), all_units(second, plan)
    assert [u.key for u in units_a] == [u.key for u in units_b] and len({u.key for u in units_a}) == 38
    with pytest.raises(RuntimeError, match='not bound'):
        adapters.PilotFixture().produce({'pos': 0}, None)
    kinds = [u.payload['source']['kind'] for u in units_a]
    assert kinds.count('atlas') == 28 and kinds.count('random') == 10
    assert max(pilot.decode_graph(json.loads(u.inputs[0].data)).number_of_nodes() for u in units_a) <= 5
    assert all(u.inputs[0].name == 'graph' and hashlib.sha256(u.inputs[0].data).hexdigest() == u.payload['graph_key']
               for u in units_a)


def test_random_samples_derive_seeds_from_master_seed_and_spec_not_order():
    plan = adapters.PilotFixture().describe(PILOT)
    forward = all_units(adapters.PilotFixture(), plan)
    backwards = adapters.PilotFixture()
    backwards.describe(PILOT)
    by_position = {pos: [u for u, _ in backwards._units_for(pos)] for pos in reversed(range(len(backwards._graphs())))}
    assert [u.key for pos in sorted(by_position) for u in by_position[pos]] == [u.key for u in forward]
    random_units = [u for u in forward if u.payload['source']['kind'] == 'random']
    for unit in random_units[::2]:
        source = unit.payload['source']
        enc, seed = pilot.random_digraph(source['spec'], 11)
        assert seed == source['seed'] == pilot.derive_seed(11, pilot.canonical_json(source['spec']))
        assert pilot.canonical_json(enc).encode() == unit.inputs[0].data
    other = all_units(adapters.PilotFixture(), adapters.PilotFixture().describe({**PILOT, 'master_seed': 12}))
    assert [u.inputs[0].data for u in other if u.payload['source']['kind'] == 'random'] != \
        [u.inputs[0].data for u in random_units]


def test_pilot_unit_result_matches_pilot_core_and_is_json_strict():
    adapter = adapters.PilotFixture()
    plan = adapter.describe(PILOT)
    unit = all_units(adapter, plan)[30]
    view = adapters.UnitView(unit.key, unit.payload, {'graph': unit.inputs[0].data})
    outcome = adapter.run_unit(view, adapters.Hooks(lambda: None, lambda: False))
    enc = json.loads(unit.inputs[0].data)
    expected = pilot.evaluate_unit(pilot.make_unit(enc, unit.payload['setting'], unit.payload['source']))
    assert outcome.result == expected and outcome.category in ('done', 'unresolved')
    assert json.loads(runner.canonical(outcome.result)) == outcome.result
    tampered = adapters.UnitView(unit.key, unit.payload, {'graph': unit.inputs[0].data.replace(b'[', b'[[', 1)})
    with pytest.raises(RuntimeError, match='graph input'):
        adapter.run_unit(tampered, adapters.Hooks(lambda: None, lambda: False))


@pytest.mark.parametrize('change', [
    {'unknown': 1}, {'master_seed': -1}, {'master_seed': True}, {'settings': []},
    {'settings': [S1, S1]}, {'settings': [{'quantifier': {'family': 'power', 'p': 0.5}, 'discount': {'family': 'harmonic'}}]},
    {'float_tolerance': 1e-6}, {'float_tolerance': 1}, {'max_witnesses': -1}, {'atlas': None, 'random': None},
    {'atlas': {'min_n': 1, 'max_n': 3}}, {'atlas': {'min_n': 2, 'max_n': 3, 'policies': ['sideways']}},
    {'atlas': {'min_n': 2, 'max_n': 3, 'policies': ['all_orientations']}}, {'random': {'count': -1}},
    {'random': {'count': 1, 'n_min': 5, 'n_max': 4}},
])
def test_pilot_fixture_rejects_invalid_or_uncapped_config(change):
    with pytest.raises(ValueError):
        adapters.PilotFixture().describe({**PILOT, **change})


def test_research_pilot_describes_the_pilot_grid_without_running():
    adapter = adapters.PilotAdapter()
    plan = adapter.describe({'master_seed': 0, 'settings': pilot.default_settings(),
                             'atlas': {'min_n': 2, 'max_n': 7}, 'random': {'count': 200}})
    graphs = len(adapter._graphs())
    assert plan.total == graphs * 48 and graphs > 1000 and adapters.PilotAdapter.CAPS is None


def test_pilot_validate_checks_cursor_rng_and_streams_nothing_into_memory(tmp_path):
    path = runner.create_run(tmp_path, 'cur', 'pilot-fixture', PILOT)
    runner.execute(path)
    loaded = runner.load_run2(path, False)
    adapter = adapters.PilotFixture()
    plan = adapter.describe(loaded['manifest']['config'])
    records = loaded['records']
    assert not isinstance(records.units, (list, tuple)) and not adapter.validate(plan, records).errors
    for cursor, rng in (({'pos': 18}, None), ({'pos': 20}, None), ({'pos': '19'}, None), ('x', None), (None, None),
                        ({'pos': 19}, [1]), ({'pos': 19, 'x': 1}, None)):
        bad = dataclasses.replace(records, cursor=cursor, rng=rng)
        assert adapter.validate(plan, bad).errors, (cursor, rng)


def test_pilot_validate_detects_tampered_records(tmp_path):
    path = runner.create_run(tmp_path, 'v', 'pilot-fixture', PILOT)
    runner.execute(path)
    loaded = runner.load_run2(path, False)
    adapter = adapters.PilotFixture()
    plan = adapter.describe(loaded['manifest']['config'])
    assert not adapter.validate(plan, loaded['records']).errors
    first = dict(loaded['records'].units[0])
    bad = [{**first, 'key': '0' * 64}] + list(loaded['records'].units[1:])
    assert adapter.validate(plan, dataclasses.replace(loaded['records'], units=tuple(bad))).errors
    bad = [{**first, 'result': {**first['result'], 'setting_id': 'other'}}] + list(loaded['records'].units[1:])
    assert adapter.validate(plan, dataclasses.replace(loaded['records'], units=tuple(bad))).errors
    short = dataclasses.replace(loaded['records'], units=loaded['records'].units[:-1])
    assert adapter.validate(plan, short).errors  # exhausted but incomplete


# --- counter fixture and RNG state -------------------------------------------------------------------------

def test_rng_state_round_trips_through_json_and_continues_the_stream():
    adapter = adapters.CounterFixture()
    plan = adapter.describe({'total_units': 8, 'batch_size': 3, 'seed': 4})
    whole = all_units(adapter, plan)
    first = adapter.produce(plan.initial_cursor, plan.initial_rng)
    state = json.loads(runner.canonical(first.next_rng))  # as stored in SQLite
    second = adapter.produce(first.next_cursor, state)
    assert [u.payload['draw'] for u in first.units + second.units] == [u.payload['draw'] for u in whole[:6]]


def test_counter_fixture_validates_its_own_config_and_caps():
    for bad in ({}, {'total_units': 65}, {'total_units': -1}, {'total_units': 1, 'batch_size': 0},
                {'total_units': 1, 'extra': 1}, {'total_units': 1, 'failed_indices': [1.5]},
                {'total_units': 1, 'unknown_total': 'yes'}):
        with pytest.raises(ValueError):
            adapters.CounterFixture().describe(bad)
