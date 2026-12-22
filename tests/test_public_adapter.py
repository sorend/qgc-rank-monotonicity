"""Public-graph adapter tests: plan, producer, coordinator runs, recovery, validation, cache poisoning.

The adapter is not registered in ``adapters.REGISTRY`` by this task, so every test registers
``public_adapter.FIXTURE_REGISTRATION`` (capped, tiny synthetic graphs written to pytest's tmp dir) or
``REGISTRATION`` (research, with a *fabricated* gate like ``tests/test_adapters.py``) in a monkeypatched copy of the
registry.  Registration is idempotent: it is skipped when the key is already registered.  No test touches the
network, ``research/gate`` or ``experiments/data``; these are infrastructure/adapter tests, not research results.
"""
import dataclasses
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import numpy as np
import pytest

from fuzzy_closeness import adapters, pilot, public_adapter, public_graphs as pg, runner
from test_adapters import write_gate
from test_runner_adapters import canon

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
FIXTURE = public_adapter.FIXTURE_REGISTRATION
RESEARCH = public_adapter.REGISTRATION


def settings():
    mk = pilot.make_setting
    return [mk({"family": "power", "p": "1"}, {"family": "harmonic"}),
            mk({"family": "power", "p": "2"}, {"family": "exponential", "delta": "1/2"}),
            mk({"family": "power", "p": "1/2"}, {"family": "harmonic"}),
            mk({"family": "step", "threshold": "1/2"}, {"family": "harmonic"})]


def tiny_graphs():
    import random
    rng = random.Random(5)
    a = pg.graph_from_pairs("dir-a", 12, [(u, v) for u in range(12) for v in range(12)
                                          if u != v and rng.random() < 0.15], True)
    b = pg.graph_from_pairs("und-b", 10, [(0, 1), (1, 2), (2, 3), (3, 0), (5, 6), (6, 7), (7, 8), (8, 5), (4, 5)],
                            False)
    c = pg.graph_from_pairs("scc-c", 9, [(i, (i + 1) % 9) for i in range(9)] + [(0, 4), (3, 7), (6, 1)], True)
    return [a, b, c]


def make_config(graphs, **extra):
    return {"graphs": [{"name": g.name, "sha256": g.sha256(), "n": g.n, "directed": g.directed} for g in graphs],
            "bfs_batch": 4, "settings": settings(), **extra}


@pytest.fixture
def world(tmp_path, monkeypatch):
    data = tmp_path / "data"
    (data / "graphs").mkdir(parents=True)
    monkeypatch.setattr(pg, "DATA_DIR", data)
    graphs = tiny_graphs()
    for g in graphs:
        (data / "graphs" / f"{g.name}.fcgg").write_bytes(g.to_bytes())
    registry = dict(adapters.REGISTRY)
    for reg in (FIXTURE, RESEARCH):
        adapters.register(reg, {})  # the descriptor itself is valid
        registry.setdefault(reg.key, reg)
    monkeypatch.setattr(adapters, "REGISTRY", registry)
    return type("World", (), {"data": data, "graphs": graphs, "config": make_config(graphs), "root": tmp_path / "runs"})


def run_all(world, run_id="a", config=None, kind="public-fixture"):
    path = runner.create_run(world.root, run_id, kind, config or world.config)
    runner.execute(path)
    return path


def loaded(path):
    run = runner.load_run2(path, False)
    adapter = public_adapter.PublicFixture()
    return adapter, adapter.describe(run["manifest"]["config"]), run["records"]


# --- plan, config, caps ---------------------------------------------------------------------------------------

def test_describe_freezes_the_plan_and_is_idempotent(world):
    adapter = public_adapter.PublicFixture()
    plan = adapter.describe(world.config)
    assert plan.total == 21 and plan.allow_unresolved and plan.initial_rng is None and plan.initial_cursor == {"next": 0}
    assert plan.config["rel_tol"] == pg.REL_TOL and plan.config["top_k"] == [10, 50, 100]
    assert plan.versions["profile"] == pg.PROFILE_VERSION and plan.versions["bfs_code"] == pg.CODE_VERSION
    assert public_adapter.PublicFixture().describe(plan.config).as_dict() == plan.as_dict()
    with pytest.raises(dataclasses.FrozenInstanceError):
        plan.total = 1
    default = public_adapter.PublicAdapter().describe({"graphs": world.config["graphs"]})
    assert default.config["settings"] == pg.analysis_settings() and default.total == 3 + 58 * 3
    assert public_adapter.PublicAdapter.CAPS is None


@pytest.mark.parametrize("change", [
    {"unknown": 1}, {"graphs": []}, {"bfs_batch": 0}, {"bfs_batch": True}, {"bfs_batch": 4097}, {"rel_tol": 1e-9},
    {"rel_tol": 1}, {"top_k": [50, 10]}, {"top_k": []}, {"top_k": [0]}, {"settings": []},
    {"settings": settings()[:1] * 2}, {"validation": {"x": 1}}, {"validation": {"seed": -1}},
    {"validation": {"sample_batches": 1.5}},
])
def test_invalid_configs_are_rejected(world, change):
    with pytest.raises(ValueError):
        public_adapter.PublicFixture().describe({**world.config, **change})


@pytest.mark.parametrize("entry", [
    {"name": "bad name", "sha256": "0" * 64, "n": 5, "directed": True},
    {"name": "x", "sha256": "ZZ", "n": 5, "directed": True},
    {"name": "x", "sha256": "0" * 64, "n": 1, "directed": True},
    {"name": "x", "sha256": "0" * 64, "n": 10 ** 6, "directed": True},
    {"name": "x", "sha256": "0" * 64, "n": 5, "directed": 1},
    {"name": "x", "sha256": "0" * 64, "n": 5},
])
def test_invalid_graph_entries_are_rejected(world, entry):
    with pytest.raises(ValueError):
        public_adapter.PublicFixture().describe({**world.config, "graphs": [entry]})
    dup = world.config["graphs"][:1] * 2
    with pytest.raises(ValueError):
        public_adapter.PublicFixture().describe({**world.config, "graphs": dup})


def test_fixture_caps_are_hard(world):
    big = {"name": "big", "sha256": "0" * 64, "n": 65, "directed": True}
    for config in ({**world.config, "graphs": [big]}, {**world.config, "graphs": world.config["graphs"] * 0 + [
            {**g, "name": f"g{i}"} for i, g in enumerate(world.config["graphs"] + world.config["graphs"][:2])]},
                   {**world.config, "settings": pg.analysis_settings()[:7]}):
        with pytest.raises(ValueError, match="cap"):
            public_adapter.PublicFixture().describe(config)
    assert FIXTURE.caps == public_adapter.PublicFixture.CAPS and FIXTURE.admission == "fixture"
    assert RESEARCH.admission == "research" and RESEARCH.caps is None
    for rel in RESEARCH.source_files:
        assert (ROOT / rel).is_file()
    with pytest.raises(ValueError, match="cap"):
        runner.create_run(world.root, "capped", "public-fixture", {**world.config, "graphs": [big]})
    assert not (world.root / "capped").exists()


# --- producer ----------------------------------------------------------------------------------------------------

def produce_all(adapter, plan):
    adapter.describe(plan.config)
    cursor, units = plan.initial_cursor, []
    while True:
        batch = adapter.produce(cursor, None)
        units.append(batch.units)
        cursor = batch.next_cursor
        if batch.exhausted:
            return units


def test_producer_is_deterministic_staged_and_attaches_the_verified_graph(world):
    plan = public_adapter.PublicFixture().describe(world.config)
    stages = produce_all(public_adapter.PublicFixture(), plan)
    again = produce_all(public_adapter.PublicFixture(), plan)
    assert [[u.key for u in s] for s in stages] == [[u.key for u in s] for s in again]
    assert [len(s) for s in stages] == [3, 4, 3, 4, 3, 4, 0]  # BFS batches then rankings, per graph, then exhaustion
    keys = [u.key for s in stages for u in s]
    assert len(set(keys)) == 21 == plan.total
    for unit in stages[0]:
        assert unit.payload["stage"] == "bfs" and unit.inputs[0].name == "graph"
        assert hashlib.sha256(unit.inputs[0].data).hexdigest() == unit.payload["graph_sha256"]
    assert {u.payload["stage"] for u in stages[1]} == {"rank"}
    assert [u.payload["setting"]["id"] for u in stages[1]] == [s["id"] for s in settings()]
    with pytest.raises(RuntimeError, match="not bound"):
        public_adapter.PublicFixture().produce({"next": 0}, None)


def test_producer_refuses_a_changed_or_missing_graph_file(world):
    adapter = public_adapter.PublicFixture()
    plan = adapter.describe(world.config)
    path = world.data / "graphs" / "dir-a.fcgg"
    good = path.read_bytes()
    path.write_bytes(good + b"\0")
    with pytest.raises(RuntimeError, match="frozen checksum"):
        adapter.produce(plan.initial_cursor, None)
    other = pg.graph_from_pairs("dir-a", 12, [(0, 1)], True)
    path.write_bytes(other.to_bytes())
    with pytest.raises(RuntimeError, match="frozen checksum"):
        adapter.produce(plan.initial_cursor, None)
    path.unlink()
    with pytest.raises(RuntimeError, match="fetch_public_graphs"):
        adapter.produce(plan.initial_cursor, None)
    path.write_bytes(good)
    assert len(adapter.produce(plan.initial_cursor, None).units) == 3


# --- the real adapter through the coordinator -------------------------------------------------------------------

def test_fixture_run_completes_and_validates_with_independent_recomputation(world):
    path = run_all(world)
    status = runner.status(path)
    assert status["state"] == "finished-unvalidated" and status["counts"].get("failed", 0) == 0
    assert status["counts"].get("done", 0) + status["counts"].get("unresolved", 0) == 21
    report = runner.validate(path, write_report=True)
    notes = report["adapter_validation"]["notes"]
    assert report["passed"] and runner.status(path)["state"] == "complete" and report["coverage"]["produced"] == 21
    assert notes["recompute_mode"] == "full" and notes["bfs_batches"] == 9 and notes["rank_units"] == 12
    assert notes["oracle_nodes"] == 31 and notes["graphs_full"] == 3
    adapter, plan, records = loaded(path)
    units = list(records.units)
    by_stage = {s: [u for u in units if u["payload"]["stage"] == s] for s in ("bfs", "rank")}
    assert len(by_stage["bfs"]) == 9 and len(by_stage["rank"]) == 12
    for graph in world.graphs:
        parts = [u["result"] for u in by_stage["bfs"] if u["result"]["graph"] == graph.name]
        profile = pg.compute_profile(graph, 4, use_cache=False)
        assert sum(p["reachable_pairs"] for p in parts) == int(
            sum(int(profile.counts[v, e - 1]) for v, e in enumerate(profile.ecc.tolist()) if e))
        ranks = [u["result"] for u in by_stage["rank"] if u["result"]["graph"] == graph.name]
        assert {r["profile_id"] for r in ranks} == {profile.profile_id}
        first = next(r for r in ranks if r["setting_id"] == "Q=power:1;g=harmonic")
        assert first["compare"]["linear_same_discount"]["identical_weak_order"] is True
        assert first["compare"]["harmonic_centrality"]["identical_weak_order"] is True
    runner.inspect(path)
    assert not adapter.validate(plan, records).errors


def result_files(path):
    return sorted(p.name for p in (path / "artifacts").iterdir() if p.name.endswith(("part.npz", "ranking.npz")))


@pytest.mark.parametrize("stop_after", [1, 2, 3, 5, 7, 9, 14, 20])
def test_pause_and_resume_equal_the_uninterrupted_run_even_without_caches(world, monkeypatch, stop_after):
    base = run_all(world, "base")
    shutil.rmtree(world.data / "cache")
    path = runner.create_run(world.root, "paused", "public-fixture", world.config)
    real, calls = public_adapter.PublicFixture.run_unit, [0]

    def run_unit(self, unit, hooks):
        outcome = real(self, unit, hooks)
        calls[0] += 1
        if calls[0] == stop_after:
            runner.request_pause(path)
        return outcome
    with monkeypatch.context() as m:
        m.setattr(public_adapter.PublicFixture, "run_unit", run_unit)
        runner.execute(path)
    assert runner.status(path)["state"] == "paused" and runner.status(path)["produced"] <= 21
    shutil.rmtree(world.data / "cache", ignore_errors=True)  # the cache is derived: recovery must not need it
    runner.execute(path)
    assert canon(path) == canon(base)
    assert runner.validate(path, write_report=True)["passed"]


def run_child(path, data, patch, expect=99):
    code = ("import os,sys\nfrom pathlib import Path\nfrom fuzzy_closeness import runner as r, adapters as a\n"
            "from fuzzy_closeness import public_adapter as pa, public_graphs as pg\n"
            "a.REGISTRY.setdefault(pa.FIXTURE_REGISTRATION.key, pa.FIXTURE_REGISTRATION)\n"
            f"pg.DATA_DIR = Path({str(data)!r})\n" + patch + "\nr.execute(sys.argv[1])\n")
    proc = subprocess.run([sys.executable, "-c", code, str(path)], env={**os.environ, "PYTHONPATH": str(SRC)},
                          capture_output=True, text=True, timeout=180)
    assert proc.returncode == expect, proc.stderr
    return proc


@pytest.mark.parametrize("kill_at", [2, 5, 11, 16])
def test_sigkill_style_exit_inside_a_unit_replays_only_that_unit(world, kill_at):
    base = run_all(world, "base")
    path = runner.create_run(world.root, "killed", "public-fixture", world.config)
    patch = ("real = pa.PublicFixture.run_unit\ncalls = [0]\n"
             "def run_unit(self, unit, hooks):\n    outcome = real(self, unit, hooks)\n    calls[0] += 1\n"
             f"    if calls[0] == {kill_at}: os._exit(99)\n    return outcome\npa.PublicFixture.run_unit = run_unit\n")
    run_child(path, world.data, patch)
    assert runner.status(path)["counts"].get("done", 0) + runner.status(path)["counts"].get("unresolved", 0) \
        == kill_at - 1
    runner.execute(path)
    assert canon(path) == canon(base)
    with runner.connection(path / "state.sqlite", True) as db:
        assert db.execute("select count(*) from units where attempts>1").fetchone()[0] == 1  # bounded replay: one unit
    assert runner.validate(path, write_report=True)["passed"]


def test_kill_during_graph_publication_never_runs_a_unit_without_its_durable_graph(world):
    base = run_all(world, "base")
    path = runner.create_run(world.root, "pub", "public-fixture", world.config)
    patch = ("real = r.publish\ncalls = [0]\n"
             "def publish(p, data, limit=None):\n    calls[0] += 1\n"
             "    if calls[0] == 3: os._exit(99)\n    return real(p, data, limit)\nr.publish = publish\n")
    run_child(path, world.data, patch)
    assert runner.status(path)["produced"] == 0  # no unit exists before its graph input is durable
    runner.execute(path)
    assert canon(path) == canon(base)


def test_stop_request_interrupts_a_running_bfs_unit_and_heartbeats(world):
    adapter = public_adapter.PublicFixture()
    plan = adapter.describe(world.config)
    unit = adapter.produce(plan.initial_cursor, None).units[0]
    view = adapters.UnitView(unit.key, unit.payload, {"graph": unit.inputs[0].data})
    beats = []
    with pytest.raises(adapters.Interrupted):
        adapter.run_unit(view, adapters.Hooks(lambda: beats.append(1), lambda: True))
    assert beats
    outcome = adapter.run_unit(view, adapters.Hooks(lambda: None, lambda: False))
    assert outcome.category == "done" and outcome.artifacts[0].name == "part.npz"
    tampered = adapters.UnitView(unit.key, unit.payload, {"graph": unit.inputs[0].data + b"x"})
    with pytest.raises(RuntimeError, match="graph input"):
        adapter.run_unit(tampered, adapters.Hooks(lambda: None, lambda: False))


def test_a_changed_graph_file_for_a_later_stage_stops_the_run_and_restoring_it_resumes(world, monkeypatch):
    base = run_all(world, "base")
    path = runner.create_run(world.root, "swap", "public-fixture", world.config)
    real, calls = public_adapter.PublicFixture.run_unit, [0]

    def run_unit(self, unit, hooks):
        outcome = real(self, unit, hooks)
        calls[0] += 1
        if calls[0] == 2:
            runner.request_pause(path)
        return outcome
    with monkeypatch.context() as m:
        m.setattr(public_adapter.PublicFixture, "run_unit", run_unit)
        runner.execute(path)
    target = world.data / "graphs" / "und-b.fcgg"
    good = target.read_bytes()
    target.write_bytes(pg.graph_from_pairs("und-b", 10, [(0, 1)], False).to_bytes())
    with pytest.raises(RuntimeError, match="frozen checksum"):
        runner.execute(path)
    assert runner.status(path)["state"] == "failed" and "frozen checksum" in runner.status(path)["failure"]
    target.write_bytes(good)
    runner.execute(path)
    assert canon(path) == canon(base)


def test_tampered_committed_artifact_or_input_is_detected_by_the_coordinator_and_validate(world):
    path = run_all(world, "t")
    runner.validate(path, write_report=True)
    part = next(p for p in (path / "artifacts").iterdir() if p.name.endswith("part.npz"))
    original = part.read_bytes()
    part.write_bytes(original[:-3] + bytes([original[-3] ^ 1]) + original[-2:])
    with pytest.raises(RuntimeError):
        runner.inspect(path)
    report = runner.validate(path)
    assert not report["passed"]
    part.write_bytes(original)
    runner.inspect(path)
    graph = next(p for p in (path / "inputs").iterdir() if not p.name.startswith("."))
    saved = graph.read_bytes()
    graph.write_bytes(saved + b"\0")
    with pytest.raises(RuntimeError):
        runner.inspect(path)
    graph.write_bytes(saved)
    runner.inspect(path)


def doctored(records, position, **changes):
    units = list(records.units)
    unit = dict(units[position])
    unit.update(changes)
    units[position] = unit
    return dataclasses.replace(records, units=tuple(units))


def test_validate_and_recompute_catch_forged_records(world):
    path = run_all(world, "f")
    adapter, plan, records = loaded(path)
    assert not adapter.validate(plan, records).errors and not adapter.recompute(plan, records).errors
    units = list(records.units)
    bfs, rank = next(i for i, u in enumerate(units) if u["payload"]["stage"] == "bfs"), \
        next(i for i, u in enumerate(units) if u["payload"]["stage"] == "rank")
    # the profile identity of a ranking is bound to the committed BFS digests
    forged = {**units[bfs]["result"], "batch_digest": "0" * 64}
    assert any("profile identity" in e for e in adapter.validate(plan, doctored(records, bfs, result=forged)).errors)
    assert adapter.recompute(plan, doctored(records, bfs, result=forged)).errors
    rank_result = {**units[rank]["result"], "profile_id": "1" * 64}
    assert adapter.validate(plan, doctored(records, rank, result=rank_result)).errors
    tau = json.loads(json.dumps(units[rank + 1]["result"]))
    tau["compare"]["closeness_wf"]["tau_b"] = 0.123
    assert not adapter.validate(plan, doctored(records, rank + 1, result=tau)).errors  # structurally plausible...
    assert any("independent re-evaluation" in e
               for e in adapter.recompute(plan, doctored(records, rank + 1, result=tau)).errors)  # ...but wrong
    assert adapter.validate(plan, doctored(records, rank, key="0" * 64)).errors
    assert adapter.validate(plan, doctored(records, rank, payload={**units[rank]["payload"], "n": 99})).errors
    bad_ref = [{**a, "sha256": "2" * 64} if a["name"] == "ranking.npz" else a for a in units[rank]["artifacts"]]
    assert adapter.validate(plan, doctored(records, rank, artifacts=bad_ref)).errors
    p1 = next(i for i, u in enumerate(units) if u["payload"].get("setting", {}).get("id") == "Q=power:1;g=harmonic")
    broken = json.loads(json.dumps(units[p1]["result"]))
    broken["compare"]["linear_same_discount"]["tau_b"] = 0.9
    broken["compare"]["linear_same_discount"]["identical_weak_order"] = False
    assert any("linear control" in e for e in adapter.validate(plan, doctored(records, p1, result=broken)).errors)
    short = dataclasses.replace(records, units=records.units[:-1])
    assert adapter.validate(plan, short).errors  # exhausted but incomplete
    for cursor, rng in (({"next": 5}, None), ({"next": "6"}, None), (None, None), ({"next": 6}, [1])):
        assert adapter.validate(plan, dataclasses.replace(records, cursor=cursor, rng=rng)).errors
    assert adapter.recompute(plan, dataclasses.replace(records, read_input=None)).errors


def test_a_forged_but_self_consistent_cache_is_caught_by_the_profile_identity(world):
    """The cache is only a speed-up.  A forged full-profile cache that passes its own checks changes the ranking
    results, but their profile identity no longer matches the committed BFS batches."""
    graph = world.graphs[0]
    honest = pg.compute_profile(graph, 4, use_cache=False)
    counts = honest.counts.copy()
    row = int(np.argmax(honest.ecc))
    counts[row, 0] = max(0, int(counts[row, 0]) - 1)
    ecc = honest.ecc.copy()
    digests = tuple(pg.batch_digest(counts[lo:hi], ecc[lo:hi]) for lo, hi in pg.batch_ranges(graph.n, 4))
    forged = pg.Profile(graph.n, counts, ecc, digests, pg.profile_id(graph.sha256(), graph.n, 4, list(digests)))
    pg.store_cached_profile(graph.sha256(), forged, 4)
    assert pg.load_cached_profile(graph.sha256(), graph.n, 4).profile_id == forged.profile_id  # passes its own checks
    path = run_all(world, "poison")
    adapter, plan, records = loaded(path)
    errors = adapter.validate(plan, records).errors
    assert any("profile identity" in e for e in errors), errors
    assert adapter.recompute(plan, records).errors
    assert not runner.validate(path, write_report=True)["passed"]
    assert runner.status(path)["state"] == "finished-unvalidated"


def test_cache_key_rejects_a_changed_graph_in_a_full_run(world):
    first = run_all(world, "one")
    stale = sorted(p.name for p in (world.data / "cache" / "profile").iterdir())
    altered = pg.graph_from_pairs("dir-a", 12, [(u, (u + 1) % 12) for u in range(12)] + [(0, 6)], True)
    (world.data / "graphs" / "dir-a.fcgg").write_bytes(altered.to_bytes())
    config = make_config([altered, *world.graphs[1:]])
    second = run_all(world, "two", config=config)
    adapter, plan, records = loaded(second)
    fresh = pg.compute_profile(altered, 4, use_cache=False)
    ranks = [u["result"] for u in records.units if u["payload"]["stage"] == "rank" and u["payload"]["graph"] == "dir-a"]
    assert {r["profile_id"] for r in ranks} == {fresh.profile_id}
    assert len(list((world.data / "cache" / "profile").iterdir())) == len(stale) + 1  # a new key, the old one untouched
    assert runner.validate(second, write_report=True)["passed"] and runner.validate(first, write_report=True)["passed"]


def test_unresolved_ambiguity_is_a_visible_outcome_not_a_failure_or_a_silent_order(world, monkeypatch):
    monkeypatch.setattr(pg, "REL_TOL", 0.3)  # a coarse tolerance forces ambiguous clusters in the float-only setting
    config = {**world.config, "rel_tol": 0.3}
    path = run_all(world, "amb", config=config)
    status = runner.status(path)
    assert status["counts"].get("unresolved", 0) >= 3 and status["counts"].get("failed", 0) == 0
    report = runner.validate(path, write_report=True)
    assert report["passed"] and report["adapter_validation"]["notes"]["unresolved_units"] >= 3
    adapter, plan, records = loaded(path)
    for u in records.units:
        if u["payload"]["stage"] != "rank":
            continue
        margins = u["result"]["margins"]
        exact = u["result"]["arithmetic"] == "exact-rational"
        assert (u["state"] == "unresolved") == bool(margins["ambiguous_unresolved"])
        assert not (exact and margins["ambiguous_unresolved"])  # exact settings resolve every ambiguous pair
        if u["state"] == "unresolved":
            assert u["reason"] and u["result"]["ties"]["ambiguous_pair_fraction"] > 0


def test_sampled_recompute_for_large_graphs(world):
    config = make_config(world.graphs, validation={"full_graph_max_n": 5, "sample_batches": 1, "sample_nodes": 2,
                                                   "sample_settings": 2, "seed": 3})
    path = run_all(world, "sampled", config=config)
    report = runner.validate(path, write_report=True)
    notes = report["adapter_validation"]["notes"]
    assert report["passed"] and notes["recompute_mode"] == "sampled" and notes["graphs_sampled"] == 3
    assert notes["bfs_batches"] == 3 and notes["rank_units"] == 6 and notes["oracle_nodes"] == 6


def test_research_registration_through_the_coordinator_with_a_fabricated_gate(world, tmp_path, monkeypatch):
    gate = tmp_path / "gate"
    monkeypatch.setattr(adapters, "GATE_DIR", gate)
    with pytest.raises(runner.AdmissionRefused):
        runner.create_run(world.root, "r", "public-graphs", world.config)
    write_gate(gate, RESEARCH)  # fabricated: plumbing only, never evidence for the real gate
    path = runner.create_run(world.root, "r", "public-graphs", world.config)
    manifest = json.loads((path / "manifest.json").read_text())
    assert manifest["adapter"]["kind"] == "research" and manifest["adapter"]["caps"] is None
    assert manifest["adapter"]["checkpoint_schema"] == public_adapter.CHECKPOINT_SCHEMA
    assert manifest["plan"]["total"] == 21 and manifest["admission"]["decision_id"] == "fabricated-core"
    for rel in RESEARCH.source_files:
        assert len(manifest["sources"][rel]) == 64
    runner.execute(path)
    assert runner.validate(path, write_report=True)["passed"] and runner.status(path)["state"] == "complete"
    fixture = run_all(world, "fx")
    # research and fixture runs of the same config produce identical scientific rows (kinds differ only in admission)
    assert canon(path) == canon(fixture)
