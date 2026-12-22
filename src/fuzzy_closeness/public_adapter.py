"""Research adapter for S5.3-S5.4: exact incoming reach profiles and ranking analysis of public graphs.

The coordinator in ``runner.py`` owns every durable write.  This adapter only describes a plan, produces
units, runs one unit and validates durable records.  It is **not registered here**: ``REGISTRATION``
(research) and ``FIXTURE_REGISTRATION`` (capped, tiny synthetic graphs) are ready-to-register objects, see
``research/s5-public-notes.md`` for the exact edits.

Units, in production order, per graph of the frozen config:

1. ``bfs``: one batch of scored nodes ``[start, stop)``.  The graph (canonical bytes, checksum-verified) is a
   durable *input* of the unit; the published artifact ``part.npz`` holds the batch's cumulative reach rows.
   Bounded replay: one batch.
2. ``rank``: one (graph, setting).  The graph is again the input; the reach profile comes from validated
   caches (full profile, else part caches, else a fresh BFS).  The artifact ``ranking.npz`` holds the node
   levels and float scores.  Bounded replay: one setting.

The producer emits a stage only after every unit of the previous stage committed (the coordinator calls it
when its queue is empty), so a ranking unit always follows all BFS units of its graph.
"""
from __future__ import annotations

import hashlib
import re
from typing import Iterator

import numpy as np

from . import adapters, pilot, public_graphs as pg
from .adapters import (Adapter, ArtifactDraft, Batch, Hooks, Interrupted, Outcome, Plan, Records, Registration,
                       Report, Unit, UnitView, canonical, digest)

ADAPTER_ID = "public-graphs"
FIXTURE_ID = "public-fixture"
RESULT_VERSION = "fcg-public-result-1"
UNIT_KEY_VERSION = "fcg-public-adapter-unit-1"
CHECKPOINT_SCHEMA = "public-graphs-ckpt-1"
MAX_REPORTED_ERRORS = adapters.MAX_REPORTED_ERRORS
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
KEYS = {"graphs", "bfs_batch", "settings", "top_k", "rel_tol", "validation"}
VALIDATION_KEYS = {"seed", "full_graph_max_n", "sample_batches", "sample_nodes", "sample_settings"}


def _bounded_int(value, lo, hi, name):
    if type(value) is not int or not lo <= value <= hi:
        raise ValueError(f"{name} must be an integer in [{lo}, {hi}]")
    return value


class PublicAdapter(Adapter):
    ADAPTER_ID = ADAPTER_ID
    CAPS: dict | None = None
    _cfg: dict | None = None
    _context_key = None
    _context = None

    # -- config and plan -------------------------------------------------------------------------
    def _check_caps(self, cfg: dict, total: int) -> None:
        """Overridden by the capped fixture."""

    def _normalize(self, config: dict) -> dict:
        if not isinstance(config, dict) or set(config) - KEYS or "graphs" not in config:
            raise ValueError("invalid public-graphs config keys")
        graphs = config["graphs"]
        if not isinstance(graphs, list) or not graphs:
            raise ValueError("graphs must be a nonempty list")
        seen, norm = set(), []
        for g in graphs:
            if (not isinstance(g, dict) or set(g) != {"name", "sha256", "n", "directed"}
                    or not isinstance(g["name"], str) or not adapters.NAME.fullmatch(g["name"])
                    or not isinstance(g["sha256"], str) or not HEX64.fullmatch(g["sha256"])
                    or type(g["directed"]) is not bool or g["name"] in seen):
                raise ValueError("invalid or duplicate graph entry")
            _bounded_int(g["n"], 2, pg.MAX_PANEL_NODES, "graph n")
            seen.add(g["name"])
            norm.append({k: g[k] for k in ("name", "sha256", "n", "directed")})
        batch = _bounded_int(config.get("bfs_batch", 512), 1, 4096, "bfs_batch")
        raw_settings = config.get("settings")
        settings = [pilot.normalize_setting(s)
                    for s in (pg.analysis_settings() if raw_settings is None else raw_settings)]
        if not settings or len({s["id"] for s in settings}) != len(settings):
            raise ValueError("settings must be a nonempty list without duplicates")
        top_k = config.get("top_k", list(pg.TOP_K))
        if (not isinstance(top_k, list) or not top_k or any(type(k) is not int or k < 1 for k in top_k)
                or top_k != sorted(set(top_k))):
            raise ValueError("top_k must be a strictly increasing list of positive integers")
        tol = config.get("rel_tol", pg.REL_TOL)
        if type(tol) is not float or tol != pg.REL_TOL:
            raise ValueError("rel_tol must equal public_graphs.REL_TOL")
        raw_val = config.get("validation", {})
        if not isinstance(raw_val, dict) or set(raw_val) - VALIDATION_KEYS:
            raise ValueError("invalid validation config")
        val = {"seed": _bounded_int(raw_val.get("seed", 0), 0, 2**63 - 1, "seed"),
               "full_graph_max_n": _bounded_int(raw_val.get("full_graph_max_n", 1500), 0, pg.MAX_PANEL_NODES,
                                                "full_graph_max_n"),
               "sample_batches": _bounded_int(raw_val.get("sample_batches", 2), 0, 1000, "sample_batches"),
               "sample_nodes": _bounded_int(raw_val.get("sample_nodes", 100), 0, 10_000, "sample_nodes"),
               "sample_settings": _bounded_int(raw_val.get("sample_settings", 3), 0, 1000, "sample_settings")}
        return {"graphs": norm, "bfs_batch": batch, "settings": settings, "top_k": top_k, "rel_tol": tol,
                "validation": val}

    @staticmethod
    def _total(cfg: dict) -> int:
        return sum(len(pg.batch_ranges(g["n"], cfg["bfs_batch"])) + len(cfg["settings"]) for g in cfg["graphs"])

    def describe(self, config):
        cfg = self._normalize(config)
        total = self._total(cfg)
        self._check_caps(cfg, total)
        self._cfg, self._context_key, self._context = cfg, None, None
        return Plan(config=cfg, total=total, key_scheme=UNIT_KEY_VERSION, initial_cursor={"next": 0},
                    initial_rng=None, allow_unresolved=True,
                    max_replay="one BFS batch of scored nodes or one (graph, setting) ranking",
                    rng_algorithm=None,
                    versions={"preprocessing": pg.PREPROCESSING_VERSION, "graph_format": pg.GRAPH_FORMAT,
                              "profile": pg.PROFILE_VERSION, "ranking": pg.RANKING_VERSION,
                              "result": RESULT_VERSION, "unit_key": UNIT_KEY_VERSION,
                              "bfs_code": pg.CODE_VERSION})

    # -- deterministic unit specifications -----------------------------------------------------------
    def _need_cfg(self) -> dict:
        if self._cfg is None:
            raise RuntimeError("adapter is not bound to a plan; call describe first")
        return self._cfg

    def _specs(self, cfg: dict, stage_index: int) -> Iterator[tuple[str, dict, str]]:
        """(stage, payload, key) for stage ``stage_index`` (even: BFS of graph//2, odd: its rankings)."""
        g = cfg["graphs"][stage_index // 2]
        base = {"graph": g["name"], "graph_sha256": g["sha256"], "n": g["n"], "directed": g["directed"],
                "bfs_batch": cfg["bfs_batch"]}
        common = {"v": UNIT_KEY_VERSION, "graph_sha256": g["sha256"], "prep": pg.PREPROCESSING_VERSION,
                  "profile": pg.PROFILE_VERSION, "ranking": pg.RANKING_VERSION, "batch": cfg["bfs_batch"]}
        if stage_index % 2 == 0:
            for lo, hi in pg.batch_ranges(g["n"], cfg["bfs_batch"]):
                yield ("bfs", {"stage": "bfs", **base, "start": lo, "stop": hi},
                       digest(canonical({**common, "stage": "bfs", "start": lo, "stop": hi}).encode()))
        else:
            for setting in cfg["settings"]:
                yield ("rank", {"stage": "rank", **base, "setting": setting},
                       digest(canonical({**common, "stage": "rank", "setting": setting["id"],
                                         "top_k": cfg["top_k"], "rel_tol": cfg["rel_tol"]}).encode()))

    def _expected(self, cfg: dict) -> Iterator[tuple[str, dict, str]]:
        for stage_index in range(2 * len(cfg["graphs"])):
            yield from self._specs(cfg, stage_index)

    # -- producer --------------------------------------------------------------------------------
    @staticmethod
    def _graph_bytes(entry: dict) -> bytes:
        path = pg.data_dir() / "graphs" / f"{entry['name']}.fcgg"
        try:
            data = path.read_bytes()
        except OSError as exc:
            raise RuntimeError(f"preprocessed graph {path} unavailable ({exc.strerror or exc}); "
                               "run experiments/fetch_public_graphs.py") from None
        if digest(data) != entry["sha256"]:
            raise RuntimeError(f"preprocessed graph {entry['name']} does not match the frozen checksum")
        graph = pg.graph_from_bytes(entry["name"], data)
        if graph.n != entry["n"] or graph.directed != entry["directed"]:
            raise RuntimeError(f"graph {entry['name']} differs from its frozen node count or direction")
        return data

    def produce(self, cursor, rng_state):
        cfg = self._need_cfg()
        stage_index = cursor["next"]
        if stage_index >= 2 * len(cfg["graphs"]):
            return Batch((), cursor, rng_state, True)
        data = self._graph_bytes(cfg["graphs"][stage_index // 2])
        units = tuple(Unit(key, payload, (ArtifactDraft("graph", data),))
                      for _, payload, key in self._specs(cfg, stage_index))
        return Batch(units, {"next": stage_index + 1}, rng_state, False)

    # -- running units ---------------------------------------------------------------------------
    @staticmethod
    def _tick(hooks: Hooks):
        def tick():
            hooks.heartbeat()
            if hooks.stop_requested():
                raise Interrupted("stop requested")
        return tick

    @staticmethod
    def _decode_input(payload: dict, data: bytes) -> pg.PublicGraph:
        if digest(data) != payload["graph_sha256"]:
            raise RuntimeError("graph input does not match its recorded checksum")
        graph = pg.graph_from_bytes(payload["graph"], data)
        if graph.n != payload["n"] or graph.directed != payload["directed"]:
            raise RuntimeError("graph input differs from the unit's node count or direction")
        return graph

    @staticmethod
    def bfs_result(payload: dict, counts, ecc, part_digest: str, data: bytes) -> dict:
        reach = int(sum(int(counts[i, e - 1]) for i, e in enumerate(ecc.tolist()) if e))
        return {"result_version": RESULT_VERSION, "stage": "bfs", "graph": payload["graph"],
                "graph_sha256": payload["graph_sha256"], "n": payload["n"], "start": payload["start"],
                "stop": payload["stop"], "width": int(counts.shape[1]),
                "max_ecc": int(ecc.max()) if ecc.size else 0, "reachable_pairs": reach,
                "zero_reach_nodes": int(np.sum(ecc == 0)), "batch_digest": part_digest,
                "part_sha256": digest(data), "part_bytes": len(data)}

    def _run_bfs(self, payload: dict, graph: pg.PublicGraph, hooks: Hooks) -> Outcome:
        lo, hi, sha = payload["start"], payload["stop"], payload["graph_sha256"]
        path = pg.part_cache_path(sha, payload["bfs_batch"], lo)
        part = None
        if path.exists():
            try:
                part = pg.read_part(path.read_bytes(), sha, graph.n, lo, hi)
            except (ValueError, OSError):
                part = None
        if part is None:
            part = pg.compute_part(graph, sha, lo, hi, tick=self._tick(hooks))
            pg.write_atomic(path, pg.part_bytes(sha, graph.n, lo, hi, *part))
        counts, ecc, part_digest = part
        data = pg.part_bytes(sha, graph.n, lo, hi, counts, ecc, part_digest)
        return Outcome("done", self.bfs_result(payload, counts, ecc, part_digest, data),
                       (ArtifactDraft("part.npz", data),))

    def _profile_context(self, payload: dict, graph: pg.PublicGraph, hooks: Hooks) -> pg.GraphContext:
        cfg = self._need_cfg()
        key = (payload["graph_sha256"], cfg["bfs_batch"], tuple(cfg["top_k"]))
        if self._context_key != key:
            profile = pg.compute_profile(graph, cfg["bfs_batch"], use_cache=True, tick=self._tick(hooks))
            self._context = pg.GraphContext(graph.name, payload["graph_sha256"], profile, tuple(cfg["top_k"]),
                                            cfg["rel_tol"])
            self._context_key = key
        return self._context

    @staticmethod
    def rank_result(result: dict, arrays: dict) -> tuple[dict, bytes]:
        meta = {"kind": "ranking", "graph": result["graph_sha256"], "profile_id": result["profile_id"],
                "setting_id": result["setting_id"], "version": pg.RANKING_VERSION}
        data = pg.pack_arrays(arrays, meta)
        out = {"result_version": RESULT_VERSION, "stage": "rank", **result, "ranking_sha256": digest(data),
               "ranking_bytes": len(data)}
        return out, data

    def run_unit(self, unit: UnitView, hooks: Hooks) -> Outcome:
        payload = unit.payload
        graph = self._decode_input(payload, unit.inputs["graph"])
        if payload["stage"] == "bfs":
            return self._run_bfs(payload, graph, hooks)
        context = self._profile_context(payload, graph, hooks)
        result, arrays = context.evaluate(payload["setting"])
        out, data = self.rank_result(result, arrays)
        unresolved = out["margins"]["ambiguous_unresolved"]
        reason = (f"{unresolved} adjacent class pairs closer than rel_tol={out['rel_tol']} stay ambiguous in a "
                  "float-only setting (merged into tie groups and reported)") if unresolved else None
        return Outcome("unresolved" if unresolved else "done", out, (ArtifactDraft("ranking.npz", data),), reason)

    # -- validation ------------------------------------------------------------------------------
    def validate(self, plan: Plan, records: Records) -> Report:
        """Cheap structural check: deterministic keys and payloads, input and artifact identities, cursor,
        BFS coverage per graph, ranking profile identity against the committed BFS digests, invariants."""
        cfg = self._cfg = plan.config
        errors, notes = [], {"bfs_units": 0, "rank_units": 0, "unresolved_units": 0}
        total = self._total(cfg)
        count = len(records.units)
        if count > total:
            errors.append("more units than the frozen plan allows")
        boundaries, running = [0], 0
        for stage_index in range(2 * len(cfg["graphs"])):
            running += sum(1 for _ in self._specs(cfg, stage_index))
            boundaries.append(running)
        if count not in boundaries:
            errors.append("committed unit count does not end on a stage boundary")
        elif records.cursor != {"next": boundaries.index(count)}:
            errors.append("producer cursor differs from the committed units")
        if records.rng is not None:
            errors.append("public-graphs producer carries no RNG state")
        digests: dict = {}
        profile_ids: dict = {}
        graph_info = {g["name"]: g for g in cfg["graphs"]}
        for position, (record, (stage, payload, key)) in enumerate(zip(records.units, self._expected(cfg))):
            if len(errors) >= MAX_REPORTED_ERRORS:
                errors.append("further errors omitted")
                break
            refs = {i["name"]: i["sha256"] for i in record["inputs"]}
            if record["key"] != key or record["payload"] != payload or refs != {"graph": payload["graph_sha256"]}:
                errors.append(f"unit {position} differs from the deterministic source")
                continue
            if record["state"] not in ("done", "unresolved"):
                continue
            result = record["result"]
            named = {a["name"]: a for a in record["artifacts"]}
            problem = self._check_result(stage, payload, result, named, record["state"])
            if problem:
                errors.append(f"unit {position}: {problem}")
                continue
            notes["unresolved_units"] += record["state"] == "unresolved"
            if stage == "bfs":
                notes["bfs_units"] += 1
                digests.setdefault(payload["graph"], {})[payload["start"]] = result["batch_digest"]
            else:
                notes["rank_units"] += 1
                profile_ids.setdefault(payload["graph"], set()).add(result["profile_id"])
        if records.exhausted and count != total:
            errors.append("source exhausted with the wrong number of units")
        for name, ids in profile_ids.items():
            entry = graph_info[name]
            ranges = pg.batch_ranges(entry["n"], cfg["bfs_batch"])
            have = digests.get(name, {})
            if len(ids) != 1:
                errors.append(f"graph {name}: ranking units disagree on the profile identity")
            elif [lo for lo, _ in ranges if lo not in have]:
                errors.append(f"graph {name}: ranking units exist without complete BFS coverage")
            elif ids != {pg.profile_id(entry["sha256"], entry["n"], cfg["bfs_batch"], [have[lo] for lo, _ in ranges])}:
                errors.append(f"graph {name}: ranking profile identity differs from the committed BFS batches")
        return Report(tuple(errors), notes)

    @staticmethod
    def _check_result(stage: str, payload: dict, result, named: dict, state: str) -> str | None:
        if (not isinstance(result, dict) or result.get("result_version") != RESULT_VERSION
                or result.get("stage") != stage):
            return "malformed result"
        if result.get("graph") != payload["graph"] or result.get("graph_sha256") != payload["graph_sha256"]:
            return "result belongs to another graph"
        if stage == "bfs":
            ref = named.get("part.npz")
            if (result.get("start") != payload["start"] or result.get("stop") != payload["stop"] or ref is None
                    or ref["sha256"] != result.get("part_sha256") or ref["size"] != result.get("part_bytes")
                    or not isinstance(result.get("batch_digest"), str) or state != "done"):
                return "BFS result inconsistent with its artifact or batch"
            if not 0 <= result.get("reachable_pairs", -1) <= (payload["stop"] - payload["start"]) * (payload["n"] - 1):
                return "BFS reachable-pair count out of range"
            return None
        ref = named.get("ranking.npz")
        setting = payload["setting"]
        margins, ties = result.get("margins"), result.get("ties")
        if (result.get("setting_id") != setting["id"] or ref is None or ref["sha256"] != result.get("ranking_sha256")
                or ref["size"] != result.get("ranking_bytes")
                or result.get("arithmetic") != ("exact-rational" if pg.is_exact(setting) else "float-tolerance")
                or not isinstance(margins, dict) or not isinstance(ties, dict)):
            return "ranking result inconsistent with its artifact or setting"
        if (state == "unresolved") != bool(margins.get("ambiguous_unresolved")):
            return "outcome category differs from the unresolved-pair count"
        if pg.is_exact(setting) and margins.get("ambiguous_unresolved"):
            return "an exact-rational setting left ambiguous pairs unresolved"
        if not all(0 <= ties.get(k, -1) <= 1
                   for k in ("certain_pair_fraction", "ambiguous_pair_fraction", "merged_pair_fraction")):
            return "tie fractions out of range"
        for name, cmp in (result.get("compare") or {}).items():
            tau = cmp.get("tau_b") if isinstance(cmp, dict) else 2
            if tau is not None and not -1 - 1e-9 <= tau <= 1 + 1e-9:
                return f"tau_b of {name} out of range"
        q = setting["quantifier"]
        if q["family"] == "power" and q["p"] == "1":
            lin = result["compare"]["linear_same_discount"]
            if lin["tau_b"] not in (1.0, None) or not lin["identical_weak_order"]:
                return "power p=1 does not reproduce its linear control"
        return None

    # -- independent recomputation ---------------------------------------------------------------
    @staticmethod
    def _sampled(items: list, k: int, seed: int, label: str) -> list:
        ranked = sorted(items, key=lambda x: hashlib.sha256(f"{seed}:{label}:{x}".encode()).digest())
        return sorted(ranked[: min(k, len(items))])

    def recompute(self, plan: Plan, records: Records) -> Report:
        """Independent re-evaluation.  Graphs with at most ``full_graph_max_n`` nodes: every BFS batch, the
        profile of every node from the NetworkX oracle (library BFS, no SciPy, no cache) and every ranking
        unit.  Larger graphs: ``sample_batches`` BFS batches per graph (plus a sampled-node oracle) and
        ``sample_settings`` ranking units from a freshly recomputed, cache-free profile.  Committed
        artifacts are compared by checksum; results by canonical bytes."""
        cfg = self._cfg = plan.config
        if records.read_input is None:
            return Report(("no input reader: persisted graphs cannot be re-read",))
        errors, counts = [], {"bfs_batches": 0, "rank_units": 0, "graphs_full": 0, "graphs_sampled": 0,
                              "oracle_nodes": 0}
        by_graph: dict = {}
        for position, record in enumerate(records.units):
            if record["state"] in ("done", "unresolved"):
                by_graph.setdefault(record["payload"]["graph"], []).append((position, record))
        for entry in cfg["graphs"]:
            if len(errors) >= MAX_REPORTED_ERRORS:
                errors.append("further errors omitted")
                break
            items = by_graph.get(entry["name"], [])
            if not items:
                continue
            try:
                graph = self._decode_input(items[0][1]["payload"], records.read_input(items[0][1]["inputs"][0]))
            except Exception as exc:
                errors.append(f"graph {entry['name']}: persisted input unusable: {type(exc).__name__}: {exc}")
                continue
            full = graph.n <= cfg["validation"]["full_graph_max_n"]
            counts["graphs_full" if full else "graphs_sampled"] += 1
            self._recompute_graph(cfg, graph, items, full, errors, counts)
        return Report(tuple(errors), {"recompute_mode": "sampled" if counts["graphs_sampled"] else "full", **counts})

    @staticmethod
    def _compare(record, position, result, data, name, errors) -> bool:
        artifact = next((a for a in record["artifacts"] if a["name"] == name), None)
        if (canonical(result) != canonical(record["result"]) or artifact is None
                or artifact["sha256"] != digest(data) or artifact["size"] != len(data)):
            errors.append(f"unit {position} differs from independent re-evaluation")
            return False
        return True

    def _recompute_graph(self, cfg, graph, items, full, errors, counts):
        val, sha, batch = cfg["validation"], graph.sha256(), cfg["bfs_batch"]
        bfs = [(p, r) for p, r in items if r["payload"]["stage"] == "bfs"]
        rank = [(p, r) for p, r in items if r["payload"]["stage"] == "rank"]
        starts = [r["payload"]["start"] for _, r in bfs]
        chosen = set(starts if full else self._sampled(starts, val["sample_batches"], val["seed"], f"bfs:{sha}"))
        matrix, nxg = graph.incoming_csr(), graph.to_networkx()
        for position, record in bfs:
            payload = record["payload"]
            lo, hi = payload["start"], payload["stop"]
            if lo not in chosen:
                continue
            part_counts, ecc, part_digest = pg.compute_part(graph, sha, lo, hi, matrix)
            data = pg.part_bytes(sha, graph.n, lo, hi, part_counts, ecc, part_digest)
            if self._compare(record, position, self.bfs_result(payload, part_counts, ecc, part_digest, data),
                             data, "part.npz", errors):
                counts["bfs_batches"] += 1
            nodes = list(range(lo, hi)) if full else self._sampled(
                list(range(lo, hi)), val["sample_nodes"], val["seed"], f"nodes:{sha}:{lo}")
            counts["oracle_nodes"] += len(nodes)
            errors.extend(f"graph {graph.name}: {b}"
                          for b in pg.oracle_check(nxg, part_counts, ecc, nodes, first=lo)[:5])
        if not rank:
            return
        if full:
            wanted = rank
        else:
            ids = set(self._sampled([r["payload"]["setting"]["id"] for _, r in rank], val["sample_settings"],
                                    val["seed"], f"rank:{sha}"))
            wanted = [pr for pr in rank if pr[1]["payload"]["setting"]["id"] in ids]
        if not wanted:
            return
        context = pg.GraphContext(graph.name, sha, self._fresh_profile(graph, nxg, batch, full),
                                  tuple(cfg["top_k"]), cfg["rel_tol"])
        for position, record in wanted:
            result, arrays = context.evaluate(record["payload"]["setting"])
            out, data = self.rank_result(result, arrays)
            if self._compare(record, position, out, data, "ranking.npz", errors):
                counts["rank_units"] += 1

    @staticmethod
    def _fresh_profile(graph, nxg, batch, full) -> pg.Profile:
        """Profile for the recomputed rankings: the NetworkX oracle for every node of a full graph, a cache-free
        SciPy BFS (the batched path itself) for sampled graphs."""
        if not full:
            return pg.compute_profile(graph, batch, use_cache=False)
        sha, parts = graph.sha256(), []
        for lo, hi in pg.batch_ranges(graph.n, batch):
            rows = [pg.oracle_counts(nxg, v) for v in range(lo, hi)]
            width = max((d for d, _ in rows), default=0)
            counts = np.zeros((hi - lo, width), dtype=pg._dtype(graph.n))
            for i, (d, ref) in enumerate(rows):
                if d:
                    counts[i, :d] = ref
                    counts[i, d:] = ref[-1]
            ecc = np.array([d for d, _ in rows], dtype=np.int64)
            parts.append((counts, ecc, pg.batch_digest(counts, ecc)))
        return pg.assemble_profile(sha, graph.n, batch, parts)


class PublicFixture(PublicAdapter):
    """Capped infrastructure variant for runtime tests: a few tiny synthetic graphs and settings."""

    ADAPTER_ID = FIXTURE_ID
    CAPS = {"max_units": 200, "max_artifact_bytes": 1 << 20, "max_graphs": 4, "max_nodes": 64, "max_settings": 6}

    def _check_caps(self, cfg, total):
        c = self.CAPS
        if (total > c["max_units"] or len(cfg["graphs"]) > c["max_graphs"] or len(cfg["settings"]) > c["max_settings"]
                or any(g["n"] > c["max_nodes"] for g in cfg["graphs"])):
            raise ValueError("public-fixture hard size cap exceeded")


PUBLIC_FILES = ("src/fuzzy_closeness/adapters.py", "src/fuzzy_closeness/pilot.py", "src/fuzzy_closeness/scores.py",
                "src/fuzzy_closeness/diagnostics.py", "src/fuzzy_closeness/certificates.py",
                "src/fuzzy_closeness/adapter_gate.py", "src/fuzzy_closeness/public_graphs.py",
                "src/fuzzy_closeness/public_adapter.py")
CAPABILITIES = ("dynamic-producer", "durable-inputs", "transactional-results")

REGISTRATION = Registration(ADAPTER_ID, "1", adapters.CONTRACT_VERSION, "research", PublicAdapter,
                            CHECKPOINT_SCHEMA, PUBLIC_FILES, CAPABILITIES)
FIXTURE_REGISTRATION = Registration(FIXTURE_ID, "1", adapters.CONTRACT_VERSION, "fixture", PublicFixture,
                                    CHECKPOINT_SCHEMA, PUBLIC_FILES, CAPABILITIES, PublicFixture.CAPS)
