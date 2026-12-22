"""Offline tests of the exact public-graph analysis (S5.3-S5.4 computation, S5.1-S5.2 tooling).

Everything uses tiny synthetic graphs written to pytest's tmp dir; nothing touches the network or the real
``experiments/data`` directory.  The oracles are independent of the code under test: a direct OWA over sorted
memberships in exact Fractions (NetworkX BFS), the library's ``incoming_profile`` and ``owa_score``, the
pilot's pure-Python ``reach_profiles`` and brute-force pair counting for Kendall tau-b.
"""
import gzip
import importlib.util
import itertools
import json
import math
import random
from fractions import Fraction
from pathlib import Path

import networkx as nx
import numpy as np
import pytest

from fuzzy_closeness import pilot, public_graphs as pg, scores

ROOT = Path(__file__).resolve().parents[1]
BIG = 10 ** 6


def random_graph(seed, directed=True, n=None, density=None, name="g"):
    rng = random.Random(seed)
    n = n or rng.randint(2, 13)
    density = density if density is not None else rng.choice([0.05, 0.12, 0.3])
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < density]
    return pg.graph_from_pairs(name, n, pairs, directed)


def padded(profile, v):
    """Row of the profile with n-1 radii, as the library's ReachProfile has."""
    row = [int(x) for x in profile.counts[v]]
    return tuple(row + [row[-1] if row else 0] * (profile.n - 1 - len(row)))


def exact_owa(nxg, v, q, g):
    """Direct OWA in Fractions: sorted memberships (descending, zeros for unreachable) and rank weights."""
    n = nxg.number_of_nodes()
    N = n - 1
    reverse = nxg.reverse(copy=False) if nxg.is_directed() else nxg
    dist = nx.single_source_shortest_path_length(reverse, v)
    xs = sorted((g(d) for u, d in dist.items() if u != v), reverse=True)
    xs += [Fraction(0)] * (N - len(xs))
    return sum(((q(Fraction(i, N)) - q(Fraction(i - 1, N))) * x for i, x in enumerate(xs, 1)), Fraction(0))


def exact_q(setting):
    q = setting["quantifier"]
    if q["family"] == "power":
        p = int(Fraction(q["p"]))
        return lambda r: r ** p
    if q["family"] == "most":
        lo, hi = Fraction(q["lo"]), Fraction(q["hi"])
        return lambda r: min(Fraction(1), max(Fraction(0), (r - lo) / (hi - lo)))
    t = Fraction(q["threshold"])
    if q["family"] == "ramp":
        return lambda r: min(r / t, Fraction(1))
    return lambda r: Fraction(int(r >= t))


def exact_g(setting):
    g = setting["discount"]
    if g["family"] == "harmonic":
        return lambda d: Fraction(1, d)
    return lambda d: Fraction(g["delta"]) ** d


def dense_levels(values):
    order = sorted(set(values))
    return np.array([order.index(v) for v in values])


def tau_b_bruteforce(a, b):
    c = d = tx = ty = 0
    for i, j in itertools.combinations(range(len(a)), 2):
        da, db = a[i] - a[j], b[i] - b[j]
        if da == 0 and db == 0:
            continue
        if da == 0:
            tx += 1
        elif db == 0:
            ty += 1
        elif (da > 0) == (db > 0):
            c += 1
        else:
            d += 1
    denom = math.sqrt((c + d + tx) * (c + d + ty))
    return None if denom == 0 else (c - d) / denom


# --- packed arrays and canonical graph bytes -------------------------------------------------------------

def test_packed_arrays_are_deterministic_and_round_trip():
    arrays = {"counts": np.arange(12, dtype=np.uint16).reshape(3, 4), "ecc": np.array([1, 2, 3], dtype=np.int32)}
    first, second = pg.pack_arrays(arrays, {"a": 1}), pg.pack_arrays(arrays, {"a": 1})
    assert first == second
    got, meta = pg.unpack_arrays(first)
    assert meta == {"a": 1} and all(np.array_equal(got[k], arrays[k]) for k in arrays)
    assert np.load(__import__("io").BytesIO(first))["counts"].shape == (3, 4)  # npz-compatible
    with pytest.raises(ValueError):
        pg.unpack_arrays(first[:-5])


def test_graph_bytes_round_trip_and_strict_rejection():
    g = random_graph(3, directed=False, n=9, density=0.3)
    back = pg.graph_from_bytes("x", g.to_bytes())
    assert back.sha256() == g.sha256() and back.directed is False and back.n == 9
    data = g.to_bytes()
    head, _, body = data.partition(b"\n")
    for bad in (data[:-1], data + b"\0", b"{}\n" + body, head + b"\n" + body[4:] + body[:4],
                head.replace(b'"n":9', b'"n":1') + b"\n" + body):
        with pytest.raises(ValueError):
            pg.graph_from_bytes("x", bad)
    loop = pg.PublicGraph("l", True, 3, np.array([1], dtype=np.uint32), np.array([1], dtype=np.uint32))
    with pytest.raises(ValueError, match="self-loop"):
        pg.graph_from_bytes("l", loop.to_bytes())
    unsorted = pg.PublicGraph("u", True, 3, np.array([1, 0], dtype=np.uint32), np.array([2, 1], dtype=np.uint32))
    with pytest.raises(ValueError, match="sorted"):
        pg.graph_from_bytes("u", unsorted.to_bytes())
    wrong = pg.PublicGraph("w", False, 3, np.array([2], dtype=np.uint32), np.array([1], dtype=np.uint32))
    with pytest.raises(ValueError, match="src < dst"):
        pg.graph_from_bytes("w", wrong.to_bytes())


# --- preprocessing -----------------------------------------------------------------------------------------

def test_preprocessing_relabels_sorted_ids_and_counts_every_removal():
    raw = np.array([[30, 10], [10, 30], [10, 10], [30, 10], [99, 99], [10, 20]])
    g, report = pg.preprocess_pairs("t", raw, directed=True)
    assert g.n == 4 and report["original"] == {"rows": 6, "distinct_node_ids": 4, "self_loops": 2}
    # ids 10, 20, 30, 99 become 0, 1, 2, 3; 99 only has a self-loop and stays as an isolate
    assert list(zip(g.src.tolist(), g.dst.tolist())) == [(0, 1), (0, 2), (2, 0)]
    assert report["removed"] == {"self_loop_rows_removed": 2, "duplicate_rows_removed": 1}
    u, ru = pg.preprocess_pairs("t", raw, directed=False)
    assert list(zip(u.src.tolist(), u.dst.tolist())) == [(0, 1), (0, 2)]  # reverse listings merge
    assert ru["removed"]["duplicate_rows_removed"] == 2
    again, _ = pg.preprocess_pairs("t", raw[::-1].copy(), directed=True)
    assert again.sha256() == g.sha256()  # independent of row order


def test_parse_edge_list_handles_comments_gzip_csv_and_rejects_bad_ids():
    text = b"# comment\n1\t2\n3 4\n\n"
    assert pg.parse_edge_list(text).tolist() == [[1, 2], [3, 4]]
    assert pg.parse_edge_list(gzip.compress(text)).tolist() == [[1, 2], [3, 4]]
    csv = b"6,2,4,1289241911.72\n7,2,-3,1289241914.1\n"
    assert pg.parse_edge_list(csv, columns=4, separator=",").tolist() == [[6, 2], [7, 2]]
    for bad in (b"1 2.5\n", b"-1 2\n", b"1 2 3\n"):
        with pytest.raises(ValueError):
            pg.parse_edge_list(bad)


def test_components_largest_component_ties_and_bfs_ball():
    # two weak components of size 3: {0,1,2} and {3,4,5}; the one holding node 0 wins the tie
    g = pg.graph_from_pairs("t", 7, [(0, 1), (1, 2), (3, 4), (4, 5)], directed=True)
    lcc = pg.largest_component(g, "weak", "lcc")
    assert lcc.n == 3 and list(zip(lcc.src.tolist(), lcc.dst.tolist())) == [(0, 1), (1, 2)]
    cyc = pg.graph_from_pairs("c", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (2, 3)], directed=True)
    scc = pg.largest_component(cyc, "strong", "scc")
    assert scc.n == 3 and len(scc.src) == 3
    stats = pg.graph_stats(cyc)
    assert stats["weak_components"] == 1 and stats["strong_components"] == 2 and stats["strong_largest"] == 3
    path = pg.graph_from_pairs("p", 10, [(i, i + 1) for i in range(9)], directed=False)
    ball = pg.bfs_ball(path, 4, "ball")
    assert ball.n == 4 and ball.stored == 3 and not ball.directed


# --- reach profiles ----------------------------------------------------------------------------------------

@pytest.mark.parametrize("seed", range(12))
@pytest.mark.parametrize("directed", [True, False])
def test_profile_matches_library_and_pilot_oracles_on_random_graphs(seed, directed):
    g = random_graph(seed, directed)
    nxg = g.to_networkx()
    profile = pg.compute_profile(g, 4, use_cache=False)
    for v in range(g.n):
        assert padded(profile, v) == scores.incoming_profile(nxg, v).counts, (seed, v)
    if directed:
        enc = pilot.digraph_encoding(g.n, zip(g.src.tolist(), g.dst.tolist()))
        assert [padded(profile, v) for v in range(g.n)] == [tuple(r) for r in pilot.reach_profiles(enc)]


def test_profile_edge_cases_two_nodes_no_arcs_isolates_and_asymmetry():
    empty = pg.graph_from_pairs("e", 3, [], True)
    p = pg.compute_profile(empty, 2, use_cache=False)
    assert p.width == 0 and p.ecc.tolist() == [0, 0, 0]
    ctx = pg.GraphContext("e", empty.sha256(), p)
    result, arrays = ctx.evaluate(pg.analysis_settings()[0])
    assert arrays["scores"].tolist() == [0.0, 0.0, 0.0] and result["ties"]["certain_pair_fraction"] == 1.0
    assert result["compare"]["linear_same_discount"]["tau_b"] is None
    two = pg.graph_from_pairs("t", 2, [(0, 1)], True)
    p = pg.compute_profile(two, 1, use_cache=False)
    assert p.ecc.tolist() == [0, 1] and padded(p, 1) == (1,) and padded(p, 0) == (0,)  # incoming: only 1 is reached


def test_batching_and_chunking_never_change_the_rows(monkeypatch):
    g = random_graph(5, True, n=13, density=0.2)
    base = pg.compute_profile(g, 13, use_cache=False)
    for batch in (1, 2, 5, 12):
        other = pg.compute_profile(g, batch, use_cache=False)
        assert np.array_equal(other.counts, base.counts) and np.array_equal(other.ecc, base.ecc)
        assert other.profile_id != base.profile_id or batch == 13  # the identity depends on the batch size
    matrix = g.incoming_csr()
    a = pg.incoming_batch(matrix, g.n, 0, g.n, chunk=1)
    b = pg.incoming_batch(matrix, g.n, 0, g.n, chunk=g.n)
    assert np.array_equal(a[0], b[0]) and np.array_equal(a[1], b[1])


def test_bfs_dense_block_stays_bounded(monkeypatch):
    seen = []
    real = pg.csgraph.shortest_path

    def spy(*args, **kwargs):
        out = real(*args, **kwargs)
        seen.append(out.size)
        return out
    monkeypatch.setattr(pg.csgraph, "shortest_path", spy)
    g = random_graph(1, True, n=40, density=0.1)
    pg.incoming_batch(g.incoming_csr(), g.n, 0, g.n, chunk=7)
    assert max(seen) == 7 * 40 and len(seen) == 6
    assert 8_000_000 // 10_000 * 10_000 * 8 < 64 * 2 ** 20  # the default chunk keeps a 10k-node block under 64 MB


def test_sanity_checks_agree_and_detect_a_corrupted_row():
    g = random_graph(2, True, n=12, density=0.2)
    profile = pg.compute_profile(g, 5, use_cache=False)
    report = pg.sanity_checks(g, profile, k=12, forward=True)
    assert report["oracle_error_count"] == 0 and report["reachable_pairs_match"] is True
    assert report["library_incoming_profile_mismatches"] == 0
    bad = profile.counts.copy()
    v = int(np.argmax(profile.ecc))
    bad[v, 0] += 1
    broken = pg.Profile(profile.n, bad, profile.ecc, profile.digests, profile.profile_id)
    assert pg.sanity_checks(g, broken, k=12)["oracle_error_count"] >= 1


# --- cache ---------------------------------------------------------------------------------------------------

def test_cache_reuse_integrity_and_key_rejects_changed_graph_or_code(tmp_path, monkeypatch):
    g = random_graph(7, True, n=11, density=0.2)
    first = pg.compute_profile(g, 4, use_cache=True, directory=tmp_path)
    monkeypatch.setattr(pg, "incoming_batch", lambda *a, **k: (_ for _ in ()).throw(AssertionError("recomputed")))
    again = pg.compute_profile(g, 4, use_cache=True, directory=tmp_path)  # served from the full cache
    assert again.profile_id == first.profile_id and np.array_equal(again.counts, first.counts)
    monkeypatch.undo()
    key = pg.cache_key(g.sha256(), 4)
    arcs = set(zip(g.src.tolist(), g.dst.tolist()))
    extra = next((u, v) for u in range(11) for v in range(11) if u != v and (u, v) not in arcs)
    changed = pg.graph_from_pairs("g", 11, sorted(arcs | {extra}), True)
    assert changed.sha256() != g.sha256() and pg.cache_key(changed.sha256(), 4) != key
    assert pg.load_cached_profile(changed.sha256(), changed.n, 4, tmp_path) is None
    assert pg.load_cached_profile(g.sha256(), g.n, 5, tmp_path) is None  # another batch size is another key
    monkeypatch.setattr(pg, "CODE_VERSION", "other-code")
    assert pg.cache_key(g.sha256(), 4) != key and pg.load_cached_profile(g.sha256(), g.n, 4, tmp_path) is None


def test_cache_integrity_failures_are_never_served(tmp_path):
    g = random_graph(8, True, n=12, density=0.25)
    base = pg.compute_profile(g, 5, use_cache=True, directory=tmp_path)
    full = tmp_path / "cache" / "profile" / f"{pg.cache_key(g.sha256(), 5)}.npz"
    data = full.read_bytes()
    arrays, meta = pg.unpack_arrays(data)
    assert pg.load_cached_profile(g.sha256(), g.n, 5, tmp_path) is not None
    flipped = arrays["counts"].copy()
    flipped[0, 0] ^= 1
    full.write_bytes(pg.pack_arrays({**arrays, "counts": flipped}, meta))  # content changed, meta kept
    assert pg.load_cached_profile(g.sha256(), g.n, 5, tmp_path) is None
    full.write_bytes(pg.pack_arrays(arrays, {**meta, "graph": "0" * 64}))
    assert pg.load_cached_profile(g.sha256(), g.n, 5, tmp_path) is None
    full.write_bytes(data[:-7])
    assert pg.load_cached_profile(g.sha256(), g.n, 5, tmp_path) is None
    # a damaged full cache and a damaged part cache both fall back to BFS and give the original rows
    part = pg.part_cache_path(g.sha256(), 5, 0, tmp_path)
    part.write_bytes(part.read_bytes()[:-9])
    again = pg.compute_profile(g, 5, use_cache=True, directory=tmp_path)
    assert again.profile_id == base.profile_id and np.array_equal(again.counts, base.counts)
    assert pg.load_cached_profile(g.sha256(), g.n, 5, tmp_path) is not None  # repaired


def test_part_validation_rejects_wrong_identity():
    g = random_graph(9, True, n=10, density=0.2)
    counts, ecc, _ = pg.compute_part(g, g.sha256(), 0, 5)
    data = pg.part_bytes(g.sha256(), g.n, 0, 5, counts, ecc)
    assert pg.read_part(data, g.sha256(), g.n, 0, 5)[2] == pg.batch_digest(counts, ecc)
    for args in ((g.sha256(), g.n, 5, 10), ("0" * 64, g.n, 0, 5), (g.sha256(), g.n + 1, 0, 5)):
        with pytest.raises(ValueError):
            pg.read_part(data, *args)


# --- scores: reach identity versus direct OWA ----------------------------------------------------------------

EXACT_SETTINGS = [pilot.make_setting(q, g) for q in (
    {"family": "power", "p": "1"}, {"family": "power", "p": "2"}, {"family": "power", "p": "4"},
    {"family": "power", "p": "8"}, {"family": "most", "lo": "3/10", "hi": "4/5"}, {"family": "ramp", "threshold": "3/10"},
    {"family": "step", "threshold": "1/2"}, {"family": "step", "threshold": "1/4"}) for g in (
    {"family": "harmonic"}, {"family": "exponential", "delta": "1/2"}, {"family": "exponential", "delta": "3/4"})]


@pytest.mark.parametrize("seed", range(10))
def test_exact_settings_reproduce_the_direct_exact_owa_weak_order(seed):
    g = random_graph(seed, directed=bool(seed % 2))
    nxg = g.to_networkx()
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 3, use_cache=False))
    for setting in EXACT_SETTINGS:
        q, d = exact_q(setting), exact_g(setting)
        oracle = [exact_owa(nxg, v, q, d) for v in range(g.n)]
        result, arrays = ctx.evaluate(setting)
        assert result["arithmetic"] == "exact-rational" and result["margins"]["ambiguous_unresolved"] == 0
        assert np.array_equal(arrays["levels"], dense_levels(oracle)), (seed, setting["id"])
        assert np.allclose(arrays["scores"], [float(x) for x in oracle], rtol=1e-12, atol=1e-300)


@pytest.mark.parametrize("seed", range(6))
def test_float_scores_match_library_owa_and_reach_identity_for_fractional_powers(seed):
    g = random_graph(seed + 30, directed=True)
    nxg = g.to_networkx()
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 4, use_cache=False))
    for p in ("1/10", "1/2", "3/2", "1/1000"):
        for disc in ({"family": "harmonic"}, {"family": "exponential", "delta": "1/4"}):
            setting = pilot.make_setting({"family": "power", "p": p}, disc)
            _, arrays = ctx.evaluate(setting)
            q = scores.power_quantifier(float(Fraction(p)))
            gd = pilot._float_discount(setting["discount"])
            direct = [scores.owa_score(nxg, v, q, gd) for v in range(g.n)]
            assert np.allclose(arrays["scores"], direct, rtol=1e-11, atol=1e-300), (seed, p)


def test_p_equal_one_reproduces_the_linear_controls_exactly():
    for seed in range(8):
        g = random_graph(seed + 50, directed=bool(seed % 2), n=12, density=0.15)
        ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 5, use_cache=False))
        for disc in ({"family": "harmonic"}, {"family": "exponential", "delta": "1/2"}):
            result, _ = ctx.evaluate(pilot.make_setting({"family": "power", "p": "1"}, disc))
            lin = result["compare"]["linear_same_discount"]
            assert lin["tau_b"] in (1.0, None) and lin["identical_weak_order"]
            if disc["family"] == "harmonic":
                hc = result["compare"]["harmonic_centrality"]
                assert hc["tau_b"] in (1.0, None) and hc["identical_weak_order"]
            assert {"10", "50", "100"} == set(lin["top_k"]) and lin["top_k"]["10"]["overlap"] == 1.0


def test_harmonic_and_closeness_controls_against_direct_formulas():
    g = random_graph(4, True, n=11, density=0.2)
    nxg = g.to_networkx()
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 4, use_cache=False))
    h, c = [], []
    reverse = nxg.reverse(copy=False)
    for v in range(g.n):
        dist = {u: d for u, d in nx.single_source_shortest_path_length(reverse, v).items() if u != v}
        h.append(sum(Fraction(1, d) for d in dist.values()))
        s = sum(dist.values())
        c.append(Fraction(len(dist) ** 2, (g.n - 1) * s) if dist else Fraction(0))
    assert np.array_equal(ctx.harmonic_centrality_levels(), dense_levels(h))
    assert np.array_equal(ctx.closeness_levels(), dense_levels(c))


# --- ranking machinery: ambiguity, exact resolution, tau, top-k ---------------------------------------------

def test_ambiguous_float_clusters_are_merged_and_reported_without_exact_arithmetic():
    scores_ = np.array([1.0, 1.0 + 1e-15, 0.5, 0.5, 0.25])
    sizes = np.ones(5, dtype=np.int64)
    r = pg.rank_classes(scores_, sizes)
    assert r["ambiguous_adjacent_pairs"] == 2 and r["ambiguous_clusters"] == 2 and r["ambiguous_unresolved"] == 2
    assert r["ambiguous_pairs"] == 2 and r["certain_tied_pairs"] == 0 and r["groups"] == 3
    lv = r["level_of_class"]
    assert lv[0] == lv[1] > lv[2] == lv[3] > lv[4]  # never silently ordered: ambiguous classes tie
    assert r["min_rel_gap"] is not None and r["min_rel_gap"] > 0.4


def test_exact_resolution_orders_float_near_ties_and_finds_true_ties():
    scores_ = np.array([1.0, 1.0 + 1e-15, 0.5, 0.5, 0.25])
    sizes = np.array([1, 1, 2, 1, 1])
    truth = [Fraction(1), Fraction(1) + Fraction(1, 10 ** 15), Fraction(1, 2), Fraction(1, 2), Fraction(1, 4)]
    r = pg.rank_classes(scores_, sizes, lambda k: truth[k])
    lv = r["level_of_class"]
    assert lv[1] > lv[0] > lv[2] == lv[3] > lv[4] and r["ambiguous_unresolved"] == 0
    assert r["ambiguous_resolved_exactly"] == 2 and r["groups"] == 4
    assert r["certain_tied_pairs"] == 3 and r["ambiguous_pairs"] == 0  # classes 2 and 3 hold 3 nodes: 3 pairs
    assert r["min_rel_gap"] == pytest.approx(float((truth[1] - truth[0]) / truth[1]), rel=1e-9)


def test_exact_settings_leave_no_float_ambiguity_on_a_graph_full_of_exact_ties():
    # a cycle with chords: many distinct profiles share exact step scores; no pair may stay unresolved
    g = pg.graph_from_pairs("c", 9, [(i, (i + 1) % 9) for i in range(9)] + [(0, 4), (3, 7)], True)
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 4, use_cache=False))
    result, _ = ctx.evaluate(pilot.make_setting({"family": "step", "threshold": "1/2"}, {"family": "harmonic"}))
    assert result["margins"]["ambiguous_unresolved"] == 0 and result["ties"]["ambiguous_pair_fraction"] == 0.0


def test_kendall_tau_b_matches_brute_force_with_ties_and_snaps_identical_orders():
    rng = random.Random(1)
    for _ in range(40):
        n = rng.randint(2, 25)
        a = np.array([rng.randint(0, 4) for _ in range(n)])
        b = np.array([rng.randint(0, 3) for _ in range(n)])
        ref = tau_b_bruteforce(a.tolist(), b.tolist())
        got = pg.kendall_tau_b(a, b)
        assert (got is None) == (ref is None) and (ref is None or got == pytest.approx(ref, abs=1e-12))
    x = np.array([3, 1, 1, 0, 2])
    assert pg.kendall_tau_b(x, x.copy()) == 1.0 and pg.kendall_tau_b(x, 10 - x) == pytest.approx(-1.0)
    assert pg.kendall_tau_b(np.zeros(5, dtype=int), x) is None and pg.kendall_tau_b(np.array([1]), np.array([1])) is None


def test_top_k_overlap_and_tie_at_cut_flag():
    a = np.array([5, 4, 3, 2, 1, 0])
    b = np.array([5, 4, 0, 1, 2, 3])
    assert pg.top_k_overlap(a, a, 3) == {"overlap": 1.0, "tied_at_cut_a": False, "tied_at_cut_b": False}
    assert pg.top_k_overlap(a, b, 3)["overlap"] == pytest.approx(2 / 3)
    tied = np.array([3, 2, 2, 2, 0])
    assert pg.top_k_overlap(tied, tied, 2)["tied_at_cut_a"] is True  # the cut falls inside a tie group
    assert pg.top_k_overlap(a, b, 100)["overlap"] == 1.0  # k is clipped to n


# --- limits --------------------------------------------------------------------------------------------------

def lex_levels(nxg):
    """Brute force: minimise the descending incoming-distance vector lexicographically (inf = unreachable)."""
    n = nxg.number_of_nodes()
    reverse = nxg.reverse(copy=False) if nxg.is_directed() else nxg
    vectors = []
    for v in range(n):
        dist = nx.single_source_shortest_path_length(reverse, v)
        ds = [dist.get(u, BIG) for u in range(n) if u != v]
        vectors.append(tuple(sorted(ds, reverse=True)))
    order = sorted(set(vectors))
    return np.array([len(order) - 1 - order.index(vec) for vec in vectors])


@pytest.mark.parametrize("seed", range(12))
def test_high_power_limit_is_lexicographic_minimisation_of_the_distance_vector(seed):
    g = random_graph(seed + 100, directed=bool(seed % 2))
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 4, use_cache=False))
    assert np.array_equal(ctx.high_power_limit_levels(), lex_levels(g.to_networkx()))


@pytest.mark.parametrize("seed", range(6))
def test_finite_large_p_reaches_the_limit_order_on_tiny_graphs(seed):
    g = random_graph(seed + 200, directed=True, n=7, density=0.3)
    nxg = g.to_networkx()
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 3, use_cache=False))
    for disc in ({"family": "harmonic"}, {"family": "exponential", "delta": "1/2"}):
        setting = pilot.make_setting({"family": "power", "p": "2500"}, disc)
        oracle = [exact_owa(nxg, v, exact_q(setting), exact_g(setting)) for v in range(g.n)]
        assert np.array_equal(dense_levels(oracle), ctx.high_power_limit_levels()), (seed, disc)


def test_no_finite_threshold_in_general_but_the_report_says_where_agreement_starts():
    g = random_graph(300, directed=True, n=12, density=0.2)
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 4, use_cache=False))
    flags = {}
    for p in ("1", "4", "32"):
        result, _ = ctx.evaluate(pilot.make_setting({"family": "power", "p": p}, {"family": "harmonic"}))
        flags[p] = result["compare"]["high_power_limit"]
        assert flags[p]["tau_b"] is None or -1 <= flags[p]["tau_b"] <= 1
    assert flags["32"]["tau_b"] >= flags["1"]["tau_b"] - 1e-9  # approaching the limit, not exactly it


@pytest.mark.parametrize("seed", range(6))
def test_low_power_first_order_limit_agrees_with_tiny_p_on_every_strictly_ordered_pair(seed):
    g = random_graph(seed + 400, directed=True, n=10, density=0.25)
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 4, use_cache=False))
    disc = {"family": "harmonic"}
    low, _ = ctx.low_power_limit_levels(disc)
    _, arrays = ctx.evaluate(pilot.make_setting({"family": "power", "p": "1/1000000"}, disc))
    fin = arrays["levels"]
    for i, j in itertools.permutations(range(g.n), 2):
        if low[i] > low[j]:
            assert fin[i] >= fin[j], (seed, i, j)


# --- result structure ----------------------------------------------------------------------------------------

def test_result_is_strict_json_and_reports_exactness_class():
    g = random_graph(11, True, n=12, density=0.2)
    ctx = pg.GraphContext("g", g.sha256(), pg.compute_profile(g, 5, use_cache=False))
    for s in pg.analysis_settings():
        result, arrays = ctx.evaluate(s)
        assert json.loads(json.dumps(result, allow_nan=False)) == result
        assert result["arithmetic"] == ("exact-rational" if pg.is_exact(s) else "float-tolerance")
        assert arrays["levels"].shape == (g.n,) and arrays["levels"].dtype == np.uint32
        has_limits = s["quantifier"]["family"] == "power"
        assert ("high_power_limit" in result["compare"]) == has_limits
        assert result["ties"]["merged_pair_fraction"] == pytest.approx(
            result["ties"]["certain_pair_fraction"] + result["ties"]["ambiguous_pair_fraction"])


# --- panel, settings, committed manifest and config ----------------------------------------------------------

def test_panel_definition_and_analysis_settings():
    names = [e["name"] for e in pg.PANEL]
    assert 6 <= len(names) <= 10 and len(set(names)) == len(names)
    assert {"email-Eu-core", "ca-GrQc", "p2p-Gnutella08"} <= set(names)
    assert all(e["source"] in pg.SOURCES for e in pg.PANEL)
    assert {e["source"] for e in pg.PANEL} == set(pg.SOURCES)
    variants = [e for e in pg.PANEL if e["transform"]]
    assert all(e["name"].startswith(e["source"]) for e in variants)
    settings = pg.analysis_settings()
    ids = [s["id"] for s in settings]
    assert len(ids) == len(set(ids)) == 58
    grid = json.loads((ROOT / "experiments/configs/pilot.json").read_text())["settings"]
    assert {s["id"] for s in grid} <= set(ids) and len(grid) == 48
    for p in ("1/1000", "1/100", "1/10", "1/4", "1/2", "1", "3/2", "2", "4", "8", "16", "32"):
        for g in ("harmonic", "exp:1/2"):
            assert f"Q=power:{p};g={g}" in ids


def test_committed_manifest_and_config_agree():
    manifest = json.loads((ROOT / "research/s5-public-manifest.json").read_text())
    config = json.loads((ROOT / "experiments/configs/public.json").read_text())
    assert manifest["manifest_version"] == "fcg-public-manifest-1"
    assert manifest["preprocessing_version"] == pg.PREPROCESSING_VERSION
    assert [g["name"] for g in config["graphs"]] == [e["name"] for e in pg.PANEL]
    for g in config["graphs"]:
        entry = manifest["panel"][g["name"]]
        assert g["sha256"] == entry["graph_sha256"] and g["n"] == entry["stats"]["nodes"]
        assert g["directed"] == entry["stats"]["directed"]
        assert entry["stats"]["nodes"] <= pg.MAX_PANEL_NODES and entry["stats"]["bfs_arcs"] <= pg.MAX_PANEL_ARCS
    for name, src in manifest["sources"].items():
        assert len(src["raw_sha256"]) == 64 and src["terms"]["snap_page_license_statement"].startswith("none")
        snap = src["snap_reported"]
        assert src["preprocessed"]["nodes"] == snap["nodes"]  # the node universe matches the SNAP page
        arcs = src["preprocessed"].get("arcs", src["preprocessed"].get("edges"))
        assert arcs + src["removed"]["self_loop_rows_removed"] == snap["edges"]
    assert config["settings"] == pg.analysis_settings()


# --- fetch script (no network) -------------------------------------------------------------------------------

@pytest.fixture
def fetch(tmp_path, monkeypatch):
    spec = importlib.util.spec_from_file_location("fetch_public_graphs", ROOT / "experiments/fetch_public_graphs.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    sources = {"tiny": {"url": "https://example.invalid/tiny.txt.gz", "page": "https://example.invalid/tiny.html",
                        "directed": True, "columns": 2, "separator": None,
                        "snap": {"nodes": 4, "edges": 6, "wcc": 4, "scc": 2}}}
    panel = ({"name": "tiny", "source": "tiny", "transform": None},
             {"name": "tiny-scc", "source": "tiny", "transform": {"kind": "largest_component", "connection": "strong"}})
    monkeypatch.setattr(pg, "SOURCES", sources)
    monkeypatch.setattr(pg, "PANEL", panel)
    monkeypatch.setattr(module, "MANIFEST", tmp_path / "manifest.json")
    monkeypatch.setattr(module, "CONFIG", tmp_path / "public.json")
    monkeypatch.setitem(module.CITATIONS, "tiny", ["synthetic"])
    monkeypatch.setitem(module.ROLES, "tiny", "synthetic")
    monkeypatch.setitem(module.ROLES, "tiny-scc", "synthetic")
    monkeypatch.setattr(module, "curl", lambda *a, **k: (_ for _ in ()).throw(AssertionError("network used")))
    raw = tmp_path / "data" / "raw"
    raw.mkdir(parents=True)
    (raw / "tiny.txt.gz").write_bytes(gzip.compress(b"# t\n1 2\n2 3\n3 1\n3 3\n1 2\n4 1\n"))
    return module, tmp_path / "data"


def test_fetch_freezes_counts_and_checksums_then_refuses_any_change(fetch, tmp_path, capsys):
    module, data = fetch
    assert module.main(["--data", str(data), "--emit-config"]) == 0
    manifest = json.loads(module.MANIFEST.read_text())
    src, tiny = manifest["sources"]["tiny"], manifest["panel"]["tiny"]
    assert src["original"] == {"rows": 6, "distinct_node_ids": 4, "self_loops": 1}
    assert src["removed"] == {"self_loop_rows_removed": 1, "duplicate_rows_removed": 1}
    assert tiny["stats"]["arcs"] == 4 and manifest["panel"]["tiny-scc"]["stats"]["nodes"] == 3
    assert (data / ".gitignore").read_text() == "*\n!.gitignore\n"
    assert json.loads(module.CONFIG.read_text())["graphs"][0]["sha256"] == tiny["graph_sha256"]
    graph_file = data / "graphs" / "tiny.fcgg"
    assert pg.graph_from_bytes("tiny", graph_file.read_bytes()).sha256() == tiny["graph_sha256"]
    assert module.main(["--data", str(data), "--verify-only"]) == 0  # offline re-verification passes
    # a changed raw file is refused (and not re-frozen)
    raw = data / "raw" / "tiny.txt.gz"
    good = raw.read_bytes()
    raw.write_bytes(gzip.compress(b"1 2\n2 3\n"))
    assert module.main(["--data", str(data), "--verify-only"]) == 1
    assert "differs from the manifest" in capsys.readouterr().err
    assert json.loads(module.MANIFEST.read_text()) == manifest
    raw.write_bytes(good)
    # a tampered preprocessed graph file is refused
    graph_file.write_bytes(graph_file.read_bytes() + b"x")
    assert module.main(["--data", str(data), "--verify-only"]) == 1
    graph_file.unlink()
    assert module.main(["--data", str(data), "--verify-only"]) == 0  # rebuilt deterministically from the raw file
    raw.unlink()
    assert module.main(["--data", str(data), "--verify-only"]) == 1  # verify-only never downloads
    assert module.main(["--data", str(data), "--only", "nope"]) == 2


def test_fetch_refuses_graphs_over_the_panel_cap(fetch, monkeypatch):
    module, data = fetch
    monkeypatch.setattr(pg, "MAX_PANEL_NODES", 3)
    assert module.main(["--data", str(data)]) == 1
    assert not module.MANIFEST.exists()
