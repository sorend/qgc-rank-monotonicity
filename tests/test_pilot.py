import hashlib
import itertools
import json
import os
import subprocess
import sys
import warnings
from fractions import Fraction
from pathlib import Path

import networkx as nx
import pytest

from fuzzy_closeness import pilot
from fuzzy_closeness.diagnostics import diagnose_pair
from fuzzy_closeness.scores import (
    ReachProfile, exponential_discount, harmonic_discount, incoming_profile,
    most_quantifier, owa_score, power_quantifier, ramp_quantifier, reach_score,
    step_quantifier,
)

SETTINGS = pilot.default_settings()
CONCAVE = [s for s in SETTINGS if pilot.theorem_regime(s)["applies"]]
PATH3 = pilot.digraph_encoding(3, [(0, 1), (1, 2)])


def setting(q, g):
    return pilot.make_setting(q, g)


def unit(enc, q, g, **kw):
    return pilot.make_unit(enc, setting(q, g), **kw)


POW1 = {"family": "power", "p": "1"}
POW2 = {"family": "power", "p": "2"}
HARM = {"family": "harmonic"}
EXP12 = {"family": "exponential", "delta": "1/2"}


def scores_callables(s):
    """Independent construction of scores.py callables from a setting."""
    q, g = s["quantifier"], s["discount"]
    if q["family"] == "power":
        quant = power_quantifier(float(Fraction(q["p"])))
    elif q["family"] == "most":
        quant = most_quantifier
    elif q["family"] == "ramp":
        quant = ramp_quantifier(float(Fraction(q["threshold"])))
    else:
        quant = step_quantifier(float(Fraction(q["threshold"])))
    disc = harmonic_discount if g["family"] == "harmonic" else exponential_discount(
        float(Fraction(g["delta"])))
    return quant, disc


def random_enc(n, index, master=3, p="2/5"):
    spec = {"generator": pilot.RANDOM_GENERATOR, "index": index, "n": n, "p": p}
    return pilot.random_digraph(spec, master)[0]


# --- encoding, keys, seeds -------------------------------------------------

def test_canonical_json_and_encoding_literal():
    assert pilot.canonical_json(PATH3) == (
        '{"directed":true,"edges":[[0,1],[1,2]],"n":3,"version":"fcg-graph-1"}')
    assert pilot.graph_key(PATH3) == hashlib.sha256(
        b'{"directed":true,"edges":[[0,1],[1,2]],"n":3,"version":"fcg-graph-1"}').hexdigest()
    assert pilot.graph_key(PATH3) == "3694ea37793c8a9cb8bfceb65f89edb52fbaf12d82781926bf553116fa8c54bc"


def test_encoding_includes_isolates_and_direction():
    g = nx.DiGraph()
    g.add_nodes_from(range(4))
    g.add_edge(0, 1)
    enc = pilot.encode_graph(g)
    assert enc["n"] == 4 and enc["edges"] == [[0, 1]] and enc["directed"] is True
    h = nx.DiGraph()
    h.add_nodes_from(range(4))
    h.add_edge(1, 0)
    keys = {pilot.graph_key(enc), pilot.graph_key(pilot.encode_graph(h)),
            pilot.graph_key(pilot.digraph_encoding(3, [(0, 1)])),
            pilot.graph_key(pilot.encode_graph(nx.Graph([(0, 1)])))}
    assert len(keys) == 4  # isolate count and direction both matter
    back = pilot.decode_graph(enc)
    assert sorted(back) == [0, 1, 2, 3] and list(back.edges) == [(0, 1)]
    assert pilot.encode_graph(back) == enc


def test_encoding_rejects_noncanonical_input():
    with pytest.raises(ValueError):
        pilot.encode_graph(nx.DiGraph([("a", "b")]))
    with pytest.raises(ValueError):
        pilot.encode_graph(nx.MultiDiGraph([(0, 1)]))
    loop = nx.DiGraph([(0, 0), (0, 1)])
    with pytest.raises(ValueError):
        pilot.encode_graph(loop)
    skip = nx.DiGraph([(0, 2)])  # node 1 missing
    with pytest.raises(ValueError):
        pilot.encode_graph(skip)
    for bad in ({**PATH3, "edges": [[1, 2], [0, 1]]}, {**PATH3, "edges": [[0, 1], [0, 1]]},
                {**PATH3, "edges": [[0, 3]]}, {**PATH3, "version": "x"}, {**PATH3, "extra": 1}):
        with pytest.raises(ValueError):
            pilot.decode_graph(bad)


def test_unit_key_is_pinned_and_depends_on_graph_and_setting_only():
    u = unit(PATH3, POW2, EXP12)
    assert u["key"] == "2a9f35c81b70f0fc82861a960478e28a34ad69b18195dd40e928caa29f42e558"
    assert u["setting"]["id"] == "Q=power:2;g=exp:1/2"
    assert unit(PATH3, POW2, EXP12, source={"kind": "x"})["key"] == u["key"]
    assert unit(PATH3, POW1, EXP12)["key"] != u["key"]
    assert unit(PATH3, POW2, HARM)["key"] != u["key"]
    assert unit(pilot.digraph_encoding(3, [(1, 0), (1, 2)]), POW2, EXP12)["key"] != u["key"]
    assert pilot.arc_key(PATH3, (2, 0), u["setting"]) == (
        "1f69ac88b31889cfd6b35debf91161ae73707336050c841137aa3ebda8825fb2")
    assert pilot.arc_key(PATH3, (0, 2), u["setting"]) != pilot.arc_key(PATH3, (2, 0), u["setting"])


def test_setting_normalization_and_float_rejection():
    assert setting({"family": "linear"}, HARM)["id"] == setting(POW1, HARM)["id"]
    assert setting({"family": "power", "p": 2}, HARM) == setting({"family": "power", "p": "2/1"}, HARM)
    for bad_q in ({"family": "power", "p": 0.25}, {"family": "power", "p": "0"},
                  {"family": "ramp", "threshold": "0"}, {"family": "step", "threshold": "3/2"},
                  {"family": "most", "lo": "4/5", "hi": "3/10"}, {"family": "nope"}):
        with pytest.raises(ValueError):
            pilot.normalize_quantifier(bad_q)
    for bad_g in ({"family": "exponential", "delta": "1"}, {"family": "exponential", "delta": 0.5},
                  {"family": "exponential"}):
        with pytest.raises(ValueError):
            pilot.normalize_discount(bad_g)
    with pytest.raises(ValueError):
        pilot.normalize_setting({**setting(POW2, HARM), "id": "wrong"})


def test_default_grid_shape():
    assert len(SETTINGS) == 48 and len({s["id"] for s in SETTINGS}) == 48
    assert sum(pilot.is_exact_setting(s) for s in SETTINGS) == 48 - 4 * 4  # p in {.1,.25,.5,1.5} float
    assert len(CONCAVE) == 5 * 4  # p in {.1,.25,.5,1}, ramp; x 4 discounts
    assert {s["quantifier"]["family"] for s in SETTINGS} == {"power", "most", "ramp", "step"}


def test_derive_seed_is_pinned_and_independent_of_hash_randomization():
    assert pilot.derive_seed(0, "abc") == 1315506673286699922
    assert pilot.derive_seed(12345, "abc") == 13091079903656783501
    assert pilot.derive_seed(0, "abc") != pilot.derive_seed(0, "abd")
    code = ("from fuzzy_closeness import pilot;"
            "e=pilot.random_digraph(pilot.sample_spec(5),9)[0];print(pilot.graph_key(e))")
    outs = set()
    for hashseed in ("1", "12345"):
        env = {**os.environ, "PYTHONHASHSEED": hashseed,
               "PYTHONPATH": str(Path(pilot.__file__).resolve().parents[1])}
        outs.add(subprocess.run([sys.executable, "-c", code], env=env, capture_output=True,
                                text=True, check=True).stdout)
    assert len(outs) == 1
    with pytest.raises(ValueError):
        pilot.derive_seed(-1, "k")
    with pytest.raises(ValueError):
        pilot.derive_seed(True, "k")


def test_random_samples_are_seed_deterministic_and_order_independent():
    spec = pilot.sample_spec(0)
    assert spec == {"generator": "gnp-digraph-1", "index": 0, "n": 4, "p": "1/10"}
    enc, seed = pilot.random_digraph(spec, 7)
    assert seed == 4217017288753557660
    assert pilot.canonical_json(enc) == (
        '{"directed":true,"edges":[[3,1]],"n":4,"version":"fcg-graph-1"}')
    forward = {i: pilot.random_digraph(pilot.sample_spec(i), 11) for i in range(40)}
    for i in reversed(range(40)):  # each sample regenerated alone, in another order
        assert pilot.random_digraph(pilot.sample_spec(i), 11) == forward[i]
    assert len({pilot.graph_key(e) for e, _ in forward.values()}) > 30
    assert forward[17][0] != pilot.random_digraph(pilot.sample_spec(17), 12)[0]


def test_random_design_covers_n_and_densities():
    specs = [pilot.sample_spec(i) for i in range(200)]
    assert {s["n"] for s in specs} == set(range(4, 19))
    assert {s["p"] for s in specs} == {"1/10", "1/4", "2/5", "3/5"}
    units = list(pilot.iter_random_units(1, SETTINGS[:2], count=5))
    assert len(units) == 10 and len({u["key"] for u in units}) == 10
    assert units[0]["source"]["seed"] == pilot.random_digraph(pilot.sample_spec(0), 1)[1]
    # a resumed/partial stream equals the matching slice of the full stream
    assert [u["key"] for u in pilot.iter_random_units(1, SETTINGS[:2], count=2, start=3)] == [
        u["key"] for u in units[6:]]


def test_random_graph_has_no_loops_and_extremes():
    for p, expected in (("0", 0), ("1", 12)):
        spec = {"generator": pilot.RANDOM_GENERATOR, "index": 0, "n": 4, "p": p}
        assert len(pilot.random_digraph(spec, 0)[0]["edges"]) == expected
    enc = random_enc(18, 0, p="3/5")
    assert all(u != v for u, v in enc["edges"])


# --- atlas generation ------------------------------------------------------

def test_atlas_eligibility_counts():
    counts = {n: len(pilot.eligible_atlas_graphs(n, n)) for n in range(2, 8)}
    assert counts == {2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044}
    assert len(pilot.eligible_atlas_graphs()) == 1251
    assert any(g.number_of_edges() == 0 for _, g in pilot.eligible_atlas_graphs())  # edgeless
    for bad in ((1, 7), (2, 8), (5, 4)):
        with pytest.raises(ValueError):
            pilot.eligible_atlas_graphs(*bad)


def test_atlas_policies_on_path_and_edgeless():
    path = nx.path_graph(3)
    assert pilot.atlas_digraph_variants(path, "reciprocal") == [((0, 1), (1, 0), (1, 2), (2, 1))]
    assert pilot.atlas_digraph_variants(path, "ascending") == [((0, 1), (1, 2))]
    assert pilot.atlas_digraph_variants(path, "descending") == [((1, 0), (2, 1))]
    assert len(pilot.atlas_digraph_variants(path, "all_orientations")) == 9
    empty = nx.empty_graph(4)
    assert all(pilot.atlas_digraph_variants(empty, p) == [()]
               for p in (*pilot.ATLAS_POLICIES, "all_orientations"))
    with pytest.raises(ValueError):
        pilot.atlas_digraph_variants(nx.complete_graph(5), "all_orientations")
    with pytest.raises(ValueError):
        pilot.atlas_digraph_variants(path, "bogus")


def test_iter_atlas_units_deterministic_unique_and_dedup():
    first = list(pilot.iter_atlas_units(SETTINGS[:3], max_n=4))
    again = list(pilot.iter_atlas_units(SETTINGS[:3], max_n=4))
    assert [u["key"] for u in first] == [u["key"] for u in again]
    assert len({u["key"] for u in first}) == len(first)
    # per atlas graph: edgeless gives one digraph, others give <= 3 (2-cycle graph ascending
    # and descending differ as labelled arc sets)
    per_graph = {}
    for u in first:
        per_graph.setdefault(u["source"]["atlas_index"], set()).add(u["graph_key"])
    assert max(map(len, per_graph.values())) == 3 and len(per_graph) == 17
    edgeless = [u for u in first if not u["graph"]["edges"]]
    assert len({u["graph_key"] for u in edgeless}) == 3  # one per n = 2, 3, 4
    assert all(u["graph"]["directed"] for u in first)


# --- exact scoring versus scores.py ----------------------------------------

def fixture_graphs():
    encs = [PATH3, pilot.digraph_encoding(4, [(0, 1), (1, 0), (2, 1)]),  # isolate 3, reciprocal
            pilot.digraph_encoding(2, []), pilot.digraph_encoding(2, [(0, 1), (1, 0)])]
    encs += [random_enc(n, i) for n in range(2, 8) for i in range(3)]
    return encs


def test_reach_profiles_match_scores_incoming_profile():
    for enc in fixture_graphs():
        g = pilot.decode_graph(enc)
        mine = pilot.reach_profiles(enc)
        for v in g:
            assert mine[v] == incoming_profile(g, v).counts


def test_exact_scores_match_owa_and_reach_reference():
    for enc in fixture_graphs():
        g, n = pilot.decode_graph(enc), len(pilot.decode_graph(enc))
        profiles = pilot.reach_profiles(enc)
        for s in SETTINGS:
            quant, disc = scores_callables(s)
            scorer = pilot._scorer(n, s)
            for v in g:
                got = scorer.score(profiles[v])
                direct = owa_score(g, v, quant, disc)
                via_reach = reach_score(ReachProfile(n, profiles[v]), quant, disc)
                assert float(got) == pytest.approx(direct, rel=1e-12, abs=1e-15), (s["id"], v)
                assert float(got) == pytest.approx(via_reach, rel=1e-12, abs=1e-15), (s["id"], v)


def test_hand_computed_exact_scores_and_after_profiles():
    scorer = pilot._ExactScorer(3, setting(POW1, HARM))
    # path 0->1->2, Q=r, harmonic: scores 0, 1/2, 3/4 (direct OWA: 1/2*1 + 1/2*1/2)
    assert [scorer.score(c) for c in pilot.reach_profiles(PATH3)] == [0, Fraction(1, 2), Fraction(3, 4)]
    data = pilot._graph_data(3, ((0, 1), (1, 2)))
    assert data.after[(2, 0)] == ((1, 2), (1, 2), (1, 2))
    assert data.missing == ((0, 2), (1, 0), (2, 0), (2, 1))
    sq = pilot._ExactScorer(3, setting(POW2, EXP12))
    # delta=1/2, N=2: coefficients g1-g2 = g2 = 1/4; direct OWA of node 2 is
    # (q1-q0)*1/2 + (q2-q1)*1/4 = 1/4*1/2 + 3/4*1/4 = 5/16, node 1 is 1/4*1/2 = 1/8
    assert [sq.score(c) for c in pilot.reach_profiles(PATH3)] == [0, Fraction(1, 8), Fraction(5, 16)]


def test_exact_quantifier_values_for_n_5():
    ramp = pilot._ExactScorer(5, setting({"family": "ramp", "threshold": "3/10"}, HARM)).q
    assert ramp == [0, Fraction(5, 6), 1, 1, 1]
    step = pilot._ExactScorer(5, setting({"family": "step", "threshold": "1/2"}, HARM)).q
    assert step == [0, 0, 1, 1, 1]  # equality convention r >= alpha
    pw = pilot._ExactScorer(5, setting({"family": "power", "p": "4"}, HARM)).q
    assert pw[2] == Fraction(1, 16)


def test_exact_most_grid_n_5_values():
    # r=1/4 -> 0 (below 3/10); r=1/2 -> (1/2-3/10)/(1/2) = 2/5; r=3/4 -> 9/10
    q = pilot._ExactScorer(5, setting({"family": "most", "lo": "3/10", "hi": "4/5"}, HARM)).q
    assert q == [0, 0, Fraction(2, 5), Fraction(9, 10), 1]


# --- diagnostics semantics -------------------------------------------------

def test_sign_logic_matches_diagnose_pair_on_all_small_tuples():
    def sign(a, b):
        return (a > b) - (a < b)
    for yb, zb, ya, za in itertools.product(range(4), repeat=4):
        d = diagnose_pair(yb, zb, ya, za)
        full = pilot._diagnose_signs(sign(yb, zb), sign(ya, za), sign(ya - yb, za - zb), sign(ya, yb))
        assert full == (yb >= zb, d.reversal, d.strict_lead_to_tie, d.rank_axiom_failure,
                        d.strict_rank_failure, d.gain_dominance_failure, d.strict_score_improvement)
        # hiding any subset of signs may only turn answers into None, never flip them
        signs = (sign(yb, zb), sign(ya, za), sign(ya - yb, za - zb), sign(ya, yb))
        for mask in itertools.product((False, True), repeat=4):
            partial = pilot._diagnose_signs(*(None if m else s for m, s in zip(mask, signs)))
            assert all(p is None or p == f for p, f in zip(partial, full))


def test_float_sign_tolerance_never_certifies_close_values(monkeypatch):
    f = pilot._FloatScorer
    assert f._sign(1e-12, 1.0) is None and f._sign(-1e-12, 1.0) is None
    assert f._sign(0.0, 1.0) is None and f._sign(0.0, 0.0) is None
    assert f._sign(1e-6, 1.0) == 1 and f._sign(-1e-6, 1.0) == -1
    assert f._sign(1e-12, 1e-6) == 1  # tolerance is relative to the score scale
    # a huge tolerance makes every comparison between different profiles unresolved
    monkeypatch.setattr(pilot, "FLOAT_TOLERANCE", 10.0)
    r = pilot.evaluate_unit(unit(random_enc(5, 1), {"family": "power", "p": "1/2"}, HARM))
    assert r["counts"]["comparisons_unresolved"] > 0
    assert all(r["diagnostics"][k]["true"] == 0 for k in pilot.DIAGNOSTICS[:5])


def test_float_identical_profiles_are_exact_ties():
    # 2-cycle 0<->1 plus 2<->3: nodes 0 and 1 have identical profiles.
    enc = pilot.digraph_encoding(4, [(0, 1), (1, 0), (2, 3), (3, 2)])
    sc = pilot._FloatScorer(4, setting({"family": "power", "p": "1/2"}, HARM))
    p = pilot.reach_profiles(enc)
    assert p[0] == p[1] and sc._cmp(p[0], p[1]) == 0


# --- unit evaluation -------------------------------------------------------

def test_two_node_case_exact_values():
    s = setting(POW2, HARM)
    # arc 1->0 only: scores before (node0=1, node1=0); missing arc 0->1 (x=0,y=1,z=0)
    r = pilot.evaluate_unit(pilot.make_unit(pilot.digraph_encoding(2, [(1, 0)]), s))
    assert r["counts"] == {"missing_arcs": 1, "comparisons": 1, "comparisons_fully_resolved": 1,
                           "comparisons_unresolved": 0, "rank_eligible": 0,
                           "rank_hypothesis_unresolved": 0}
    d = r["diagnostics"]
    assert d["strict_score_improvement"]["true"] == 1
    assert all(d[k] == {"true": 0, "false": 1, "unresolved": 0} for k in pilot.DIAGNOSTICS[:5])
    # empty graph: two missing arcs, each y initially ties competitor x at 0 and then leads
    r = pilot.evaluate_unit(pilot.make_unit(pilot.digraph_encoding(2, []), s))
    assert r["counts"]["comparisons"] == 2 and r["counts"]["rank_eligible"] == 2
    assert r["diagnostics"]["strict_rank_failure"]["true"] == 0
    assert r["theorem_check"]["status"] == "not_applicable"
    # complete 2-digraph: no missing arcs, a valid zero-comparison unit
    r = pilot.evaluate_unit(pilot.make_unit(pilot.digraph_encoding(2, [(0, 1), (1, 0)]), s))
    assert r["counts"]["comparisons"] == 0 and r["counts"]["missing_arcs"] == 0
    # every n=2 digraph, every setting: no rank or gain failure (competitor x never gains)
    for arcs in itertools.chain.from_iterable(itertools.combinations([(0, 1), (1, 0)], k) for k in range(3)):
        for st in SETTINGS:
            res = pilot.evaluate_unit(pilot.make_unit(pilot.digraph_encoding(2, arcs), st))
            assert res["diagnostics"]["rank_axiom_failure"]["true"] == 0
            assert res["diagnostics"]["gain_dominance_failure"]["true"] == 0


def test_isolates_count_in_denominator_and_comparisons():
    enc = pilot.digraph_encoding(5, [(0, 1)])  # nodes 2, 3, 4 isolated
    s = setting(POW1, HARM)
    r = pilot.evaluate_unit(pilot.make_unit(enc, s))
    assert r["n"] == 5 and r["counts"]["missing_arcs"] == 19  # 5*4 - 1
    assert r["counts"]["comparisons"] == 19 * 4
    profiles = pilot.reach_profiles(enc)
    assert profiles[1] == (1, 1, 1, 1) and profiles[2] == (0, 0, 0, 0)
    scorer = pilot._ExactScorer(5, s)
    assert scorer.score(profiles[1]) == Fraction(1, 4)  # one source of four, g(1)=1
    assert scorer.score(profiles[2]) == 0
    # isolate vs isolate before the arc: initial tie, adding x->y must not lose it
    assert r["theorem_check"]["status"] == "pass"


def test_directed_asymmetry_changes_result():
    s = setting(POW1, HARM)
    a = pilot.evaluate_unit(pilot.make_unit(pilot.digraph_encoding(3, [(0, 1), (1, 2)]), s))
    b = pilot.evaluate_unit(pilot.make_unit(pilot.digraph_encoding(3, [(1, 0), (2, 1)]), s))
    assert a["key"] != b["key"] and pilot.reach_profiles(PATH3) != pilot.reach_profiles(
        pilot.digraph_encoding(3, [(1, 0), (2, 1)]))
    assert a["counts"] == b["counts"]  # same shape, different labelled profiles


def test_determinism_json_roundtrip_and_canonical_order():
    u = unit(random_enc(6, 2), {"family": "power", "p": "1/4"}, EXP12)
    r1, r2 = pilot.evaluate_unit(u), pilot.evaluate_unit(u)
    assert pilot.canonical_json(r1) == pilot.canonical_json(r2)
    assert json.loads(json.dumps(r1)) == r1 and json.loads(pilot.canonical_json(r1)) == r1
    assert pilot.result_digest(r1) == pilot.result_digest(r2)
    # provenance metadata is excluded from the result
    u2 = dict(u, source={"kind": "other"})
    assert pilot.evaluate_unit(u2) == r1
    # unit evaluated after unrelated work gives the same bytes (cache independence)
    for other in pilot.iter_random_units(5, SETTINGS[:2], count=4):
        pilot.evaluate_unit(other)
    assert pilot.canonical_json(pilot.evaluate_unit(u)) == pilot.canonical_json(r1)
    sets = [pilot.evaluate_unit(unit(random_enc(5, 0), POW2, HARM), max_witnesses=3)]
    assert sets[0]["witness_cap"] == 3


def test_evaluate_rejects_tampered_or_invalid_units():
    u = unit(PATH3, POW2, HARM)
    with pytest.raises(ValueError):
        pilot.evaluate_unit({**u, "key": "0" * 64})
    with pytest.raises(ValueError):
        pilot.evaluate_unit({**u, "setting": setting(POW1, HARM)})
    with pytest.raises(ValueError):
        pilot.make_unit(pilot.encode_graph(nx.Graph([(0, 1)])), setting(POW1, HARM))
    with pytest.raises(ValueError):
        pilot.make_unit(pilot.digraph_encoding(1, []), setting(POW1, HARM))
    with pytest.raises(ValueError):
        pilot.evaluate_unit(u, max_witnesses=-1)


def test_exact_versus_float_cross_check():
    for enc in [PATH3, random_enc(4, 0), random_enc(5, 1), random_enc(6, 2),
                pilot.digraph_encoding(4, [(0, 1), (1, 0), (2, 3)])]:
        for st in SETTINGS:
            if not pilot.is_exact_setting(st):
                continue
            u = pilot.make_unit(enc, st)
            exact = pilot.evaluate_unit(u)
            flt = pilot._evaluate(u, pilot.DEFAULT_MAX_WITNESSES, True)
            assert exact["arithmetic"] == "exact-rational" and flt["arithmetic"] == "float-tolerance"
            assert exact["counts"]["comparisons"] == flt["counts"]["comparisons"]
            for name in pilot.DIAGNOSTICS:
                e, f = exact["diagnostics"][name], flt["diagnostics"][name]
                # a float verdict, when given, must equal the exact one
                assert f["true"] <= e["true"] and f["false"] <= e["false"], (st["id"], name)
                assert e["unresolved"] == 0
                assert f["true"] + f["false"] + f["unresolved"] == e["true"] + e["false"]


def test_irrational_settings_use_float_and_report_unresolved_counts():
    st = setting({"family": "power", "p": "1/2"}, HARM)
    assert not pilot.is_exact_setting(st)
    r = pilot.evaluate_unit(pilot.make_unit(random_enc(6, 2), st))
    assert r["arithmetic"] == "float-tolerance" and r["float_tolerance"] == 1e-9
    c = r["counts"]
    assert c["comparisons"] == c["comparisons_fully_resolved"] + c["comparisons_unresolved"]
    for d in r["diagnostics"].values():
        assert d["true"] + d["false"] + d["unresolved"] == c["comparisons"]
    assert all(isinstance(v, float) for w in r["witnesses"]["reversal"] for v in w["scores"].values())


# --- theorem consistency ---------------------------------------------------

def test_known_concave_settings_have_no_failures_on_atlas_n_le_4():
    checked = 0
    for u in pilot.iter_atlas_units(CONCAVE, max_n=4):
        r = pilot.evaluate_unit(u)
        d = r["diagnostics"]
        assert r["theorem_check"]["status"] in ("pass", "pass_with_unresolved"), (u["key"], r)
        assert d["rank_axiom_failure"]["true"] == 0 and d["gain_dominance_failure"]["true"] == 0
        assert d["reversal"]["true"] == 0 and d["strict_lead_to_tie"]["true"] == 0
        assert r["theorem_violation"] is False
        pilot.assert_theorem_consistent(r)
        checked += 1
    assert checked > 500


def test_concave_settings_exhaustive_orientations_n_le_4():
    sub = [s for s in CONCAVE if s["discount"]["family"] == "harmonic"
           or s["discount"]["delta"] == "1/2"]
    count = 0
    for u in pilot.iter_atlas_units(sub, policies=("all_orientations",), max_n=4,
                                    max_orientation_edges=6):
        pilot.assert_theorem_consistent(pilot.evaluate_unit(u))
        count += 1
    # labelled variants 3**m: n=2: 1+3; n=3: 1+3+9+27; n=4: 1+3+9+9+27+27+27+81+81+243+729
    assert count == len(sub) * (4 + 40 + 1237)


def test_concave_settings_on_all_labelled_three_node_digraphs():
    pairs = [(u, v) for u in range(3) for v in range(3) if u != v]
    for k in range(7):
        for arcs in itertools.combinations(pairs, k):
            enc = pilot.digraph_encoding(3, arcs)
            for st in CONCAVE:
                pilot.assert_theorem_consistent(pilot.evaluate_unit(pilot.make_unit(enc, st)))


def test_concave_settings_on_seeded_random_graphs_with_float_and_exact_arithmetic():
    seen = set()
    for u in pilot.iter_random_units(2, CONCAVE, count=6, n_min=4, n_max=9):
        r = pilot.evaluate_unit(u)
        pilot.assert_theorem_consistent(r)
        seen.add(r["arithmetic"])
    assert seen == {"exact-rational", "float-tolerance"}


def test_nonconcave_settings_are_not_asserted():
    for st in SETTINGS:
        if st in CONCAVE:
            continue
        r = pilot.evaluate_unit(pilot.make_unit(random_enc(5, 1), st))
        assert r["theorem_check"]["status"] == "not_applicable"
        pilot.assert_theorem_consistent(r)  # never raises outside the proved regime
        assert not pilot.theorem_regime(st)["applies"]


def test_theorem_violation_is_reported_loudly(monkeypatch):
    def always_fail(self, yb, zb, ya, za):
        return (True, True, False, True, True, True, True)

    monkeypatch.setattr(pilot._ExactScorer, "outcome", always_fail)
    u = unit(PATH3, POW1, HARM)
    with pytest.warns(pilot.TheoremViolationWarning, match="THEOREM VIOLATION"):
        r = pilot.evaluate_unit(u)
    assert r["theorem_violation"] is True and r["theorem_check"]["status"] == "VIOLATION"
    assert r["theorem_check"]["rank_axiom_failures"] == r["counts"]["comparisons"] > 0
    assert r["theorem_check"]["violating_witnesses"]["rank_axiom_failure"]
    with pytest.raises(pilot.TheoremConsistencyError):
        pilot.assert_theorem_consistent(r)
    # outside the proved regime the same failures are data, not a violation
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        r2 = pilot.evaluate_unit(unit(PATH3, POW2, HARM))
    assert r2["theorem_check"]["status"] == "not_applicable" and not r2["theorem_violation"]


def test_declared_concave_but_nonconcave_exact_grid_is_an_error(monkeypatch):
    monkeypatch.setattr(pilot, "theorem_regime",
                        lambda s: {"applies": True, "reason": "forced"})
    with pytest.raises(ValueError, match="concave"):
        pilot.evaluate_unit(unit(PATH3, POW2, HARM))


def test_detection_is_not_vacuous_on_hand_checked_step_reversal():
    # n=3, arc 1->2, step at 3/4 (Q(r)=1 iff r >= 3/4, grid 0, 0, 1), harmonic g.
    # Adding 0->1 leaves y=1 at score 0 (counts (1,1)) but lifts z=2 from counts
    # (1,1) to (1,2), i.e. score 1/2*Q(2/2) = 1/2: a weak lead becomes a loss.
    st = setting({"family": "step", "threshold": "3/4"}, HARM)
    r = pilot.evaluate_unit(pilot.make_unit(pilot.digraph_encoding(3, [(1, 2)]), st))
    w = r["witnesses"]["reversal"]
    assert any(x["arc"] == [0, 1] and x["competitor"] == 2 and x["scores"] == {
        "y_before": "0", "z_before": "0", "y_after": "0", "z_after": "1/2"} for x in w)
    d = r["diagnostics"]
    assert d["reversal"]["true"] >= 1 and d["rank_axiom_failure"]["true"] >= 1
    assert d["gain_dominance_failure"]["true"] >= 1
    assert r["theorem_check"]["status"] == "not_applicable"
