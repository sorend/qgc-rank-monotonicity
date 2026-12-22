"""S4 enumeration core: configs, undirected edge-addition profiles, rank diagnostics, expressivity.

Whole-shard results are compared with a brute-force oracle that shares no code with the evaluator (networkx BFS,
direct Fraction OWA, ``diagnose_pair``).  Needs the nauty binaries; fails, never skips, without them.
"""
from fractions import Fraction
import hashlib
import itertools
import json

import networkx as nx
import pytest

from fuzzy_closeness import certificates, diagnostics, enumeration as E, nauty, pilot, scores

TOOL = nauty.tool_identity()
H = {'family': 'harmonic'}
X2 = {'family': 'exponential', 'delta': '1/2'}


def setting(q, g=H):
    return pilot.make_setting(q, g)


def power(p):
    return {'family': 'power', 'p': p}


P1, P2, P4, HALF = (setting(power(p)) for p in ('1', '2', '4', '1/2'))
P2X = setting(power('2'), X2)
RAMP = setting({'family': 'ramp', 'threshold': '3/10'})
STEP = setting({'family': 'step', 'threshold': '1/2'})
MOST = setting({'family': 'most', 'lo': '3/10', 'hi': '4/5'}, X2)


def config(cls='digraphs', mode='rank', n_min=2, n_max=4, settings=(P2,), **extra):
    return E.normalize_config({'class': cls, 'mode': mode, 'n_min': n_min, 'n_max': n_max,
                                'settings': list(settings), **extra})


def payload(cls, mode, n, s, res=0, mod=1):
    cfg = config(cls, mode, 2, max(n, 2), (s,))
    return E.unit_payload(cfg, TOOL, n, res, mod, cfg['settings'][0])


def graphs_of(cls, n):
    return [(c, p) for c, _, p in nauty.ShardStream(cls, n)]


def nx_graph(cls, n, pairs):
    g = nx.DiGraph() if cls == 'digraphs' else nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(pairs)
    return g


# --- configuration -----------------------------------------------------------------------------------

def test_normalize_config_is_idempotent_and_makes_shards_explicit():
    cfg = config('undirected_connected', n_min=3, n_max=6, shards={'default': 2, '5': 3}, settings=(P2, P4))
    assert cfg['shards'] == {'3': 2, '4': 2, '5': 3, '6': 2} and E.normalize_config(cfg) == cfg
    assert [(n, r, m) for n, r, m in E.shard_groups(cfg)][:3] == [(3, 0, 2), (3, 1, 2), (4, 0, 2)]
    assert len(E.shard_groups(cfg)) == 9


@pytest.mark.parametrize('change', [
    {'class': 'graphs'}, {'mode': 'speed'}, {'n_min': 1}, {'n_max': 7}, {'n_min': 5, 'n_max': 4}, {'settings': []},
    {'settings': [P2, P2]}, {'shards': {}}, {'shards': {'9': 2}}, {'shards': {'default': 0}},
    {'shards': {'default': True}}, {'max_witnesses': -1}, {'unknown': 1}, {'n_min': 2.0},
])
def test_invalid_enumeration_configs_are_refused(change):
    base = {'class': 'digraphs', 'mode': 'rank', 'n_min': 2, 'n_max': 4, 'settings': [P2]}
    with pytest.raises(ValueError):
        E.normalize_config({**base, **change})


def test_expressivity_refuses_float_settings_and_n_is_bounded_per_class():
    with pytest.raises(ValueError, match='exact-rational'):
        config(mode='expressivity', settings=(HALF,))
    with pytest.raises(ValueError):
        config('digraphs', n_max=7)
    config('undirected_all', n_max=9)


def test_unit_keys_are_deterministic_distinct_and_bind_the_tool():
    cfg = config(n_max=3, settings=(P2, P4), shards={'default': 2})
    units = list(E.iter_units(cfg, TOOL))
    keys = [E.unit_key(u) for u in units]
    assert len(units) == len(keys) == len(set(keys)) == 2 * 2 * 2 and keys == [E.unit_key(u) for u in E.iter_units(cfg, TOOL)]
    changed = {**TOOL, 'geng_sha256': '0' * 64}
    assert E.unit_key(E.unit_payload(cfg, changed, 2, 0, 2, P2)) != E.unit_key(E.unit_payload(cfg, TOOL, 2, 0, 2, P2))
    assert units[0]['expected_count'] is None and units[0]['class_total'] == 3
    assert E.unit_payload(config(n_max=3), TOOL, 3, 0, 1, P2)['expected_count'] == 16


# --- undirected edge-addition profiles against networkx ---------------------------------------------------------

@pytest.mark.parametrize('cls, n', [('undirected_all', 2), ('undirected_all', 3), ('undirected_all', 5),
                                    ('undirected_connected', 6)])
def test_undirected_before_and_after_profiles_match_networkx(cls, n):
    for code, pairs in graphs_of(cls, n):
        g = nx_graph(cls, n, pairs)
        data = E.graph_data(False, n, pairs)
        assert tuple(tuple(scores.incoming_profile(g, v).counts) for v in range(n)) == data.before
        present = set(pairs)
        assert data.missing == tuple((u, v) for u in range(n) for v in range(u + 1, n) if (u, v) not in present)
        for (u, v) in data.missing:
            h = g.copy()
            h.add_edge(u, v)
            assert data.after[(u, v)] == tuple(tuple(scores.incoming_profile(h, w).counts) for w in range(n)), code


def test_events_test_both_endpoints_for_edges_and_one_gainer_for_arcs():
    data = E.graph_data(False, 3, ((0, 1),))
    assert [(x, y) for x, y, _ in E.events_of(False, data)] == [(0, 2), (2, 0), (1, 2), (2, 1)]
    arcs = E.graph_data(True, 3, ((0, 1),))
    assert [(x, y) for x, y, _ in E.events_of(True, arcs)] == [(0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]


# --- rank diagnostics against a brute-force oracle -------------------------------------------------------------

def oracle_rank(cls, n, s):
    directed = cls == 'digraphs'
    names = pilot.DIAGNOSTICS
    allc = {k: [0, 0] for k in names}
    third = {k: [0, 0] for k in names}
    sizes = {k: None for k in E.WITNESS_DIAGNOSTICS}
    for code, pairs in graphs_of(cls, n):
        g = nx_graph(cls, n, pairs)
        before = {v: E.exact_owa(g, v, s) for v in range(n)}
        for u in range(n):
            for v in range(n):
                if u == v or g.has_edge(u, v) or (not directed and u > v):
                    continue
                h = g.copy()
                h.add_edge(u, v)
                after = {w: E.exact_owa(h, w, s) for w in range(n)}
                for x, y in ([(u, v)] if directed else [(u, v), (v, u)]):
                    for z in range(n):
                        if z == y:
                            continue
                        d = diagnostics.diagnose_pair(before[y], before[z], after[y], after[z])
                        for name in names:
                            flag = getattr(d, name)
                            allc[name][0 if flag else 1] += 1
                            if z != x:
                                third[name][0 if flag else 1] += 1
                            if flag and name in sizes and (sizes[name] is None or len(pairs) < sizes[name]):
                                sizes[name] = len(pairs)
    return allc, third, sizes


@pytest.mark.parametrize('cls, n, s', [
    ('digraphs', 4, P2), ('digraphs', 4, RAMP), ('digraphs', 3, STEP), ('digraphs', 4, MOST),
    ('undirected_connected', 5, P2), ('undirected_connected', 5, P1), ('undirected_all', 5, setting(power('4'), X2)),
    ('undirected_all', 4, STEP), ('undirected_all', 5, RAMP),
])
def test_rank_shard_tallies_equal_the_brute_force_oracle(cls, n, s):
    result = E.evaluate_rank_shard(payload(cls, 'rank', n, s))
    allc, third, sizes = oracle_rank(cls, n, s)
    for name in pilot.DIAGNOSTICS:
        d, t = result['diagnostics'][name], result['diagnostics_third_party'][name]
        assert (d['true'], d['false'], d['unresolved']) == (*allc[name], 0), name
        assert (t['true'], t['false'], t['unresolved']) == (*third[name], 0), name
    for name, size in sizes.items():
        found = result['minimum_witnesses'][name]
        assert (found is None) == (size is None) and (found is None or found['size'] == size), name
    assert result['counts']['comparisons'] == sum(allc['reversal']) and result['coverage']['processed'] == len(
        graphs_of(cls, n))


def test_directed_accumulator_equals_the_pilot_evaluator_on_every_digraph():
    for s in (P2, HALF, RAMP, setting(power('4'), X2)):
        acc = E.RankAccumulator('digraphs', 4, s, 3)
        merged = {name: [0, 0, 0] for name in pilot.DIAGNOSTICS}
        comparisons = 0
        for code, pairs in graphs_of('digraphs', 4):
            acc.add(code, pairs)
            r = pilot.evaluate_unit(pilot.make_unit(pilot.digraph_encoding(4, pairs), s), max_witnesses=0)
            comparisons += r['counts']['comparisons']
            for name, t in r['diagnostics'].items():
                for i, k in enumerate(('true', 'false', 'unresolved')):
                    merged[name][i] += t[k]
        assert acc.comparisons == comparisons
        assert {k: list(v) for k, v in acc.tally.items()} == merged, s['id']


def test_ordinary_reversal_strict_lead_to_tie_strict_rank_and_gain_dominance_stay_distinct():
    result = E.evaluate_rank_shard(payload('digraphs', 'rank', 4, STEP))
    tally = {k: v['true'] for k, v in result['diagnostics'].items()}
    assert tally['rank_axiom_failure'] == tally['reversal'] + tally['strict_lead_to_tie']  # disjoint by definition
    assert tally['strict_rank_failure'] >= tally['rank_axiom_failure'] and tally['gain_dominance_failure'] > 0
    assert len({tally[k] for k in ('reversal', 'strict_lead_to_tie', 'strict_rank_failure', 'gain_dominance_failure')}) > 2


def test_memoization_never_changes_a_result(monkeypatch):
    p = payload('undirected_connected', 'rank', 6, P2X)
    full = E.evaluate_rank_shard(p)
    monkeypatch.setattr(E, 'MEMO_LIMIT', 1)
    assert E.evaluate_rank_shard(p) == full


def test_float_settings_report_unresolved_comparisons_and_never_negative_findings():
    s = setting(power('1/10'), X2)
    result = E.evaluate_rank_shard(payload('undirected_connected', 'rank', 6, s))
    assert result['arithmetic'] == 'float-tolerance' and result['float_tolerance'] == pilot.FLOAT_TOLERANCE
    c = result['counts']
    assert c['comparisons_fully_resolved'] + c['comparisons_unresolved'] == c['comparisons']
    assert E.unresolved_count(result) == c['comparisons_unresolved']


def test_shard_results_add_up_to_the_unsplit_result():
    whole = E.evaluate_rank_shard(payload('digraphs', 'rank', 5, P2))
    parts = [E.evaluate_rank_shard(payload('digraphs', 'rank', 5, P2, res, 3)) for res in range(3)]
    assert sum(p['counts']['graphs'] for p in parts) == whole['counts']['graphs'] == 9608
    for name in pilot.DIAGNOSTICS:
        for k in ('true', 'false', 'unresolved'):
            assert sum(p['diagnostics'][name][k] for p in parts) == whole['diagnostics'][name][k]
    for name in E.WITNESS_DIAGNOSTICS:
        sizes = [p['minimum_witnesses'][name]['size'] for p in parts if p['minimum_witnesses'][name]]
        whole_min = whole['minimum_witnesses'][name]
        assert (min(sizes) if sizes else None) == (whole_min['size'] if whole_min else None)


def test_coverage_fingerprint_counts_and_known_class_size_are_enforced(monkeypatch):
    p = payload('undirected_connected', 'rank', 4, P2)
    result = E.evaluate_rank_shard(p)
    codes = [c for c, _, _ in nauty.ShardStream('undirected_connected', 4)]
    assert result['coverage'] == {'generated': 6, 'processed': 6, 'expected': 6,
                                  'codes_sha256': hashlib.sha256(''.join(c + '\n' for c in codes).encode()).hexdigest()}
    monkeypatch.setitem(nauty.KNOWN_COUNTS['undirected_connected'], 4, 7)
    with pytest.raises(nauty.NautyError, match='known class size'):
        E.evaluate_rank_shard(payload('undirected_connected', 'rank', 4, P2))


# --- the S3 theorem regime ---------------------------------------------------------------------------------------

@pytest.mark.parametrize('s', [P1, HALF, RAMP, setting(power('1/4'), X2), setting(power('1'), H)])
def test_concave_quantifier_and_convex_discount_give_no_rank_axiom_or_gain_failure_on_every_digraph(s):
    for n in (2, 3, 4, 5):
        result = E.evaluate_rank_shard(payload('digraphs', 'rank', n, s))
        t = result['theorem_check']
        assert t['applies'] and t['status'] in ('pass', 'pass_with_unresolved') and not result['theorem_violation']
        assert t['rank_axiom_failures'] == t['gain_dominance_failures'] == 0, (s['id'], n)
        assert E.violation_reason(result) is None


def test_the_directed_theorem_is_not_applied_to_undirected_edge_addition():
    result = E.evaluate_rank_shard(payload('undirected_all', 'rank', 5, P1))
    assert result['theorem_check']['status'] == 'not_applicable' and not result['theorem_violation']
    assert E.violation_reason(result) is None


def test_a_theorem_violation_is_reported_loudly_never_as_data(monkeypatch):
    real = E.RankAccumulator.__init__

    def init(self, *a, **k):
        real(self, *a, **k)
        self.regime = {'applies': True, 'quantifier_concave': True, 'discount_convex': True, 'reason': 'forced'}
    monkeypatch.setattr(E.RankAccumulator, '__init__', init)
    result = E.evaluate_rank_shard(payload('digraphs', 'rank', 4, P2))  # r^2 is not concave: failures occur
    assert result['theorem_violation'] and result['theorem_check']['status'] == 'VIOLATION'
    reason = E.violation_reason(result)
    assert 'THEOREM VIOLATION' in reason and 'digraphs' in reason


def test_a_declared_concave_quantifier_that_is_not_concave_is_refused(monkeypatch):
    monkeypatch.setattr(E, '_regime', lambda cls, s: {'applies': True, 'reason': 'forced'})
    with pytest.raises(ValueError, match='not concave'):
        E.RankAccumulator('digraphs', 4, P2, 3)


# --- linear expressivity -------------------------------------------------------------------------------------------

def test_hand_checked_systems_are_classified_with_exact_certificates():
    # a >> b and b >> a on the same coordinates: w2 - w1 >= 1 and w1 - w2 >= 1, impossible; lambda = (1/2, 1/2)
    v = E.classify_system(((-1, 1), (1, -1)))
    assert v['free'][0] == v['nonnegative'][0] == 'separated'
    assert certificates.check_alternative([[-1, 1], [1, -1]], v['free'][1], 'free')
    assert sum(v['free'][1]) == 1 and v['free'][1][0] == v['free'][1][1] == Fraction(1, 2)
    # -w1 - w2 >= 1: reproducible with a negative weight, impossible for w >= 0 (lambda = 1)
    v = E.classify_system(((-1, -1),))
    assert v['free'][0] == 'reproducible' and v['nonnegative'][0] == 'separated'
    assert certificates.check_primal([[-1, -1]], v['free'][1], 'free') and min(v['free'][1]) < 0
    assert certificates.check_alternative([[-1, -1]], v['nonnegative'][1], 'nonnegative')
    # w1 >= 1 and w2 >= 1: both classes reproducible
    v = E.classify_system(((1, 0), (0, 1)))
    assert v['free'][0] == v['nonnegative'][0] == 'reproducible' and min(v['nonnegative'][1]) >= 0
    # the free class can only be at least as separated as ... never less: free-separated implies nonneg-separated
    v = E.classify_system(((1, -1), (-1, 1), (0, 1)))
    assert v['free'][0] == 'separated' and v['nonnegative'][0] == 'separated'


def test_a_real_seven_node_witness_is_hand_checkable():
    """Undirected graph F?beo (7 nodes, 8 edges), Q(r) = r^2, g(t) = (1/2)^t.  Nodes 1 and 5 and nodes 0 and 6:
    score(1) = 5/18 > score(5) = 79/288 and score(6) = 31/96 > score(0) = 5/16, but the reach rows are
    R1 - R5 = (-1, 1, 0, 0, 0, 0) and R6 - R0 = (1, -1, 0, 0, 0, 0), which sum to zero: a linear score
    sum_t w_t R_t would need w2 - w1 >= 1 and w1 - w2 >= 1."""
    s = P2X
    n, edges = nauty.parse_graph6('F?beo')
    assert (n, len(edges)) == (7, 8)
    g = nx_graph('undirected_all', n, edges)
    profile = {v: [sum(1 for d in nx.single_source_shortest_path_length(g, v).values() if 0 < d <= t)
                   for t in range(1, 7)] for v in range(7)}
    assert profile[0] == [3, 6, 6, 6, 6, 6] and profile[1] == [2, 6, 6, 6, 6, 6]
    assert profile[5] == [3, 5, 6, 6, 6, 6] and profile[6] == [4, 5, 6, 6, 6, 6]
    # hand evaluation of the reach identity with N = 6, g_t = 2^-t, Q = r^2
    def score(counts):
        gt = [Fraction(1, 2 ** t) for t in range(1, 8)]
        return sum((gt[t] - gt[t + 1]) * Fraction(counts[t], 6) ** 2 for t in range(5)) + gt[5] * Fraction(counts[5], 6) ** 2
    assert score(profile[0]) == Fraction(5, 16) and score(profile[1]) == Fraction(5, 18)
    assert score(profile[5]) == Fraction(79, 288) and score(profile[6]) == Fraction(31, 96)
    assert score(profile[1]) > score(profile[5]) and score(profile[6]) > score(profile[0])
    assert [E.exact_owa(g, v, s) for v in (0, 1, 5, 6)] == [score(profile[v]) for v in (0, 1, 5, 6)]
    acc = E.ExpressivityAccumulator('undirected_all', 7, s, 5)
    acc.add('F?beo', edges)
    assert acc.counts['free'] == {'reproducible': 0, 'separated': 1, 'unresolved': 0}
    witness = acc._witness('free', acc.best['free'])
    assert E.verify_expressivity_witness(witness, s) == []
    assert witness['scores'][0] == '5/16' and [r['vector'] for r in witness['rows']].count([-1, 1, 0, 0, 0, 0]) == 1


def test_the_smallest_certified_witness_of_the_all_graph_class_at_seven_nodes():
    result = E.evaluate_expressivity_shard(payload('undirected_all', 'expressivity', 7, P2X))
    assert result['classes']['free']['separated'] == result['classes']['nonnegative']['separated'] == 4
    w = result['smallest_witness']['free']
    assert (w['graph'], w['size'], w['n']) == ('F?beo', 8, 7) and result['unresolved_total'] == 0
    assert E.verify_expressivity_witness(w, P2X) == []
    assert result['classes']['free']['reproducible'] + 4 == result['counts']['graphs'] == 1044


def test_witness_verification_rejects_every_tampering():
    result = E.evaluate_expressivity_shard(payload('undirected_all', 'expressivity', 7, P2X))
    w = result['smallest_witness']['free']
    assert E.verify_expressivity_witness(w, P2X) == []
    for mutate in (
            lambda x: x.__setitem__('lambda', ['1/2', '0', '1/3', '0', '0']),
            lambda x: x['scores'].__setitem__(0, '5/17'),
            lambda x: x['profiles'][0].__setitem__(0, 4),
            lambda x: x['rows'][0]['vector'].__setitem__(0, -2),
            lambda x: x['rows'][0].update(high=5, low=1),
            lambda x: x.__setitem__('rows', x['rows'][1:]),
            lambda x: x.__setitem__('graph', 'F?bdo'),
            lambda x: x.__setitem__('class', 'other'),
    ):
        bad = json.loads(json.dumps(w))
        mutate(bad)
        assert E.verify_expressivity_witness(bad, P2X), mutate
    assert E.verify_expressivity_witness(w, P4)  # another setting


def test_the_linear_control_has_zero_separations_in_both_classes():
    for cls, n in (('digraphs', 5), ('undirected_all', 7), ('undirected_connected', 8)):
        for s in (P1, setting(power('1'), X2)):
            r = E.evaluate_expressivity_shard(payload(cls, 'expressivity', n, s) if n < 8 else
                                              payload(cls, 'expressivity', n, s, 1, 16))
            assert r['linear_control']
            for c in E.LP_CLASSES:
                assert r['classes'][c]['separated'] == 0 and r['classes'][c]['unresolved'] == 0, (cls, n, c)


def test_a_certified_separation_of_the_linear_control_aborts_the_unit(monkeypatch):
    real = E.classify_system
    monkeypatch.setattr(E, 'classify_system', lambda m: {**real(m), 'free': ('separated', (Fraction(1),)),
                                                          'nonnegative': ('separated', (Fraction(1),))})
    with pytest.raises(E.LinearControlViolation):
        E.evaluate_expressivity_shard(payload('digraphs', 'expressivity', 3, P1))


def test_contradictory_certificates_are_a_consistency_error_not_data(monkeypatch):
    primal = certificates.DiscoveryResult('primal_certified', (Fraction(1), Fraction(1)), 0, None, ())
    alt = certificates.DiscoveryResult('alternative_certified', (Fraction(1, 2), Fraction(1, 2)), 2, 0, ())
    answers = iter([alt, primal])
    monkeypatch.setattr(certificates, 'discover', lambda m, d, **k: next(answers))
    monkeypatch.setattr(certificates, 'check_alternative', lambda *a: False)
    with pytest.raises(E.ConsistencyError):
        E.classify_system(((-1, 1), (1, -1)))


def test_unresolved_is_never_counted_as_separated(monkeypatch):
    def unresolved(matrix, domain, **k):
        return certificates.DiscoveryResult('unresolved', None, 2, 2, ('forced',))
    monkeypatch.setattr(certificates, 'discover', unresolved)
    r = E.evaluate_expressivity_shard(payload('undirected_all', 'expressivity', 7, P2X))
    for c in E.LP_CLASSES:
        assert r['classes'][c]['separated'] == 0 and r['classes'][c]['unresolved'] > 0
    assert r['smallest_witness'] == {'free': None, 'nonnegative': None} and r['unresolved_total'] > 0
    assert r['unresolved_reasons'] == {'unresolved': r['classes']['free']['unresolved'] +
                                       r['classes']['nonnegative']['unresolved']}
    failure = certificates.DiscoveryResult('numerical_failure', None, 4, None, ('forced',))
    monkeypatch.setattr(certificates, 'discover', lambda m, d, **k: failure)
    r = E.evaluate_expressivity_shard(payload('undirected_all', 'expressivity', 5, P2X))
    assert 'numerical_failure' in r['unresolved_reasons'] and r['classes']['free']['separated'] == 0


def test_a_larger_denominator_retry_can_resolve_a_solver_result(monkeypatch):
    real = certificates.discover
    calls = []

    def discover(matrix, domain, **kw):
        calls.append(kw.get('max_denominator'))
        if kw.get('max_denominator') is None:
            return certificates.DiscoveryResult('unresolved', None, 2, 2, ('first pass',))
        return real(matrix, domain, **kw)
    monkeypatch.setattr(certificates, 'discover', discover)
    v = E.classify_system(((-1, 1), (1, -1)))
    assert v['free'][0] == 'separated' and v['solver_calls'] == 2 and calls == [None, E.RETRY_DENOMINATOR]


def test_the_adjacent_level_system_is_equivalent_to_the_full_preference_system():
    for s in (P2X, STEP, MOST):
        sc = pilot._ExactScorer(6, s)
        for code, pairs in graphs_of('undirected_all', 6):
            profiles = E.reach_profiles(False, 6, pairs)
            adjacent = E.strict_system(profiles, sc)
            full = tuple(sorted({tuple(x - y for x, y in zip(a, b)) for a in profiles for b in profiles
                                 if sc.score(a) > sc.score(b)}))
            assert (not adjacent) == (not full)
            if adjacent:
                verdict = E.classify_system(adjacent)
                for domain in ('free', 'nonnegative'):
                    status, cert = verdict[domain]
                    if status == 'reproducible':  # the adjacent rows imply every full row with margin >= 1
                        assert certificates.check_primal([list(r) for r in full], cert, domain), code


def test_expressivity_shard_additivity_and_smallest_witness_across_shards():
    whole = E.evaluate_expressivity_shard(payload('undirected_all', 'expressivity', 7, P2X))
    parts = [E.evaluate_expressivity_shard(payload('undirected_all', 'expressivity', 7, P2X, r, 3)) for r in range(3)]
    for c in E.LP_CLASSES:
        for k in ('reproducible', 'separated', 'unresolved'):
            assert sum(p['classes'][c][k] for p in parts) == whole['classes'][c][k]
        found = [p['smallest_witness'][c] for p in parts if p['smallest_witness'][c]]
        best = min(found, key=lambda w: (w['size'], w['graph']))
        assert (best['graph'], best['size']) == (whole['smallest_witness'][c]['graph'], whole['smallest_witness'][c]['size'])


def test_results_are_json_strict_and_deterministic():
    for p in (payload('undirected_all', 'rank', 5, P2), payload('undirected_all', 'expressivity', 7, P2X)):
        a, b = E.evaluate_shard(p), E.evaluate_shard(p)
        assert a == b and json.loads(pilot.canonical_json(a)) == a


def test_rank_witnesses_are_independently_verified_and_tampering_is_caught():
    result = E.evaluate_rank_shard(payload('undirected_connected', 'rank', 6, P2))
    checked = 0
    for name in E.WITNESS_DIAGNOSTICS:
        for w in result['witnesses'][name] + ([result['minimum_witnesses'][name]] if result['minimum_witnesses'][name] else []):
            assert E.verify_rank_witness(w, 'undirected_connected', P2, name) == [], (name, w)
            checked += 1
    assert checked > 5
    w = json.loads(json.dumps(result['minimum_witnesses']['reversal'] or result['witnesses']['rank_axiom_failure'][0]))
    w['scores']['y_after'] = str(Fraction(w['scores']['y_after']) + Fraction(1, 100))
    assert E.verify_rank_witness(w, 'undirected_connected', P2, 'reversal')
    w = json.loads(json.dumps(result['witnesses']['rank_axiom_failure'][0]))
    w['event'] = list(reversed(w['event']))
    w['competitor'] = w['event'][1]
    assert E.verify_rank_witness(w, 'undirected_connected', P2, 'rank_axiom_failure')
