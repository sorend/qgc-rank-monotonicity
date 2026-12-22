import math
from decimal import Decimal, localcontext
from itertools import permutations

import networkx as nx
import pytest

from fuzzy_closeness import (
    ReachProfile, exponential_discount, exponential_quantifier, harmonic_discount,
    incoming_profile, linear_score, most_quantifier, owa_score, power_mean,
    power_quantifier, ramp_quantifier, reach_score, step_quantifier,
)


def digraph(nodes, edges):
    g = nx.DiGraph()
    g.add_nodes_from(nodes)
    g.add_edges_from(edges)
    return g


def test_incoming_disconnected_and_terminal_tail():
    g = digraph(range(5), [(0, 1), (1, 2)])
    profile = incoming_profile(g, 2)
    assert profile == ReachProfile(5, (1, 2, 2, 2))
    assert owa_score(g, 2, lambda x: x, harmonic_discount) == pytest.approx(0.375)
    assert reach_score(profile, lambda x: x, harmonic_discount) == pytest.approx(0.375)
    assert incoming_profile(g, 0).counts == (0, 0, 0, 0)
    assert reach_score(incoming_profile(g, 0), power_quantifier(0.5), harmonic_discount) == 0
    assert owa_score(g.reverse(), 2, lambda x: x, harmonic_discount) == 0
    # D=1: a truncated sum of finite drops alone would incorrectly give zero.
    assert reach_score(incoming_profile(g, 1), lambda x: x, harmonic_discount) == 0.25


def test_two_nodes_reciprocal_ties_and_undirected():
    for g in [digraph([0, 1], [(0, 1), (1, 0)]), nx.path_graph(2)]:
        assert [incoming_profile(g, v).counts for v in g] == [(1,), (1,)]
        for v in g:
            assert owa_score(g, v, step_quantifier(1), exponential_discount(0.5)) == 0.5
            assert reach_score(incoming_profile(g, v), step_quantifier(1), exponential_discount(0.5)) == 0.5


@pytest.mark.parametrize("quantifier", [power_quantifier(0.1), power_quantifier(1),
    power_quantifier(4), most_quantifier, ramp_quantifier(0.3), step_quantifier(0.5),
    step_quantifier(1), exponential_quantifier(-1000), exponential_quantifier(0),
    exponential_quantifier(1000)])
@pytest.mark.parametrize("discount", [harmonic_discount, exponential_discount(0.25),
    lambda t: {1: 1, 2: 1, 3: 0.2, 4: 0.2}[t]])
def test_independent_owa_and_reach_identity(quantifier, discount):
    g = digraph(range(5), [(0, 1), (1, 2), (0, 2), (2, 3), (3, 2)])
    for node in g:
        assert owa_score(g, node, quantifier, discount) == pytest.approx(
            reach_score(incoming_profile(g, node), quantifier, discount), abs=1e-14)


def test_permutation_invariance_and_identical_curves():
    g = digraph(range(5), [(0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (3, 4)])
    mapping = {0: 'z', 1: 'a', 2: 'q', 3: 'b', 4: 'x'}
    h = nx.relabel_nodes(g, mapping)
    q = power_quantifier(2)
    for v in g:
        assert incoming_profile(g, v) == incoming_profile(h, mapping[v])
        assert owa_score(g, v, q, harmonic_discount) == owa_score(h, mapping[v], q, harmonic_discount)
    assert incoming_profile(g, 2) == incoming_profile(g, 3)
    assert owa_score(g, 2, q, harmonic_discount) == owa_score(g, 3, q, harmonic_discount)
    for order in permutations(range(4)):
        small = digraph(order, [(0, 2), (1, 2), (2, 3)])
        assert owa_score(small, 3, q, harmonic_discount) == pytest.approx(owa_score(
            digraph(range(4), [(0, 2), (1, 2), (2, 3)]), 3, q, harmonic_discount))


def test_step_equality_and_plateaus():
    q = step_quantifier(0.5)
    assert [q(x) for x in (0, 0.49, 0.5, 1)] == [0, 0, 1, 1]
    assert [most_quantifier(x) for x in (0, 0.3, 0.8, 1)] == [0, 0, 1, 1]
    assert [ramp_quantifier(0.3)(x) for x in (0, 0.3, 1)] == [0, 1, 1]


@pytest.mark.parametrize("c", [5e-324, -5e-324, 1e-320, -1e-320, 0.0])
def test_exponential_quantifier_subnormal_limit_and_scores(c):
    q = exponential_quantifier(c)
    for r in (0.0, 5e-324, 1e-300, 0.25, 0.5, 0.75, math.nextafter(1.0, 0.0), 1.0):
        assert q(r) == pytest.approx(r, rel=2e-15, abs=0)
    graph = digraph(range(3), [(0, 1)])
    assert owa_score(graph, 1, q, harmonic_discount) == pytest.approx(0.5, abs=0)
    assert reach_score(incoming_profile(graph, 1), q, harmonic_discount) == pytest.approx(0.5, abs=0)


@pytest.mark.parametrize("c", [5e-324, -5e-324, 1e-8, -1e-8, 0.5, -0.5, 1000, -1000])
@pytest.mark.parametrize("r", [5e-324, 1e-300, 0.2, 0.5, 0.8, math.nextafter(1.0, 0.0)])
def test_exponential_quantifier_decimal_oracle(c, r):
    # High precision is needed when both c and c*r are subnormal.
    with localcontext() as ctx:
        ctx.prec = 850
        dc, dr = Decimal.from_float(c), Decimal.from_float(r)
        expected = float(((dc * dr).exp() - 1) / (dc.exp() - 1))
    assert exponential_quantifier(c)(r) == pytest.approx(expected, rel=3e-14, abs=0)


@pytest.mark.parametrize("c", [5e-324, 1e-8, 0.5, 10, 1000])
@pytest.mark.parametrize("r", [0.0, 0.25, 0.5, 0.75, 1.0])
def test_exponential_quantifier_sign_symmetry(c, r):
    positive = exponential_quantifier(c)(r)
    negative_dual = 1 - exponential_quantifier(-c)(1 - r)
    assert positive == pytest.approx(negative_dual, abs=2e-15)


def test_exponential_quantifier_largest_finite_parameter():
    for c in (1e308, -1e308):
        q = exponential_quantifier(c)
        assert q(0) == 0
        assert q(1) == 1
        assert 0 <= q(5e-324) <= q(0.5) <= 1


def test_hand_computed_nonlinear_disconnected_owa_and_flat_tail():
    g = digraph(range(5), [(0, 1), (1, 2), (2, 3)])
    # Sorted memberships are (1, 1/2, 1/3, 0); Q grid weights
    # for "most" are (0, 2/5, 1/2, 1/10).
    assert owa_score(g, 3, most_quantifier, harmonic_discount) == pytest.approx(11 / 30)
    assert reach_score(incoming_profile(g, 3), most_quantifier, harmonic_discount) == pytest.approx(11 / 30)
    assert owa_score(g, 3, step_quantifier(0.5), harmonic_discount) == 0.5
    # A finite constant prefix followed by zero has a nonzero terminal drop.
    flat_prefix = lambda t: 0.5
    assert reach_score(incoming_profile(g, 3), step_quantifier(0.5), flat_prefix) == 0.5


def test_linear_control_and_equal_importance_power_mean_reduction():
    g = digraph(range(5), [(0, 1), (1, 2), (2, 3)])
    profile = incoming_profile(g, 3)
    n = profile.n - 1
    discounts = [harmonic_discount(t) for t in range(1, n + 1)]
    weights = [(discounts[i] - discounts[i + 1]) / n for i in range(n - 1)] + [discounts[-1] / n]
    assert linear_score(profile, weights) == pytest.approx(reach_score(profile, lambda x: x, harmonic_discount))
    assert linear_score(profile, [-1, 0, 1, 0]) == 2
    memberships = (1, 1 / 2, 1 / 3, 0)
    for p in (0.5, 1, 2, 4):
        mean = power_mean(memberships, p)
        powered_discount = lambda t: harmonic_discount(t) ** p
        linear = reach_score(profile, lambda x: x, powered_discount)
        assert mean ** p == pytest.approx(linear)
        # De Morgan dual of the equal-weight mean, not an OWA equivalence.
        dual = 1 - power_mean(tuple(1 - x for x in memberships), p)
        assert 0 <= dual <= 1
    assert power_mean((0.25, 1), 0) == pytest.approx(0.5)
    assert power_mean((0.25, 1), -1) == pytest.approx(0.4)
    for p in (0, -1):
        with pytest.raises(ValueError):
            power_mean((0, 1), p)


@pytest.mark.parametrize("p", [1e-12, -1e-12, 1e-16, -1e-16, 5e-324, -5e-324])
def test_power_mean_small_nonzero_orders(p):
    assert power_mean((0.25, 1), p) == pytest.approx(0.5, abs=2e-13)
    assert power_mean((1e-200, 1e-100, 1), p) == pytest.approx(1e-100, rel=4e-8, abs=0)


@pytest.mark.parametrize("p", [1e-4, -1e-4, 1e-12, -1e-12, 1e-16, -1e-16])
def test_power_mean_against_high_precision_decimal(p):
    with localcontext() as ctx:
        ctx.prec = 80
        dp = Decimal(str(p))
        values = [Decimal('0.01'), Decimal('0.3'), Decimal('1')]
        mean = sum((dp * x.ln()).exp() for x in values) / len(values)
        expected = (mean.ln() / dp).exp()
    assert power_mean((0.01, 0.3, 1), p) == pytest.approx(float(expected), rel=3e-15)


def test_upper_aiwa_disconnected_counts_and_reversed_order():
    graph = digraph(range(5), [(0, 1), (1, 2), (2, 3)])
    # Hand-derived exact-distance counts h(1), h(2), h(3), h(infinity).
    cases = {0: (0, 0, 0, 4), 1: (1, 0, 0, 3),
             2: (1, 1, 0, 2), 3: (1, 1, 1, 1), 4: (0, 0, 0, 4)}
    for p in (1, 2, 4):
        totals = {}
        upper = {}
        lower_totals = {}
        lower = {}
        for node, (h1, h2, h3, hinf) in cases.items():
            counts = (h1, h2, h3)
            complements = (0, 1 / 2, 2 / 3)
            total = sum(h * x ** p for h, x in zip(counts, complements)) + hinf
            total_lower = sum(h * x ** p for h, x in zip(counts, (1, 1/2, 1/3)))
            # Reconstruct per-source memberships directly from NetworkX paths,
            # independently of the scorer's profile and reach calculation.
            ds = [nx.shortest_path_length(graph, u, node) if nx.has_path(graph, u, node)
                  else None for u in graph if u != node]
            memberships = tuple(0 if d is None else 1 / d for d in ds)
            score = 1 - power_mean(tuple(1-x for x in memberships), p)
            assert score == pytest.approx(1 - (total / 4) ** (1 / p))
            lower_score = power_mean(memberships, p)
            assert lower_score == pytest.approx((total_lower / 4) ** (1 / p))
            if p == 1:
                assert score == pytest.approx(sum(memberships) / 4)
            totals[node], upper[node], lower_totals[node] = total, score, total_lower
            lower[node] = lower_score
        assert totals[3] < totals[2] < totals[1] < totals[0] == totals[4]
        assert upper[3] > upper[2] > upper[1] > upper[0] == upper[4] == 0
        assert lower_totals[3] > lower_totals[2] > lower_totals[1] > lower_totals[0]
        assert lower[3] > lower[2] > lower[1] > lower[0] == lower[4]
    star = digraph(range(5), [(0, 4), (1, 4), (2, 4), (3, 4)])
    memberships = tuple(1 / nx.shortest_path_length(star, u, 4) for u in range(4))
    assert 1 - power_mean(tuple(1 - x for x in memberships), 2) == 1


def test_distance_power_mean_reciprocity_and_infinite_distance():
    distances = (1, 2, 3)
    for p in (0.5, 1, 2, 4):
        # General-domain negative-order distance mean; independent of the
        # membership-only power_mean API.
        distance_mean = (sum(d ** -p for d in distances) / len(distances)) ** (-1 / p)
        assert power_mean(tuple(1 / d for d in distances), p) == pytest.approx(1 / distance_mean)
        with_infinity = power_mean((1, 1 / 2, 1 / 3, 0), p)
        assert with_infinity == pytest.approx((sum(d ** -p for d in distances) / 4) ** (1 / p))
        extended_distance_mean = (sum(d ** -p for d in distances) / 4) ** (-1 / p)
        assert with_infinity == pytest.approx(1 / extended_distance_mean)


@pytest.mark.parametrize("graph,node", [
    (nx.Graph(), 0), (nx.empty_graph(1), 0), (nx.empty_graph(2), 3),
    (nx.MultiGraph([(0, 1)]), 0), (nx.Graph([(0, 0), (0, 1)]), 0),
    (nx.Graph([(0, 1, {'weight': 1})]), 0),
])
def test_invalid_graphs(graph, node):
    with pytest.raises(ValueError):
        incoming_profile(graph, node)


@pytest.mark.parametrize("counts", [(0,), (1, 0), (-1, 1), (0, 3), (0, 1.0), (False, 1)])
def test_invalid_profiles(counts):
    with pytest.raises(ValueError):
        ReachProfile(3, counts)


@pytest.mark.parametrize("q", [lambda r: 0.1, lambda r: 1, lambda r: -r,
    lambda r: math.nan, lambda r: {0: 0, 0.5: 0.9, 1: 1}[r] if r != 0.5 else 1.1])
def test_invalid_quantifiers(q):
    with pytest.raises(ValueError):
        reach_score(ReachProfile(3, (1, 2)), q, harmonic_discount)


def test_decreasing_grid_quantifier_is_rejected():
    with pytest.raises(ValueError):
        reach_score(ReachProfile(4, (1, 2, 3)),
                    lambda r: {0: 0, 1 / 3: 0.8, 2 / 3: 0.2, 1: 1}[r],
                    harmonic_discount)


@pytest.mark.parametrize("discount", [lambda t: -1, lambda t: math.inf, lambda t: t])
def test_invalid_discounts(discount):
    with pytest.raises(ValueError):
        reach_score(ReachProfile(3, (1, 2)), lambda x: x, discount)


def test_invalid_parameters_and_weights():
    for call in [lambda: power_quantifier(0), lambda: ramp_quantifier(0),
                 lambda: step_quantifier(0), lambda: exponential_discount(1),
                 lambda: harmonic_discount(0), lambda: exponential_quantifier(math.inf),
                 lambda: power_mean([], 1), lambda: power_mean([1.1], 1),
                 lambda: linear_score(ReachProfile(2, (1,)), [math.nan]),
                 lambda: linear_score(ReachProfile(2, (1,)), [])]:
        with pytest.raises(ValueError):
            call()
