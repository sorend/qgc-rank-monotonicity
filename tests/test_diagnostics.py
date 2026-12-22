from fractions import Fraction
from math import inf, nan, nextafter

import networkx as nx
import pytest

from fuzzy_closeness.diagnostics import diagnose_directed_addition, diagnose_pair
from fuzzy_closeness.scores import harmonic_discount, owa_score


@pytest.mark.parametrize(
    "before,after,reversal,tie,rank,strict_rank",
    [
        ((2, 1), (1, 2), True, False, True, True),
        ((1, 1), (1, 2), True, False, True, True),
        ((2, 1), (2, 2), False, True, True, True),
        ((1, 1), (2, 2), False, False, False, True),
        ((1, 1), (2, 1), False, False, False, False),
        ((2, 1), (3, 2), False, False, False, False),
        ((1, 2), (1, 2), False, False, False, False),
    ],
)
def test_rank_definitions(before, after, reversal, tie, rank, strict_rank):
    result = diagnose_pair(*before, *after)
    assert (result.reversal, result.strict_lead_to_tie, result.rank_axiom_failure,
            result.strict_rank_failure) == (reversal, tie, rank, strict_rank)


def test_gain_and_score_improvement_are_distinct_from_rank():
    r = diagnose_pair(10, 0, 11, 2)
    assert r.gain_dominance_failure and r.strict_score_improvement
    assert not r.rank_axiom_failure
    r = diagnose_pair(1, 1, 1, 1)
    assert not r.strict_score_improvement and not r.gain_dominance_failure
    assert not r.rank_axiom_failure and r.strict_rank_failure
    # Gain dominance is not restricted to initially eligible competitors.
    assert diagnose_pair(0, 2, 0, 3).gain_dominance_failure


def test_exact_ties_and_no_implicit_tolerance():
    tiny = Fraction(1, 10**100)
    assert not diagnose_pair(tiny, 0, tiny, 0).strict_lead_to_tie
    assert diagnose_pair(tiny, 0, 0, 0).strict_lead_to_tie
    nearby = nextafter(1.0, 2.0)
    assert not diagnose_pair(nearby, 1.0, nearby, 1.0).strict_lead_to_tie
    assert diagnose_pair(nearby, 1.0, 1.0, 1.0).strict_lead_to_tie


def test_gain_comparison_avoids_floating_point_overflow_and_rounding():
    assert diagnose_pair(-1e308, -1e308, 1e308, nextafter(1e308, inf)).gain_dominance_failure
    assert diagnose_pair(-1.0, -1.0, 1.0, nextafter(1.0, inf)).gain_dominance_failure


@pytest.mark.parametrize("bad", [nan, inf, -inf, True, '1'])
def test_invalid_values_are_rejected(bad):
    with pytest.raises(ValueError):
        diagnose_pair(0, 0, bad, 0)


def test_directed_adapter_includes_arc_source_and_does_not_mutate_graph():
    graph = nx.DiGraph([(1, 0)])
    score = lambda g, v: owa_score(g, v, lambda r: r, harmonic_discount)
    result = diagnose_directed_addition(graph, 0, 1, score)
    assert set(result.competitors) == {0}
    assert result.before == {0: 1.0, 1: 0.0}
    assert result.after == {0: 1.0, 1: 1.0}
    assert result.strict_score_improvement
    assert not graph.has_edge(0, 1)


def test_source_can_be_the_only_rank_failure():
    graph = nx.DiGraph()
    graph.add_nodes_from(['x', 'y', 'z'])
    before = {'x': 0, 'y': 1, 'z': -1}
    after = {'x': 1, 'y': 1, 'z': -1}
    result = diagnose_directed_addition(
        graph, 'x', 'y', lambda g, v: (after if g.has_edge('x', 'y') else before)[v])
    assert result.competitors['x'].strict_lead_to_tie
    assert not result.competitors['z'].rank_axiom_failure


@pytest.mark.parametrize('graph,x,y', [
    (nx.Graph([(0, 1)]), 0, 1),
    (nx.MultiDiGraph([(0, 1)]), 1, 0),
    (nx.DiGraph([(0, 1)]), 0, 1),
    (nx.DiGraph([(0, 1)]), 0, 0),
    (nx.DiGraph([(0, 1)]), 2, 0),
    (nx.DiGraph([(0, 0), (0, 1)]), 1, 0),
    (nx.DiGraph([(0, 1, {'weight': 1})]), 1, 0),
])
def test_invalid_graph_or_arc(graph, x, y):
    with pytest.raises(ValueError):
        diagnose_directed_addition(graph, x, y, lambda g, v: 0)
