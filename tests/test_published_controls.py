"""Fixed controls from Boldi, Furia & Vigna, arXiv:2207.06218v1, Figure 1."""

from fractions import Fraction

import networkx as nx
import pytest

from fuzzy_closeness.diagnostics import diagnose_pair
from fuzzy_closeness.scores import harmonic_discount, owa_score


@pytest.fixture(params=[(8, 29, 1, "closeness"), (26, 246, 1, "harmonic")])
def figure_one(request):
    """Smallest stated top-violation instance for each named centrality."""
    j, k, r, centrality = request.param
    graph = nx.Graph()
    # Figure's solid path: 0 -- [unlabeled] -- [unlabeled] -- 3 -- 2 -- 1.
    graph.add_edges_from([(0, "a"), ("a", "b"), ("b", 3), (3, 2), (2, 1)])
    for center, count in [(0, j), (3, k), (1, r), (2, r)]:
        graph.add_edges_from((center, (center, i)) for i in range(count))
    # All r leaves adjacent to 2 carry label 4 in the figure.
    return graph, (2, 0), (j, k, r), centrality


def distance_sum(graph, node):
    distances = nx.single_source_shortest_path_length(graph, node)
    assert len(distances) == len(graph)
    return sum(distances.values())


def harmonic(graph, node):
    distances = nx.single_source_shortest_path_length(graph, node)
    assert len(distances) == len(graph)
    return sum((Fraction(1, d) for d in distances.values() if d), Fraction())


def test_figure_one_fixed_reversal(figure_one):
    graph, competitor, (j, k, r), centrality = figure_one
    assert len(graph) == 6 + j + k + 2 * r
    assert nx.is_tree(graph)
    assert not graph.has_edge(0, 1)
    assert competitor not in (0, 1) and set(graph.neighbors(competitor)) == {2}
    changed = graph.copy()
    changed.add_edge(0, 1)

    # Independent BFS sums reproduce all six expressions in Section 4.1.
    nodes = (0, 1, competitor)
    assert tuple(distance_sum(graph, v) for v in nodes) == (
        15 + j + 4*k + 11*r, 15 + 6*j + 3*k + 3*r, 15 + 6*j + 3*k + 5*r)
    assert tuple(distance_sum(changed, v) for v in nodes) == (
        9 + j + 4*k + 5*r, 9 + 2*j + 3*k + 3*r, 13 + 4*j + 3*k + 5*r)

    # And reproduce all six exact harmonic expressions in Section 4.2.
    assert tuple(harmonic(graph, v) for v in nodes) == (
        Fraction(137, 60) + j + Fraction(k, 4) + Fraction(11*r, 30),
        Fraction(137, 60) + Fraction(j, 6) + Fraction(k, 3) + Fraction(3*r, 2),
        Fraction(137, 60) + Fraction(j, 6) + Fraction(k, 3) + Fraction(5*r, 6))
    assert tuple(harmonic(changed, v) for v in nodes) == (
        Fraction(10, 3) + j + Fraction(k, 4) + Fraction(5*r, 6),
        Fraction(10, 3) + Fraction(j, 2) + Fraction(k, 3) + Fraction(3*r, 2),
        Fraction(29, 12) + Fraction(j, 4) + Fraction(k, 3) + Fraction(5*r, 6))

    score = (lambda g, v: Fraction(1, distance_sum(g, v))) if centrality == "closeness" else harmonic
    before = [score(graph, v) for v in nodes]
    after = [score(changed, v) for v in nodes]
    assert before[0] > before[1]  # Theorem's top violation.
    assert before[0] > before[2] and after[0] < after[2]
    assert after[0] > before[0] and after[1] > before[1]
    result = diagnose_pair(before[0], before[2], after[0], after[2])
    assert result.reversal and result.rank_axiom_failure
    assert not result.strict_lead_to_tie

    for g in (graph, changed):
        for v in nodes:
            # NetworkX closeness is (n-1)/sum(d), harmonic is unnormalized.
            assert nx.closeness_centrality(g, v) == pytest.approx(
                float(Fraction(len(g)-1, distance_sum(g, v))))
            assert nx.harmonic_centrality(g, [v])[v] == pytest.approx(float(harmonic(g, v)))
            assert owa_score(g, v, lambda q: q, harmonic_discount) == pytest.approx(
                float(harmonic(g, v) / (len(g)-1)))
