"""Directed edge-addition diagnostics; numerical scores are not certificates.

All comparisons use the supplied values directly, with no tolerance.  In
particular, floating-point equality is equality of the computed values, not a
proof of a mathematical tie.  Use exact values or independently certified
orders when reporting scientific claims.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import isfinite
from numbers import Rational, Real
from typing import Callable, Hashable

import networkx as nx


@dataclass(frozen=True)
class PairDiagnostics:
    """Failures for one target/competitor pair; False includes ineligibility.

    Rank tests have the original-score hypotheses stated in ``diagnose_pair``.
    Gain dominance is unconditional, even when the competitor initially leads.
    """

    reversal: bool
    strict_lead_to_tie: bool
    rank_axiom_failure: bool
    strict_rank_failure: bool
    gain_dominance_failure: bool
    strict_score_improvement: bool


def diagnose_pair(y_before: Real, z_before: Real, y_after: Real,
                  z_after: Real) -> PairDiagnostics:
    """Compare target y against competitor z, with larger scores preferred.

    A reversal has y_before >= z_before and y_after < z_after.  The 2017
    rank axiom additionally forbids a strict lead becoming a tie.  Its strict
    variant requires y_after > z_after whenever y_before >= z_before.
    Gain dominance asks y_after-y_before >= z_after-z_before, regardless of
    their initial ranking. Strict score improvement asks y_after > y_before.
    Inputs must be finite real scalars; gain differences are computed exactly
    from the supplied rational or binary floating-point values. This does not
    certify the mathematical scores that floating-point inputs approximate.
    """
    values = (y_before, z_before, y_after, z_after)
    if any(isinstance(v, bool) or not isinstance(v, Real)
           or (not isinstance(v, Rational) and not isfinite(v))
           for v in values):
        raise ValueError("scores must be finite real numbers")
    yb, zb, ya, za = map(Fraction, values)
    reversal = y_before >= z_before and y_after < z_after
    lead_to_tie = y_before > z_before and y_after == z_after
    return PairDiagnostics(
        reversal=reversal,
        strict_lead_to_tie=lead_to_tie,
        rank_axiom_failure=reversal or lead_to_tie,
        strict_rank_failure=y_before >= z_before and y_after <= z_after,
        gain_dominance_failure=ya - yb < za - zb,
        strict_score_improvement=y_after > y_before,
    )


@dataclass(frozen=True)
class DirectedDiagnostics:
    """Score change and pairwise diagnostics after adding a directed arc."""

    before: dict[Hashable, Real]
    after: dict[Hashable, Real]
    strict_score_improvement: bool
    competitors: dict[Hashable, PairDiagnostics]


def diagnose_directed_addition(
    graph: nx.DiGraph, x: Hashable, y: Hashable,
    score: Callable[[nx.DiGraph, Hashable], Real],
) -> DirectedDiagnostics:
    """Add absent arc x -> y on a copy and compare y with every other node.

    The source x is a competitor. This is the directed axiom, not the
    undirected axiom, which excludes both edge endpoints from comparisons.
    The callback must be a node-score function on the given graph.
    """
    if (not isinstance(graph, nx.DiGraph) or graph.is_multigraph()
            or len(graph) < 2 or nx.number_of_selfloops(graph)
            or any("weight" in data for _, _, data in graph.edges(data=True))):
        raise ValueError("graph must be a simple unweighted loopless digraph with at least two nodes")
    if x not in graph or y not in graph or x == y or graph.has_edge(x, y):
        raise ValueError("x and y must be distinct nodes joined by an absent arc x -> y")
    changed = graph.copy()
    changed.add_edge(x, y)
    before = {node: score(graph, node) for node in graph}
    after = {node: score(changed, node) for node in graph}
    competitors = {z: diagnose_pair(before[y], before[z], after[y], after[z])
                   for z in graph if z != y}
    return DirectedDiagnostics(before, after, after[y] > before[y], competitors)
