"""Reference implementations; floating-point results are not certificates."""

from dataclasses import dataclass
from math import exp, expm1, fsum, isfinite, log, log1p
from numbers import Integral, Real
from typing import Callable, Hashable

import networkx as nx

ScalarFunction = Callable[[float], float]


def _number(value: Real, name: str) -> float:
    if isinstance(value, bool) or not isinstance(value, Real):
        raise ValueError(f"{name} must be a finite real number")
    value = float(value)
    if not isfinite(value):
        raise ValueError(f"{name} must be a finite real number")
    return value


def _unit(value: Real, name: str) -> float:
    value = _number(value, name)
    if not 0 <= value <= 1:
        raise ValueError(f"{name} must be in [0, 1]")
    return value


def power_quantifier(p: float) -> ScalarFunction:
    p = _number(p, "p")
    if p <= 0:
        raise ValueError("p must be positive")
    return lambda r: _unit(r, "r") ** p


def most_quantifier(r: float) -> float:
    return min(1.0, max(0.0, (_unit(r, "r") - 0.3) / 0.5))


def ramp_quantifier(threshold: float) -> ScalarFunction:
    threshold = _unit(threshold, "threshold")
    if threshold == 0:
        raise ValueError("threshold must be positive")
    return lambda r: min(_unit(r, "r") / threshold, 1.0)


def step_quantifier(threshold: float) -> ScalarFunction:
    """Return the step Q(r)=1 if r >= threshold, otherwise 0."""
    threshold = _unit(threshold, "threshold")
    if threshold == 0:
        raise ValueError("threshold must be positive so Q(0)=0")
    return lambda r: float(_unit(r, "r") >= threshold)


def exponential_quantifier(c: float) -> ScalarFunction:
    c = _number(c, "c")
    def quantifier(r: float) -> float:
        r = _unit(r, "r")
        if r in (0, 1) or c == 0:
            return r
        product = c * r
        if abs(product) < 1e-5:
            # expm1(product)/product, evaluated without dividing by a
            # product that can underflow even when r is representable.
            exprel = 1 + product * (0.5 + product * (1/6 + product * (1/24 + product/120)))
            if c > 0:
                return exp(c * (r - 1)) * (r * (c / -expm1(-c))) * (
                    1 - product * (0.5 - product * (1/6 - product * (1/24 - product/120))))
            return r * (c / expm1(c)) * exprel
        # This form avoids overflow for large positive c.
        if c > 0:
            return exp(c * (r - 1)) * (-expm1(-product)) / (-expm1(-c))
        return expm1(product) / expm1(c)
    return quantifier


def harmonic_discount(t: int) -> float:
    return 1.0 / _distance(t)


def _distance(t: int) -> int:
    if isinstance(t, bool) or not isinstance(t, Integral) or t < 1:
        raise ValueError("distance must be a positive integer")
    return int(t)


def exponential_discount(delta: float) -> Callable[[int], float]:
    delta = _unit(delta, "delta")
    if delta in (0, 1):
        raise ValueError("delta must be strictly between 0 and 1")
    return lambda t: delta ** _distance(t)


@dataclass(frozen=True)
class ReachProfile:
    """Cumulative incoming counts at radii 1 through n-1, denominator n-1."""
    n: int
    counts: tuple[int, ...]

    def __post_init__(self) -> None:
        if isinstance(self.n, bool) or not isinstance(self.n, Integral) or self.n < 2:
            raise ValueError("n must be an integer >= 2")
        counts = tuple(self.counts)
        if len(counts) != self.n - 1:
            raise ValueError("profile must have n-1 radii")
        last = 0
        for count in counts:
            if isinstance(count, bool) or not isinstance(count, Integral) or not last <= count <= self.n - 1:
                raise ValueError("counts must be nondecreasing integers in [0, n-1]")
            last = count
        object.__setattr__(self, "counts", counts)


def _graph(graph: nx.Graph, node: Hashable) -> None:
    if not isinstance(graph, nx.Graph) or graph.is_multigraph():
        raise ValueError("graph must be a simple NetworkX graph or digraph")
    if len(graph) < 2 or node not in graph:
        raise ValueError("graph must have at least two nodes and contain node")
    if nx.number_of_selfloops(graph):
        raise ValueError("self-loops are not allowed")
    if any("weight" in attrs for _, _, attrs in graph.edges(data=True)):
        raise ValueError("weighted edges are not supported")


def _incoming_distances(graph: nx.Graph, node: Hashable) -> dict:
    _graph(graph, node)
    # BFS from the target in the transpose follows incoming paths.
    reverse = graph.reverse(copy=False) if graph.is_directed() else graph
    return dict(nx.single_source_shortest_path_length(reverse, node))


def incoming_profile(graph: nx.Graph, node: Hashable) -> ReachProfile:
    distances = _incoming_distances(graph, node)
    return ReachProfile(len(graph), tuple(
        sum(1 for d in distances.values() if 0 < d <= t)
        for t in range(1, len(graph))
    ))


def _grid(q: ScalarFunction, n_sources: int) -> tuple[float, ...]:
    values = tuple(_unit(q(i / n_sources), "quantifier value") for i in range(n_sources + 1))
    if values[0] != 0 or values[-1] != 1 or any(a > b for a, b in zip(values, values[1:])):
        raise ValueError("quantifier must be endpoint-normalized and nondecreasing on the grid")
    return values


def _discounts(discount: Callable[[int], float], n_sources: int) -> tuple[float, ...]:
    values = tuple(_number(discount(t), "discount value") for t in range(1, n_sources + 1))
    if any(x < 0 for x in values) or any(a < b for a, b in zip(values, values[1:])):
        raise ValueError("discount must be nonnegative and nonincreasing on observed radii")
    return values


def owa_score(graph: nx.Graph, node: Hashable, quantifier: ScalarFunction,
              discount: Callable[[int], float]) -> float:
    """Direct descending-membership OWA, including zero unreachable entries."""
    distances = _incoming_distances(graph, node)
    n = len(graph) - 1
    q = _grid(quantifier, n)
    g = _discounts(discount, n)
    memberships = sorted((g[d - 1] for d in distances.values() if d), reverse=True)
    memberships.extend([0.0] * (n - len(memberships)))
    return fsum((q[i + 1] - q[i]) * x for i, x in enumerate(memberships))


def reach_score(profile: ReachProfile, quantifier: ScalarFunction,
                discount: Callable[[int], float]) -> float:
    """Finite reach identity, including the final nonzero-distance tail."""
    n = profile.n - 1
    q = _grid(quantifier, n)
    g = _discounts(discount, n)
    return fsum([*( (g[t] - g[t + 1]) * q[profile.counts[t]] for t in range(n - 1)),
                 g[-1] * q[profile.counts[-1]]])


def linear_score(profile: ReachProfile, weights: tuple[float, ...]) -> float:
    """Linear geometric control sum_t weights[t-1] * R(t), free-sign weights."""
    weights = tuple(_number(w, "weight") for w in weights)
    if len(weights) != profile.n - 1:
        raise ValueError("one weight per radius 1..n-1 is required")
    return fsum(w * count for w, count in zip(weights, profile.counts))


def power_mean(values: tuple[float, ...], p: float) -> float:
    """Equal-importance power mean on [0,1]; p<=0 requires positive values."""
    values = tuple(_unit(x, "value") for x in values)
    p = _number(p, "p")
    if not values:
        raise ValueError("values must not be empty")
    if p <= 0 and any(x == 0 for x in values):
        raise ValueError("zero values are outside the p<=0 domain")
    positive = [log(x) for x in values if x > 0]
    if not positive:
        return 0.0
    if len(positive) == len(values):
        center = fsum(positive) / len(values)
        if p == 0:
            return exp(center)
        shifted = [p * (x - center) for x in positive]
        if max(abs(x) for x in shifted) <= 0.5:
            # The linear terms sum to zero in exact arithmetic. Removing them
            # explicitly avoids losing the O(p**2) term to cancellation.
            def expm1_minus_x(x: float) -> float:
                if abs(x) < 0.01:
                    return x * x * (0.5 + x * (1/6 + x * (1/24 + x * (1/120 + x/720))))
                return expm1(x) - x
            correction = fsum(expm1_minus_x(x) for x in shifted) / len(values)
            return exp(center + log1p(correction) / p)
    # Stable log-sum-exp. Positive p permits zero entries, which contribute
    # zero to the sum but remain in the denominator.
    pivot = max(positive) if p > 0 else min(positive)
    total = fsum(exp(p * (x - pivot)) for x in positive)
    return exp(pivot + (log(total) - log(len(values))) / p)
