"""Pure, runner-independent core of the S2.8 pilot adapter.

Nothing here touches the filesystem, a database, a clock, or global RNG state.
Work units, keys, seeds and results are plain JSON-serializable data derived
only from their inputs.  See ``research/s2-pilot-core-notes.md`` for the
conventions, the atlas digraph policy, and the limits of this module.

Exact scores use ``fractions.Fraction`` and an own reach-profile
implementation that is independent of ``scores.py`` (own BFS, own score
formula).  Irrational quantifiers use the float reference scores of
``scores.py``; their comparisons are never certified when closer than
``FLOAT_TOLERANCE`` (relative), and are reported as unresolved instead.
"""

import hashlib
import itertools
import json
import random
import warnings
from fractions import Fraction
from functools import lru_cache
from numbers import Integral
from typing import Any, Iterator

import networkx as nx

from .diagnostics import diagnose_pair
from .scores import (
    ReachProfile, exponential_discount, harmonic_discount, most_quantifier,
    power_quantifier, ramp_quantifier, reach_score, step_quantifier,
)

PILOT_CORE_VERSION = "fcg-pilot-core-1"
GRAPH_ENCODING_VERSION = "fcg-graph-1"
UNIT_KEY_VERSION = "fcg-unit-key-1"
ARC_KEY_VERSION = "fcg-arc-key-1"
SEED_VERSION = "fcg-seed-1"
RESULT_VERSION = "fcg-pilot-result-1"
RANDOM_GENERATOR = "gnp-digraph-1"

FLOAT_TOLERANCE = 1e-9
DEFAULT_MAX_WITNESSES = 10
ATLAS_POLICIES = ("reciprocal", "ascending", "descending")
ATLAS_OPT_IN_POLICIES = ("all_orientations",)
DEFAULT_MAX_ORIENTATION_EDGES = 6
SAMPLE_DENSITIES = (Fraction(1, 10), Fraction(1, 4), Fraction(2, 5), Fraction(3, 5))

DIAGNOSTICS = ("reversal", "strict_lead_to_tie", "rank_axiom_failure",
               "strict_rank_failure", "gain_dominance_failure",
               "strict_score_improvement")
_FAILURE_WITNESS_NAMES = DIAGNOSTICS[:5]


class TheoremViolationWarning(UserWarning):
    """A setting inside the proved regime produced a certified failure."""


class TheoremConsistencyError(AssertionError):
    """Raised by ``assert_theorem_consistent`` for a certified violation."""


# ---------------------------------------------------------------------------
# Canonical JSON, hashing, seeds
# ---------------------------------------------------------------------------

def canonical_json(obj: Any) -> str:
    """Deterministic JSON text: sorted keys, no spaces, ASCII, no NaN/inf."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False)


def sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def derive_seed(master_seed: int, key: str) -> int:
    """64-bit seed from a master seed and a canonical string key (not hash())."""
    if isinstance(master_seed, bool) or not isinstance(master_seed, Integral) or master_seed < 0:
        raise ValueError("master_seed must be a nonnegative integer")
    if not isinstance(key, str):
        raise ValueError("key must be a string")
    digest = hashlib.sha256(canonical_json(
        {"v": SEED_VERSION, "master": int(master_seed), "key": key}).encode("ascii")).digest()
    return int.from_bytes(digest[:8], "big")


# ---------------------------------------------------------------------------
# Graph encoding
# ---------------------------------------------------------------------------

def encode_graph(graph: nx.Graph) -> dict:
    """Canonical encoding of a simple unweighted graph on nodes exactly 0..n-1.

    Isolates are represented by ``n``; direction by ``directed``.  Nodes are
    never relabelled: other labels are rejected rather than silently changed.
    """
    if not isinstance(graph, nx.Graph) or graph.is_multigraph():
        raise ValueError("graph must be a simple NetworkX graph or digraph")
    n = len(graph)
    if any(isinstance(v, bool) or not isinstance(v, Integral) for v in graph) \
            or set(graph) != set(range(n)):
        raise ValueError("nodes must be exactly the integers 0..n-1")
    if nx.number_of_selfloops(graph):
        raise ValueError("self-loops are not allowed")
    if any("weight" in data for _, _, data in graph.edges(data=True)):
        raise ValueError("weighted edges are not supported")
    directed = graph.is_directed()
    edges = sorted([int(u), int(v)] if directed else sorted((int(u), int(v)))
                   for u, v in graph.edges())
    return {"version": GRAPH_ENCODING_VERSION, "directed": directed, "n": n, "edges": edges}


def _validated_encoding(enc: Any) -> tuple[bool, int, tuple[tuple[int, int], ...]]:
    if (not isinstance(enc, dict) or set(enc) != {"version", "directed", "n", "edges"}
            or enc["version"] != GRAPH_ENCODING_VERSION or not isinstance(enc["directed"], bool)):
        raise ValueError("not a canonical graph encoding of this version")
    n, edges = enc["n"], enc["edges"]
    if isinstance(n, bool) or not isinstance(n, int) or n < 0 or not isinstance(edges, list):
        raise ValueError("invalid node count or edge list")
    out = []
    for e in edges:
        if (not isinstance(e, list) or len(e) != 2
                or any(isinstance(v, bool) or not isinstance(v, int) or not 0 <= v < n for v in e)
                or e[0] == e[1] or (not enc["directed"] and e[0] > e[1])):
            raise ValueError("invalid edge")
        out.append((e[0], e[1]))
    if any(a >= b for a, b in zip(out, out[1:])):
        raise ValueError("edges must be strictly sorted and unique")
    return enc["directed"], n, tuple(out)


def decode_graph(enc: dict) -> nx.Graph:
    directed, n, edges = _validated_encoding(enc)
    graph = nx.DiGraph() if directed else nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(edges)
    return graph


def graph_key(enc: dict) -> str:
    """SHA-256 of the canonical graph encoding (labelled, not isomorphism-invariant).

    A plan may contain the same labelled graph twice (an atlas graph and a random sample); the results
    then agree.  Aggregations deduplicate on ``(graph_key, setting id)`` or state the weighting."""
    _validated_encoding(enc)
    return sha256_hex(canonical_json(enc))


def digraph_encoding(n: int, arcs) -> dict:
    """Canonical directed encoding from an arc iterable (sorted, deduplicated)."""
    enc = {"version": GRAPH_ENCODING_VERSION, "directed": True, "n": n,
           "edges": [list(a) for a in sorted(set((int(u), int(v)) for u, v in arcs))]}
    _validated_encoding(enc)
    return enc


# ---------------------------------------------------------------------------
# Settings: quantifier / discount specifications
# ---------------------------------------------------------------------------

def _rational(value: Any, name: str) -> Fraction:
    if isinstance(value, bool) or isinstance(value, float):
        raise ValueError(f"{name} must be an int, Fraction or string such as '3/10', not a float")
    try:
        return Fraction(value)
    except (TypeError, ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"{name} must be rational") from exc


def normalize_quantifier(spec: dict) -> dict:
    """Canonical quantifier spec: rationals as strings; 'linear' is power 1."""
    family = spec.get("family") if isinstance(spec, dict) else None
    if family == "linear":
        return {"family": "power", "p": "1"}
    if family == "power":
        p = _rational(spec.get("p"), "p")
        if p <= 0:
            raise ValueError("p must be positive")
        return {"family": "power", "p": str(p)}
    if family == "most":
        lo, hi = _rational(spec.get("lo"), "lo"), _rational(spec.get("hi"), "hi")
        if not 0 <= lo < hi <= 1:
            raise ValueError("most requires 0 <= lo < hi <= 1")
        return {"family": "most", "lo": str(lo), "hi": str(hi)}
    if family in ("ramp", "step"):
        key = "threshold"
        t = _rational(spec.get(key), key)
        if not 0 < t <= 1:
            raise ValueError(f"{family} threshold must be in (0, 1]")
        return {"family": family, "threshold": str(t)}
    raise ValueError(f"unsupported quantifier family: {family!r}")


def normalize_discount(spec: dict) -> dict:
    family = spec.get("family") if isinstance(spec, dict) else None
    if family == "harmonic":
        return {"family": "harmonic"}
    if family == "exponential":
        delta = _rational(spec.get("delta"), "delta")
        if not 0 < delta < 1:
            raise ValueError("delta must be strictly between 0 and 1")
        return {"family": "exponential", "delta": str(delta)}
    raise ValueError(f"unsupported discount family: {family!r}")


def _quantifier_id(q: dict) -> str:
    if q["family"] == "power":
        return f"power:{q['p']}"
    if q["family"] == "most":
        return f"most:{q['lo']}:{q['hi']}"
    return f"{q['family']}:{q['threshold']}"


def _discount_id(g: dict) -> str:
    return "harmonic" if g["family"] == "harmonic" else f"exp:{g['delta']}"


def make_setting(quantifier: dict, discount: dict) -> dict:
    q, g = normalize_quantifier(quantifier), normalize_discount(discount)
    return {"quantifier": q, "discount": g, "id": f"Q={_quantifier_id(q)};g={_discount_id(g)}"}


def normalize_setting(setting: dict) -> dict:
    out = make_setting(setting["quantifier"], setting["discount"])
    if setting.get("id", out["id"]) != out["id"]:
        raise ValueError("setting id does not match its specification")
    return out


def default_settings() -> list[dict]:
    """The §7 grid: 12 quantifiers x (harmonic + 3 exponential) discounts.

    Powers {1/10,1/4,1/2,1,3/2,2,4} (p=1 is the linear control), 'most'
    (0.3, 0.8), ramp min(r/0.3,1), steps at {1/4,1/2,3/4} with r >= alpha;
    discounts harmonic and exponential with delta in {1/4,1/2,3/4}.
    Smooth normalized exponential quantifiers and non-convex discounts are
    not part of this core.
    """
    quantifiers = [{"family": "power", "p": p} for p in ("1/10", "1/4", "1/2", "1", "3/2", "2", "4")]
    quantifiers.append({"family": "most", "lo": "3/10", "hi": "4/5"})
    quantifiers.append({"family": "ramp", "threshold": "3/10"})
    quantifiers += [{"family": "step", "threshold": a} for a in ("1/4", "1/2", "3/4")]
    discounts = [{"family": "harmonic"}] + [
        {"family": "exponential", "delta": d} for d in ("1/4", "1/2", "3/4")]
    return [make_setting(q, g) for q in quantifiers for g in discounts]


def is_exact_setting(setting: dict) -> bool:
    """True when every score is a rational number we compute exactly."""
    q = normalize_setting(setting)["quantifier"]
    return q["family"] != "power" or Fraction(q["p"]).denominator == 1


def theorem_regime(setting: dict) -> dict:
    """Whether the setting is in the proved regime (concave Q, convex g).

    Concave: power p <= 1 (p=1 linear) and the saturating ramp.  Not concave:
    power p > 1, 'most', steps.  Both supported discounts are convex.  See
    research/s3-monotonicity-proof.md; the exact grids of exact quantifiers
    are additionally checked during evaluation.
    """
    s = normalize_setting(setting)
    q = s["quantifier"]
    concave = (q["family"] == "ramp"
               or (q["family"] == "power" and Fraction(q["p"]) <= 1))
    return {"applies": concave, "quantifier_concave": concave, "discount_convex": True,
            "reason": ("concave Q and convex g" if concave
                       else "quantifier is not concave: no guarantee; counts are data, not violations")}


# ---------------------------------------------------------------------------
# Unit keys and units
# ---------------------------------------------------------------------------

def unit_key(graph_enc: dict, setting: dict) -> str:
    """SHA-256 over canonical graph encoding + parameter id; scope = all missing arcs."""
    s = normalize_setting(setting)
    _validated_encoding(graph_enc)
    return sha256_hex(canonical_json({"v": UNIT_KEY_VERSION, "graph": graph_enc, "param": s["id"],
                                      "scope": "all_missing_arcs"}))


def arc_key(graph_enc: dict, arc: tuple[int, int], setting: dict) -> str:
    """SHA-256 over canonical graph encoding + arc + parameter id."""
    s = normalize_setting(setting)
    _validated_encoding(graph_enc)
    return sha256_hex(canonical_json({"v": ARC_KEY_VERSION, "graph": graph_enc,
                                      "arc": [int(arc[0]), int(arc[1])], "param": s["id"]}))


def make_unit(graph_enc: dict, setting: dict, source: dict | None = None) -> dict:
    """A bounded work unit: one directed graph under one setting.

    ``source`` is provenance metadata only; it is excluded from the key and
    from the result so identical (graph, setting) pairs agree on both.
    """
    directed, n, _ = _validated_encoding(graph_enc)
    if not directed or n < 2:
        raise ValueError("units need a directed graph with at least two nodes")
    s = normalize_setting(setting)
    return {"unit_version": PILOT_CORE_VERSION, "key": unit_key(graph_enc, s),
            "graph_key": graph_key(graph_enc), "graph": graph_enc, "setting": s,
            "source": source if source is not None else {}}


def _check_unit(unit: dict) -> tuple[int, tuple[tuple[int, int], ...], dict]:
    directed, n, arcs = _validated_encoding(unit["graph"])
    if not directed or n < 2:
        raise ValueError("units need a directed graph with at least two nodes")
    setting = normalize_setting(unit["setting"])
    if unit.get("key") != unit_key(unit["graph"], setting):
        raise ValueError("unit key does not match graph and setting")
    return n, arcs, setting


# ---------------------------------------------------------------------------
# Unit generation: atlas graphs
# ---------------------------------------------------------------------------

def eligible_atlas_graphs(min_n: int = 2, max_n: int = 7) -> list[tuple[int, nx.Graph]]:
    """Atlas graphs (index, graph) with min_n <= n <= max_n, in atlas order.

    Eligible means: 2 <= min_n <= n <= max_n <= 7, any connectivity, isolates
    and the edgeless graph included, simple and loopless (atlas guarantee).
    Excluded: the n=0 and n=1 graphs (a score needs a nonempty source set).
    """
    if not 2 <= min_n <= max_n <= 7:
        raise ValueError("require 2 <= min_n <= max_n <= 7")
    return [(i, g) for i, g in enumerate(nx.graph_atlas_g()) if min_n <= len(g) <= max_n]


def atlas_digraph_variants(graph: nx.Graph, policy: str,
                           max_orientation_edges: int = DEFAULT_MAX_ORIENTATION_EDGES
                           ) -> list[tuple[tuple[int, int], ...]]:
    """Directed arc sets derived from an undirected atlas graph, deduplicated.

    ``reciprocal``: both arcs per edge.  ``ascending``/``descending``: every
    edge u<v oriented u->v / v->u (acyclic, transposes of each other).
    ``all_orientations`` (opt-in): every edge independently u->v, v->u or
    both, 3**m variants; refused (no silent skipping) when m exceeds
    ``max_orientation_edges``.
    """
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    if policy == "reciprocal":
        variants = [tuple(sorted(a for u, v in edges for a in ((u, v), (v, u))))]
    elif policy == "ascending":
        variants = [tuple(edges)]
    elif policy == "descending":
        variants = [tuple(sorted((v, u) for u, v in edges))]
    elif policy == "all_orientations":
        if len(edges) > max_orientation_edges:
            raise ValueError(f"{len(edges)} edges exceed max_orientation_edges={max_orientation_edges}")
        variants = [tuple(sorted(a for (u, v), c in zip(edges, choice)
                                 for a in (((u, v),) if c == 0 else ((v, u),) if c == 1 else ((u, v), (v, u)))))
                    for choice in itertools.product(range(3), repeat=len(edges))]
    else:
        raise ValueError(f"unknown atlas policy: {policy!r}")
    return list(dict.fromkeys(variants))


def iter_atlas_units(settings: list[dict], *, policies: tuple[str, ...] = ATLAS_POLICIES,
                     min_n: int = 2, max_n: int = 7,
                     max_orientation_edges: int = DEFAULT_MAX_ORIENTATION_EDGES) -> Iterator[dict]:
    """Deterministic order: atlas index, policy, variant, setting.

    Variants repeated by different policies for the same graph (e.g. the
    edgeless graph) are emitted once.  Different atlas graphs never collide.
    """
    settings = [normalize_setting(s) for s in settings]
    for index, graph in eligible_atlas_graphs(min_n, max_n):
        seen = set()
        for policy in policies:
            for arcs in atlas_digraph_variants(graph, policy, max_orientation_edges):
                if arcs in seen:
                    continue
                seen.add(arcs)
                enc = digraph_encoding(len(graph), arcs)
                for setting in settings:
                    yield make_unit(enc, setting, {"kind": "atlas", "atlas_index": index,
                                                   "policy": policy})


# ---------------------------------------------------------------------------
# Unit generation: seeded random digraphs
# ---------------------------------------------------------------------------

def sample_spec(index: int, n_min: int = 4, n_max: int = 18) -> dict:
    """Deterministic design for sample ``index``: n cycles through n_min..n_max,
    the arc density through SAMPLE_DENSITIES in blocks of (n_max-n_min+1)."""
    if isinstance(index, bool) or not isinstance(index, Integral) or index < 0 or not 2 <= n_min <= n_max:
        raise ValueError("invalid sample index or node range")
    span = n_max - n_min + 1
    return {"generator": RANDOM_GENERATOR, "index": int(index), "n": n_min + int(index) % span,
            "p": str(SAMPLE_DENSITIES[(int(index) // span) % len(SAMPLE_DENSITIES)])}


def random_digraph(spec: dict, master_seed: int) -> tuple[dict, int]:
    """(canonical encoding, seed) for a sample spec; independent of call order.

    Seed = derive_seed(master_seed, canonical_json(spec)).  Ordered pairs are
    visited in lexicographic order; each is an arc iff getrandbits(53)/2**53 < p,
    compared in integers.
    """
    if spec.get("generator") != RANDOM_GENERATOR:
        raise ValueError("unknown generator")
    n, p = spec["n"], Fraction(spec["p"])
    if isinstance(n, bool) or not isinstance(n, int) or n < 2 or not 0 <= p <= 1:
        raise ValueError("invalid sample spec")
    seed = derive_seed(master_seed, canonical_json(spec))
    rng = random.Random(seed)
    arcs = [(u, v) for u in range(n) for v in range(n)
            if u != v and rng.getrandbits(53) * p.denominator < p.numerator * (1 << 53)]
    return digraph_encoding(n, arcs), seed


def iter_random_units(master_seed: int, settings: list[dict], *, count: int = 200,
                      n_min: int = 4, n_max: int = 18, start: int = 0) -> Iterator[dict]:
    settings = [normalize_setting(s) for s in settings]
    for index in range(start, start + count):
        spec = sample_spec(index, n_min, n_max)
        enc, seed = random_digraph(spec, master_seed)
        for setting in settings:
            yield make_unit(enc, setting, {"kind": "random", "spec": spec, "seed": seed,
                                           "master_seed": int(master_seed)})


# ---------------------------------------------------------------------------
# Independent reach profiles (own BFS; not scores.py)
# ---------------------------------------------------------------------------

def _bfs_incoming(n: int, in_adj: list[tuple[int, ...]], v: int) -> list[int]:
    dist = [-1] * n
    dist[v] = 0
    frontier, d = [v], 0
    while frontier:
        d += 1
        nxt = []
        for w in frontier:
            for u in in_adj[w]:
                if dist[u] < 0:
                    dist[u] = d
                    nxt.append(u)
        frontier = nxt
    return dist


def _counts(dist: list[int], n: int) -> tuple[int, ...]:
    hist = [0] * n
    for d in dist:
        if d > 0:
            hist[d] += 1
    return tuple(itertools.accumulate(hist[1:]))


class _GraphData:
    """Before profiles for every node and after profiles for every missing arc."""

    __slots__ = ("n", "missing", "before", "after")

    def __init__(self, n: int, arcs: tuple[tuple[int, int], ...]) -> None:
        present = set(arcs)
        in_adj = [[] for _ in range(n)]
        for u, v in arcs:
            in_adj[v].append(u)
        in_adj = [tuple(sorted(a)) for a in in_adj]
        dists = [_bfs_incoming(n, in_adj, v) for v in range(n)]
        self.n = n
        self.before = tuple(_counts(d, n) for d in dists)
        self.missing = tuple((x, y) for x in range(n) for y in range(n)
                             if x != y and (x, y) not in present)
        self.after = {}
        for x, y in self.missing:
            changed = list(in_adj)
            changed[y] = tuple(sorted((*in_adj[y], x)))
            # Backward BFS from z only reads in-neighbours of nodes it reaches,
            # so the new arc matters only if y reaches z (or z == y).
            self.after[(x, y)] = tuple(
                _counts(_bfs_incoming(n, changed, z), n) if dists[z][y] >= 0 else self.before[z]
                for z in range(n))


@lru_cache(maxsize=4)
def _graph_data(n: int, arcs: tuple[tuple[int, int], ...]) -> _GraphData:
    return _GraphData(n, arcs)


def reach_profiles(graph_enc: dict) -> tuple[tuple[int, ...], ...]:
    """Incoming cumulative reach counts (radii 1..n-1) for every node."""
    directed, n, arcs = _validated_encoding(graph_enc)
    if not directed or n < 2:
        raise ValueError("need a directed graph with at least two nodes")
    return _graph_data(n, arcs).before


# ---------------------------------------------------------------------------
# Scorers
# ---------------------------------------------------------------------------

def _exact_quantifier(q: dict):
    fam = q["family"]
    if fam == "power":
        p = Fraction(q["p"])
        return (lambda r: r ** int(p)) if p.denominator == 1 else None
    if fam == "most":
        lo, hi = Fraction(q["lo"]), Fraction(q["hi"])
        return lambda r: min(Fraction(1), max(Fraction(0), (r - lo) / (hi - lo)))
    t = Fraction(q["threshold"])
    if fam == "ramp":
        return lambda r: min(r / t, Fraction(1))
    return lambda r: Fraction(1) if r >= t else Fraction(0)


def _float_quantifier(q: dict):
    fam = q["family"]
    if fam == "power":
        return power_quantifier(float(Fraction(q["p"])))
    if fam == "most":
        lo, hi = Fraction(q["lo"]), Fraction(q["hi"])
        if (lo, hi) == (Fraction(3, 10), Fraction(4, 5)):
            return most_quantifier
        flo, fhi = float(lo), float(hi)
        return lambda r: min(1.0, max(0.0, (r - flo) / (fhi - flo)))
    t = float(Fraction(q["threshold"]))
    return ramp_quantifier(t) if fam == "ramp" else step_quantifier(t)


def _float_discount(g: dict):
    return harmonic_discount if g["family"] == "harmonic" else exponential_discount(
        float(Fraction(g["delta"])))


class _ExactScorer:
    arithmetic = "exact-rational"

    def __init__(self, n: int, setting: dict) -> None:
        N = n - 1
        q = _exact_quantifier(setting["quantifier"])
        self.q = [q(Fraction(j, N)) for j in range(N + 1)]
        g_spec = setting["discount"]
        g = [Fraction(1, t) if g_spec["family"] == "harmonic" else Fraction(g_spec["delta"]) ** t
             for t in range(1, N + 2)]
        # Reach identity: sum_{t<N} (g_t - g_{t+1}) Q(R_t/N) + g_N Q(R_N/N).
        self.coef = [g[t] - g[t + 1] for t in range(N - 1)] + [g[N - 1]]
        if self.q[0] != 0 or self.q[N] != 1 or any(a > b for a, b in zip(self.q, self.q[1:])):
            raise ValueError("quantifier must be endpoint-normalized and nondecreasing")
        self.concave = all(self.q[j] - self.q[j - 1] >= self.q[j + 1] - self.q[j]
                           for j in range(1, N))
        self._cache: dict = {}

    def score(self, counts: tuple[int, ...]) -> Fraction:
        value = self._cache.get(counts)
        if value is None:
            value = sum((c * self.q[k] for c, k in zip(self.coef, counts) if k), Fraction(0))
            self._cache[counts] = value
        return value

    def show(self, value: Fraction) -> str:
        return str(value)

    def outcome(self, yb, zb, ya, za):
        """(lead, reversal, tie, rank, strict_rank, gain, improvement) per diagnose_pair."""
        sy_b, sz_b, sy_a, sz_a = map(self.score, (yb, zb, ya, za))
        d = diagnose_pair(sy_b, sz_b, sy_a, sz_a)
        return (sy_b >= sz_b, d.reversal, d.strict_lead_to_tie, d.rank_axiom_failure,
                d.strict_rank_failure, d.gain_dominance_failure, d.strict_score_improvement)


def _and(a, b):
    if a is False or b is False:
        return False
    return None if a is None or b is None else True


def _or(a, b):
    if a is True or b is True:
        return True
    return None if a is None or b is None else False


def _diagnose_signs(s1, s2, s3, s4):
    """Kleene-logic counterpart of diagnose_pair from comparison signs.

    s1=sign(y_b-z_b), s2=sign(y_a-z_a), s3=sign(gain_y-gain_z), s4=sign(y_a-y_b);
    each in {-1, 0, 1, None}; None means unresolved.
    """
    def test(s, f):
        return None if s is None else f(s)
    lead = test(s1, lambda s: s >= 0)
    reversal = _and(lead, test(s2, lambda s: s < 0))
    tie = _and(test(s1, lambda s: s > 0), test(s2, lambda s: s == 0))
    return (lead, reversal, tie, _or(reversal, tie), _and(lead, test(s2, lambda s: s <= 0)),
            test(s3, lambda s: s < 0), test(s4, lambda s: s > 0))


class _FloatScorer:
    arithmetic = "float-tolerance"

    def __init__(self, n: int, setting: dict) -> None:
        self.n = n
        self.q = _float_quantifier(setting["quantifier"])
        self.g = _float_discount(setting["discount"])
        self._cache: dict = {}

    def score(self, counts: tuple[int, ...]) -> float:
        value = self._cache.get(counts)
        if value is None:
            value = reach_score(ReachProfile(self.n, counts), self.q, self.g)
            self._cache[counts] = value
        return value

    def show(self, value: float) -> float:
        return value

    @staticmethod
    def _sign(diff: float, scale: float):
        return None if abs(diff) < FLOAT_TOLERANCE * scale or diff == 0 else (1 if diff > 0 else -1)

    def _cmp(self, pa, pb):
        """Sign of S(pa)-S(pb); equal profiles are an exact tie, else tolerance."""
        if pa == pb:
            return 0
        a, b = self.score(pa), self.score(pb)
        return self._sign(a - b, max(abs(a), abs(b)))

    def outcome(self, yb, zb, ya, za):
        s1, s2, s4 = self._cmp(yb, zb), self._cmp(ya, za), self._cmp(ya, yb)
        if yb == ya and zb == za or (yb == zb and ya == za):
            s3 = 0
        else:
            vals = [self.score(c) for c in (yb, zb, ya, za)]
            s3 = self._sign((vals[2] - vals[0]) - (vals[3] - vals[1]), max(abs(v) for v in vals))
        return _diagnose_signs(s1, s2, s3, s4)


def _scorer(n: int, setting: dict, force_float: bool = False):
    return _FloatScorer(n, setting) if force_float or not is_exact_setting(setting) \
        else _ExactScorer(n, setting)


# ---------------------------------------------------------------------------
# Unit evaluation
# ---------------------------------------------------------------------------

def evaluate_unit(unit: dict, *, max_witnesses: int = DEFAULT_MAX_WITNESSES) -> dict:
    """Evaluate every missing arc x->y against every competitor z != y.

    Deterministic and side-effect free except for a TheoremViolationWarning.
    The result depends only on (graph, setting) and ``max_witnesses``.
    """
    return _evaluate(unit, max_witnesses, False)


def _evaluate(unit: dict, max_witnesses: int, force_float: bool) -> dict:
    if isinstance(max_witnesses, bool) or not isinstance(max_witnesses, int) or max_witnesses < 0:
        raise ValueError("max_witnesses must be a nonnegative integer")
    n, arcs, setting = _check_unit(unit)
    data = _graph_data(n, arcs)
    scorer = _scorer(n, setting, force_float)
    regime = theorem_regime(setting)
    if regime["applies"] and isinstance(scorer, _ExactScorer) and not scorer.concave:
        raise ValueError("declared-concave quantifier is not concave on its exact grid")

    tallies = {name: [0, 0, 0] for name in DIAGNOSTICS}  # certified true, false, unresolved
    witnesses = {name: [] for name in _FAILURE_WITNESS_NAMES}
    unresolved_examples = []
    comparisons = resolved = rank_eligible = rank_hyp_unresolved = 0

    for x, y in data.missing:
        after, yb, ya = data.after[(x, y)], data.before[y], data.after[(x, y)][y]
        for z in range(n):
            if z == y:
                continue
            comparisons += 1
            lead, *flags = scorer.outcome(yb, data.before[z], ya, after[z])
            if lead is True:
                rank_eligible += 1
            elif lead is None:
                rank_hyp_unresolved += 1
            unresolved = False
            for name, flag in zip(DIAGNOSTICS, flags):
                if flag is None:
                    tallies[name][2] += 1
                    unresolved = True
                else:
                    tallies[name][0 if flag else 1] += 1
                    if flag and name in witnesses and len(witnesses[name]) < max_witnesses:
                        witnesses[name].append(_witness(unit, setting, scorer, x, y, z, yb,
                                                        data.before[z], ya, after[z]))
            if unresolved or lead is None:
                if len(unresolved_examples) < max_witnesses:
                    unresolved_examples.append(_witness(unit, setting, scorer, x, y, z, yb,
                                                        data.before[z], ya, after[z]))
            else:
                resolved += 1

    diagnostics = {name: {"true": t, "false": f, "unresolved": u}
                   for name, (t, f, u) in tallies.items()}
    theorem = _theorem_check(regime, diagnostics, witnesses)
    result = {
        "result_version": RESULT_VERSION,
        "core_version": PILOT_CORE_VERSION,
        "key": unit["key"],
        "graph_key": unit["graph_key"],
        "setting_id": setting["id"],
        "n": n,
        "arcs_present": len(arcs),
        "arithmetic": scorer.arithmetic,
        "float_tolerance": FLOAT_TOLERANCE if scorer.arithmetic != "exact-rational" else None,
        "counts": {
            "missing_arcs": len(data.missing),
            "comparisons": comparisons,
            "comparisons_fully_resolved": resolved,
            "comparisons_unresolved": comparisons - resolved,
            "rank_eligible": rank_eligible,
            "rank_hypothesis_unresolved": rank_hyp_unresolved,
        },
        "diagnostics": diagnostics,
        "witness_cap": max_witnesses,
        "witnesses": witnesses,
        "unresolved_examples": unresolved_examples,
        "theorem_check": theorem,
        "theorem_violation": theorem["status"] == "VIOLATION",
    }
    if result["theorem_violation"]:
        warnings.warn(f"THEOREM VIOLATION in unit {unit['key']} ({setting['id']}): "
                      f"{theorem['rank_axiom_failures']} rank-axiom and "
                      f"{theorem['gain_dominance_failures']} gain-dominance failures",
                      TheoremViolationWarning, stacklevel=3)
    return result


def _witness(unit, setting, scorer, x, y, z, yb, zb, ya, za) -> dict:
    return {"arc": [x, y], "competitor": z,
            "arc_key": arc_key(unit["graph"], (x, y), setting),
            "scores": {"y_before": scorer.show(scorer.score(yb)),
                       "z_before": scorer.show(scorer.score(zb)),
                       "y_after": scorer.show(scorer.score(ya)),
                       "z_after": scorer.show(scorer.score(za))}}


def _theorem_check(regime: dict, diagnostics: dict, witnesses: dict) -> dict:
    rank, gain = diagnostics["rank_axiom_failure"], diagnostics["gain_dominance_failure"]
    unresolved = rank["unresolved"] + gain["unresolved"]
    if not regime["applies"]:
        status = "not_applicable"
    elif rank["true"] or gain["true"]:
        status = "VIOLATION"
    else:
        status = "pass" if not unresolved else "pass_with_unresolved"
    return {"status": status, "applies": regime["applies"], "reason": regime["reason"],
            "rank_axiom_failures": rank["true"], "gain_dominance_failures": gain["true"],
            "unresolved": unresolved,
            "violating_witnesses": ({"rank_axiom_failure": witnesses["rank_axiom_failure"],
                                     "gain_dominance_failure": witnesses["gain_dominance_failure"]}
                                    if status == "VIOLATION" else {})}


def assert_theorem_consistent(result: dict) -> None:
    """Raise TheoremConsistencyError if the result contains a certified violation."""
    if result["theorem_check"]["status"] == "VIOLATION":
        raise TheoremConsistencyError(
            f"unit {result['key']} ({result['setting_id']}): "
            f"{result['theorem_check']['rank_axiom_failures']} rank-axiom and "
            f"{result['theorem_check']['gain_dominance_failures']} gain-dominance failures "
            "under concave Q and convex discount")


def result_digest(result: dict) -> str:
    """SHA-256 of the canonical result JSON, for deduplication checks."""
    return sha256_hex(canonical_json(result))
