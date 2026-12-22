"""Pure core of the S4 enumeration adapter: shard evaluation for rank diagnostics and linear expressivity.

Nothing here touches a database, a clock or global RNG state.  A *shard* is a deterministic slice of one
isomorphism-class enumeration made by nauty (``nauty.ShardStream``); a unit evaluates a shard under ONE
setting and returns an aggregate.  Per-graph diagnostics reuse ``pilot`` (own BFS profiles, exact ``Fraction``
scorer or float-with-tolerance scorer, ``diagnose_pair`` flags); linear expressivity reuses ``certificates``
(HiGHS discovery plus exact rational checkers).

Conventions
-----------
* ``digraphs``: loopless digraphs up to isomorphism.  Adding the absent arc ``x -> y`` makes ``y`` the gainer
  (the pilot's directed rule); every competitor ``z != y`` (including ``x``) is compared.
* ``undirected_connected`` / ``undirected_all``: simple graphs; adding the absent edge ``{u, v}`` adds both
  arcs of the reciprocal digraph.  Both endpoints are tested as gainer and are separate events; every
  competitor ``z != y`` is compared, and the comparisons whose competitor lies outside the added edge are also
  tallied separately in ``diagnostics_third_party``.  The directed theorem is a statement about one added arc:
  it is *not* applied to undirected edge additions, so the undirected ``theorem_check`` is always
  ``not_applicable`` and every count is data (this is not the published semi-monotonicity test).
* Expressivity: for each graph the exact QGC scores of all nodes give a strict preference system.  Nodes with
  equal scores are unconstrained; rows ``R_a - R_b`` (``R`` = cumulative incoming reach counts) are taken
  between *adjacent* score levels, which is equivalent to the full system because unit margins add along a chain.
  Midpoint witnesses are not produced (``certificates.py`` has no midpoint support).
"""
from __future__ import annotations

import hashlib
from fractions import Fraction
from typing import Iterator

import networkx as nx

from . import certificates, nauty, pilot, scores
from .diagnostics import diagnose_pair

ENUM_VERSION = 'fcg-enumeration-1'
UNIT_KEY_VERSION = 'fcg-enum-unit-1'
RANK_RESULT_VERSION = 'fcg-enum-rank-result-1'
EXPR_RESULT_VERSION = 'fcg-enum-expr-result-1'
MODES = ('rank', 'expressivity')
DEFAULT_MAX_WITNESSES = pilot.DEFAULT_MAX_WITNESSES
MAX_SHARDS_PER_N = 4096
LINEAR_CONTROL = {'family': 'power', 'p': '1'}
WITNESS_DIAGNOSTICS = pilot.DIAGNOSTICS[:5]
LP_CLASSES = ('free', 'nonnegative')
RETRY_DENOMINATOR = 10 ** 12
MEMO_LIMIT = 400_000


class ConsistencyError(AssertionError):
    """Two independently certified classifications contradict each other (a bug, never data)."""


class LinearControlViolation(ConsistencyError):
    """The linear control Q(r)=r was certified non-reproducible, which is impossible by construction."""


# ---------------------------------------------------------------------------
# Configuration, shard groups and unit identities
# ---------------------------------------------------------------------------

def _int(value, name, lo, hi):
    if type(value) is not int or not lo <= value <= hi:
        raise ValueError(f'{name} must be an integer in {lo}..{hi}')
    return value


def normalize_config(config: dict) -> dict:
    """Canonical, idempotent config: explicit ``shards`` per n, normalized settings."""
    keys = {'class', 'mode', 'n_min', 'n_max', 'settings', 'shards', 'max_witnesses'}
    if (not isinstance(config, dict) or set(config) - keys
            or not {'class', 'mode', 'n_min', 'n_max', 'settings'} <= set(config)):
        raise ValueError('invalid enumeration config keys')
    cls, mode = config['class'], config['mode']
    if cls not in nauty.CLASSES or mode not in MODES:
        raise ValueError(f'class must be one of {nauty.CLASSES} and mode one of {MODES}')
    n_limit = nauty.MAX_N_BY_CLASS[cls]
    n_min = _int(config['n_min'], 'n_min', 2, n_limit)
    n_max = _int(config['n_max'], 'n_max', n_min, n_limit)
    raw = config['settings']
    if not isinstance(raw, list) or not raw:
        raise ValueError('settings must be a nonempty list')
    settings = [pilot.normalize_setting(s) for s in raw]
    if len({s['id'] for s in settings}) != len(settings):
        raise ValueError('duplicate settings')
    if mode == 'expressivity' and not all(pilot.is_exact_setting(s) for s in settings):
        raise ValueError('expressivity needs exact-rational settings (integer powers, most, ramp, step); fractional '
                         'powers have no rigorous rational enclosure here')
    shards = config.get('shards', {'default': 1})
    if not isinstance(shards, dict) or not shards:
        raise ValueError('shards must be a nonempty object')
    for key, value in shards.items():
        if key != 'default' and (not isinstance(key, str) or not key.isdigit() or not n_min <= int(key) <= n_max):
            raise ValueError(f'shards key {key!r} must be "default" or an n in n_min..n_max')
        _int(value, f'shards[{key!r}]', 1, MAX_SHARDS_PER_N)
    default = shards.get('default', 1)
    explicit = {str(n): shards.get(str(n), default) for n in range(n_min, n_max + 1)}
    witnesses = _int(config.get('max_witnesses', DEFAULT_MAX_WITNESSES), 'max_witnesses', 0, 1000)
    return {'class': cls, 'mode': mode, 'n_min': n_min, 'n_max': n_max, 'settings': settings,
            'shards': explicit, 'max_witnesses': witnesses}


def shard_groups(cfg: dict) -> list[tuple[int, int, int]]:
    """Deterministic ``(n, res, mod)`` order: n ascending, then shard index."""
    return [(n, res, cfg['shards'][str(n)]) for n in range(cfg['n_min'], cfg['n_max'] + 1)
            for res in range(cfg['shards'][str(n)])]


def expected_count(cls: str, n: int, mod: int):
    """Exact shard size when known (an unsplit class), else ``None``; the class total is ``class_total``."""
    return nauty.KNOWN_COUNTS[cls].get(n) if mod == 1 else None


def unit_payload(cfg: dict, tool: dict, n: int, res: int, mod: int, setting: dict) -> dict:
    return {'v': UNIT_KEY_VERSION, 'class': cfg['class'], 'mode': cfg['mode'], 'n': n, 'res': res, 'mod': mod,
            'setting': setting, 'tool': tool, 'expected_count': expected_count(cfg['class'], n, mod),
            'class_total': nauty.KNOWN_COUNTS[cfg['class']].get(n)}


def unit_key(payload: dict) -> str:
    identity = {k: payload[k] for k in ('v', 'class', 'mode', 'n', 'res', 'mod', 'tool')}
    identity['setting_id'] = payload['setting']['id']
    return pilot.sha256_hex(pilot.canonical_json(identity))


def iter_units(cfg: dict, tool: dict) -> Iterator[dict]:
    for n, res, mod in shard_groups(cfg):
        for setting in cfg['settings']:
            yield unit_payload(cfg, tool, n, res, mod, setting)


# ---------------------------------------------------------------------------
# Graph data
# ---------------------------------------------------------------------------

class _UndirectedData:
    """Before profiles and, for every absent edge, after profiles with both arcs added."""

    __slots__ = ('n', 'missing', 'before', 'after')

    def __init__(self, n: int, edges) -> None:
        adj = [[] for _ in range(n)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        adj = [tuple(sorted(a)) for a in adj]
        dist = [pilot._bfs_incoming(n, adj, w) for w in range(n)]
        self.n = n
        self.before = tuple(pilot._counts(d, n) for d in dist)
        present = set(edges)
        self.missing = tuple((u, v) for u in range(n) for v in range(u + 1, n) if (u, v) not in present)
        self.after = {}
        for u, v in self.missing:
            du, dv = dist[u], dist[v]
            profiles = []
            for w in range(n):
                dw = dist[w]
                a, b = dw[u], dw[v]
                row = list(dw)
                for s in range(n):
                    best = dw[s]
                    if a >= 0 and dv[s] >= 0:
                        c = a + 1 + dv[s]
                        if best < 0 or c < best:
                            best = c
                    if b >= 0 and du[s] >= 0:
                        c = b + 1 + du[s]
                        if best < 0 or c < best:
                            best = c
                    row[s] = best
                profiles.append(pilot._counts(row, n))
            self.after[(u, v)] = tuple(profiles)


def graph_data(directed: bool, n: int, pairs):
    return pilot._GraphData(n, tuple(pairs)) if directed else _UndirectedData(n, tuple(pairs))


def events_of(directed: bool, data) -> Iterator[tuple[int, int, tuple]]:
    """``(x, y, after_profiles)`` for every test event: arc x->y, or both gainers of an added edge."""
    for pair in data.missing:
        after = data.after[pair]
        yield pair[0], pair[1], after
        if not directed:
            yield pair[1], pair[0], after


def reach_profiles(directed: bool, n: int, pairs) -> tuple[tuple[int, ...], ...]:
    """Incoming cumulative reach counts of every node (undirected graphs use both directions)."""
    in_adj = [[] for _ in range(n)]
    for u, v in pairs:
        in_adj[v].append(u)
        if not directed:
            in_adj[u].append(v)
    in_adj = [tuple(sorted(a)) for a in in_adj]
    return tuple(pilot._counts(pilot._bfs_incoming(n, in_adj, v), n) for v in range(n))


# ---------------------------------------------------------------------------
# Rank diagnostics
# ---------------------------------------------------------------------------

def _regime(cls: str, setting: dict) -> dict:
    if cls != 'digraphs':
        return {'applies': False, 'quantifier_concave': None, 'discount_convex': True,
                'reason': 'undirected edge addition adds two arcs; the directed single-arc theorem is not '
                          'applied, counts are data'}
    return pilot.theorem_regime(setting)


class RankAccumulator:
    """Aggregate pilot diagnostics over many graphs of one order under one setting."""

    def __init__(self, cls: str, n: int, setting: dict, max_witnesses: int) -> None:
        self.cls, self.n, self.setting, self.cap = cls, n, pilot.normalize_setting(setting), max_witnesses
        self.directed = cls == 'digraphs'
        self.scorer = pilot._scorer(n, self.setting)
        self.regime = _regime(cls, self.setting)
        if (self.directed and self.regime['applies'] and isinstance(self.scorer, pilot._ExactScorer)
                and not self.scorer.concave):
            raise ValueError('declared-concave quantifier is not concave on its exact grid')
        self.tally = {name: [0, 0, 0] for name in pilot.DIAGNOSTICS}  # certified true, false, unresolved
        self.third = {name: [0, 0, 0] for name in pilot.DIAGNOSTICS}
        self.witnesses = {name: [] for name in WITNESS_DIAGNOSTICS}
        self.minimum = {name: None for name in WITNESS_DIAGNOSTICS}
        self.unresolved_examples = []
        self.graphs = self.with_missing = self.missing = self.events = self.edges_total = 0
        self.comparisons = self.resolved = self.rank_eligible = self.rank_hyp_unresolved = 0
        self._memo: dict = {}

    def _outcome(self, yb, zb, ya, za):
        # ``outcome`` is a pure function of the four reach profiles; profile combinations repeat heavily
        # across graphs of one order, and the generic Fraction diagnostics dominate the cost, so memoize.
        key = (yb, zb, ya, za)
        value = self._memo.get(key)
        if value is None:
            if len(self._memo) >= MEMO_LIMIT:
                self._memo.clear()
            value = self._memo[key] = tuple(self.scorer.outcome(yb, zb, ya, za))
        return value

    def _witness(self, code, size, x, y, z, yb, zb, ya, za) -> dict:
        s = self.scorer
        return {'graph': code, 'size': size, 'event': [x, y], 'competitor': z,
                'scores': {'y_before': s.show(s.score(yb)), 'z_before': s.show(s.score(zb)),
                           'y_after': s.show(s.score(ya)), 'z_after': s.show(s.score(za))}}

    def add(self, code: str, pairs) -> None:
        n = self.n
        data = graph_data(self.directed, n, pairs)
        size = len(pairs)
        self.graphs += 1
        self.edges_total += size
        self.missing += len(data.missing)
        self.with_missing += bool(data.missing)
        before = data.before
        for x, y, after in events_of(self.directed, data):
            self.events += 1
            yb, ya = before[y], after[y]
            for z in range(n):
                if z == y:
                    continue
                self.comparisons += 1
                lead, *flags = self._outcome(yb, before[z], ya, after[z])
                if lead is True:
                    self.rank_eligible += 1
                elif lead is None:
                    self.rank_hyp_unresolved += 1
                unresolved = False
                for name, flag in zip(pilot.DIAGNOSTICS, flags):
                    slot = 2 if flag is None else (0 if flag else 1)
                    self.tally[name][slot] += 1
                    if z != x:
                        self.third[name][slot] += 1
                    if flag is None:
                        unresolved = True
                    elif flag and name in self.witnesses:
                        best = self.minimum[name]
                        keep = len(self.witnesses[name]) < self.cap
                        better = best is None or (size, code) < (best['size'], best['graph'])
                        if keep or better:
                            w = self._witness(code, size, x, y, z, yb, before[z], ya, after[z])
                            if keep:
                                self.witnesses[name].append(w)
                            if better:
                                self.minimum[name] = w
                if unresolved or lead is None:
                    if len(self.unresolved_examples) < self.cap:
                        self.unresolved_examples.append(
                            self._witness(code, size, x, y, z, yb, before[z], ya, after[z]))
                else:
                    self.resolved += 1

    def result(self, spec: dict, key: str, coverage: dict) -> dict:
        def fold(tally):
            return {name: {'true': a, 'false': b, 'unresolved': c} for name, (a, b, c) in tally.items()}
        diagnostics = fold(self.tally)
        theorem = pilot._theorem_check(self.regime, diagnostics, self.witnesses)
        return {
            'result_version': RANK_RESULT_VERSION, 'enum_version': ENUM_VERSION, 'mode': 'rank', 'key': key,
            'class': self.cls, 'n': self.n, 'shard': {'res': spec['res'], 'mod': spec['mod']},
            'setting_id': self.setting['id'], 'arithmetic': self.scorer.arithmetic,
            'float_tolerance': pilot.FLOAT_TOLERANCE if self.scorer.arithmetic != 'exact-rational' else None,
            'coverage': coverage,
            'counts': {'graphs': self.graphs, 'graphs_with_absent_pair': self.with_missing,
                       'edges_or_arcs_total': self.edges_total, 'absent_pairs': self.missing,
                       'gainer_events': self.events, 'comparisons': self.comparisons,
                       'comparisons_fully_resolved': self.resolved,
                       'comparisons_unresolved': self.comparisons - self.resolved,
                       'rank_eligible': self.rank_eligible, 'rank_hypothesis_unresolved': self.rank_hyp_unresolved},
            'diagnostics': diagnostics, 'diagnostics_third_party': fold(self.third),
            'witness_cap': self.cap, 'witnesses': self.witnesses, 'minimum_witnesses': self.minimum,
            'unresolved_examples': self.unresolved_examples,
            'theorem_check': theorem, 'theorem_violation': theorem['status'] == 'VIOLATION'}


def _coverage(stream: nauty.ShardStream, processed: int, digest, expected) -> dict:
    if stream.generated != processed:
        raise nauty.NautyError(f'processed {processed} graphs but nauty generated {stream.generated}')
    if expected is not None and processed != expected:
        raise nauty.NautyError(f'shard has {processed} graphs but the known class size is {expected}')
    return {'generated': stream.generated, 'processed': processed, 'expected': expected,
            'codes_sha256': digest.hexdigest()}


def _run_shard(payload: dict, acc) -> dict:
    stream = nauty.ShardStream(payload['class'], payload['n'], payload['res'], payload['mod'])
    digest = hashlib.sha256()
    for code, _, pairs in stream:
        digest.update(code.encode('ascii') + b'\n')
        acc.add(code, pairs)
    return acc.result(payload, unit_key(payload), _coverage(stream, acc.graphs, digest, payload['expected_count']))


def evaluate_rank_shard(payload: dict, *, max_witnesses: int = DEFAULT_MAX_WITNESSES) -> dict:
    """Rank diagnostics for every graph of the shard under the unit's setting."""
    return _run_shard(payload, RankAccumulator(payload['class'], payload['n'], payload['setting'], max_witnesses))


# ---------------------------------------------------------------------------
# Linear expressivity
# ---------------------------------------------------------------------------

def _discover(matrix, domain):
    """``(result, solver calls)``; an unresolved result is retried once with a larger rational denominator."""
    found = certificates.discover(matrix, domain)
    if found.status in ('unresolved', 'numerical_failure'):
        retry = certificates.discover(matrix, domain, max_denominator=RETRY_DENOMINATOR)
        if retry.status in ('primal_certified', 'alternative_certified'):
            return retry, 2
        return found, 2
    return found, 1


def classify_system(matrix: tuple) -> dict:
    """Classify a nonempty strict system ``A w >= 1`` for both weight classes with exact certificates.

    ``{'free': (status, cert), 'nonnegative': (status, cert), 'solver_calls': k, 'details': {...}}`` with
    status ``reproducible`` (an exactly checked ``w``), ``separated`` (an exactly checked Farkas alternative) or
    ``unresolved`` (nothing certified; never counted as separated).  The second class is derived exactly from
    the first when the certificate transfers (a free alternative is also a nonnegative alternative; a
    nonnegative ``w`` is also a free ``w``), and solved by its own LP otherwise.
    """
    rows = [list(r) for r in matrix]
    calls = 0
    details = {}

    def run(domain):
        nonlocal calls
        found, used = _discover(rows, domain)
        calls += used
        if found.status == 'primal_certified':
            return 'reproducible', found.vector
        if found.status == 'alternative_certified':
            return 'separated', found.vector
        details[domain] = found.status
        return 'unresolved', None

    free = run('free')
    nonneg = None
    if free[0] == 'separated':
        if not certificates.check_alternative(rows, free[1], 'nonnegative'):
            raise ConsistencyError('a free-sign alternative failed the nonnegative check')
        nonneg = ('separated', free[1])
    elif free[0] == 'reproducible' and all(w >= 0 for w in free[1]):
        if not certificates.check_primal(rows, free[1], 'nonnegative'):
            raise ConsistencyError('a nonnegative certificate failed the nonnegative check')
        nonneg = ('reproducible', free[1])
    if nonneg is None:
        nonneg = run('nonnegative')
        if nonneg[0] == 'reproducible':
            if free[0] == 'separated':
                raise ConsistencyError('free alternative and nonnegative primal both certified')
            if free[0] == 'unresolved':
                if not certificates.check_primal(rows, nonneg[1], 'free'):
                    raise ConsistencyError('a nonnegative certificate failed the free check')
                free = ('reproducible', nonneg[1])
    return {'free': free, 'nonnegative': nonneg, 'solver_calls': calls, 'details': details}


def strict_system(profiles, scorer) -> tuple:
    """Sorted distinct rows ``R_a - R_b`` between adjacent score levels."""
    by_score: dict = {}
    for p in sorted(set(profiles)):
        by_score.setdefault(scorer.score(p), []).append(p)
    levels = [by_score[s] for s in sorted(by_score, reverse=True)]
    rows = set()
    for high, low in zip(levels, levels[1:]):
        for a in high:
            for b in low:
                rows.add(tuple(x - y for x, y in zip(a, b)))
    return tuple(sorted(rows))


class ExpressivityAccumulator:
    def __init__(self, cls: str, n: int, setting: dict, max_witnesses: int) -> None:
        self.cls, self.n, self.setting, self.cap = cls, n, pilot.normalize_setting(setting), max_witnesses
        if not pilot.is_exact_setting(self.setting):
            raise ValueError('expressivity needs an exact-rational setting')
        self.directed = cls == 'digraphs'
        self.scorer = pilot._ExactScorer(n, self.setting)
        self.control = self.setting['quantifier'] == LINEAR_CONTROL
        self.cache: dict = {}
        self.graphs = self.trivial = self.cache_hits = self.solver_calls = 0
        self.counts = {c: {'reproducible': 0, 'separated': 0, 'unresolved': 0} for c in LP_CLASSES}
        self.best = {c: None for c in LP_CLASSES}
        self.unresolved_examples = []
        self.unresolved_reasons: dict = {}

    def add(self, code: str, pairs) -> None:
        size = len(pairs)
        self.graphs += 1
        profiles = reach_profiles(self.directed, self.n, pairs)
        matrix = strict_system(profiles, self.scorer)
        if not matrix:
            self.trivial += 1
            for c in LP_CLASSES:
                self.counts[c]['reproducible'] += 1
            return
        verdict = self.cache.get(matrix)
        if verdict is None:
            verdict = self.cache[matrix] = classify_system(matrix)
            self.solver_calls += verdict['solver_calls']
        else:
            self.cache_hits += 1
        for c in LP_CLASSES:
            status, cert = verdict[c]
            self.counts[c][status] += 1
            if status == 'separated':
                if self.control:
                    raise LinearControlViolation(f'linear control certified non-reproducible on {code}')
                best = self.best[c]
                if best is None or (size, code) < (best[0], best[1]):
                    self.best[c] = (size, code, profiles, matrix, cert)
            elif status == 'unresolved':
                reason = verdict['details'].get(c, 'unknown')
                self.unresolved_reasons[reason] = self.unresolved_reasons.get(reason, 0) + 1
                if len(self.unresolved_examples) < self.cap:
                    self.unresolved_examples.append({'graph': code, 'class': c, 'solver': reason})

    def _witness(self, c, record) -> dict:
        size, code, profiles, matrix, cert = record
        scores_ = [self.scorer.score(p) for p in profiles]
        pairs = {}
        for a, pa in enumerate(profiles):
            for b, pb in enumerate(profiles):
                if scores_[a] > scores_[b]:
                    pairs.setdefault(tuple(x - y for x, y in zip(pa, pb)), (a, b))
        rows = [{'vector': list(row), 'high': pairs[row][0], 'low': pairs[row][1]} for row in matrix]
        return {'class': c, 'graph_class': self.cls, 'graph': code, 'n': self.n, 'size': size,
                'setting_id': self.setting['id'], 'profiles': [list(p) for p in profiles],
                'scores': [str(s) for s in scores_], 'rows': rows, 'lambda': [str(x) for x in cert],
                'certificate': 'farkas: lambda >= 0, sum 1, lambda^T A == 0 (free) / <= 0 (nonnegative)'}

    def result(self, spec: dict, key: str, coverage: dict) -> dict:
        for c in LP_CLASSES:
            if sum(self.counts[c].values()) != self.graphs:
                raise ConsistencyError('class counts do not add up to the graph count')
        return {
            'result_version': EXPR_RESULT_VERSION, 'enum_version': ENUM_VERSION, 'mode': 'expressivity', 'key': key,
            'class': self.cls, 'n': self.n, 'shard': {'res': spec['res'], 'mod': spec['mod']},
            'setting_id': self.setting['id'], 'arithmetic': 'exact-rational', 'coverage': coverage,
            'linear_control': self.control,
            'counts': {'graphs': self.graphs, 'trivial_systems': self.trivial, 'distinct_systems': len(self.cache),
                       'cache_hits': self.cache_hits, 'solver_calls': self.solver_calls},
            'classes': self.counts, 'unresolved_reasons': self.unresolved_reasons,
            'unresolved_examples': self.unresolved_examples, 'witness_cap': self.cap,
            'smallest_witness': {c: (self._witness(c, self.best[c]) if self.best[c] else None) for c in LP_CLASSES},
            'unresolved_total': sum(self.counts[c]['unresolved'] for c in LP_CLASSES)}


def evaluate_expressivity_shard(payload: dict, *, max_witnesses: int = DEFAULT_MAX_WITNESSES) -> dict:
    return _run_shard(payload, ExpressivityAccumulator(payload['class'], payload['n'], payload['setting'],
                                                       max_witnesses))


def evaluate_shard(payload: dict, *, max_witnesses: int = DEFAULT_MAX_WITNESSES) -> dict:
    fn = evaluate_rank_shard if payload['mode'] == 'rank' else evaluate_expressivity_shard
    return fn(payload, max_witnesses=max_witnesses)


def unresolved_count(result: dict) -> int:
    return result['counts']['comparisons_unresolved'] if result['mode'] == 'rank' else result['unresolved_total']


def violation_reason(result: dict):
    """Text for a result that must fail loudly (theorem violation), else ``None``."""
    if result['mode'] == 'rank' and result.get('theorem_violation'):
        t = result['theorem_check']
        return (f'THEOREM VIOLATION ({result["class"]} n={result["n"]} {result["setting_id"]}): '
                f'{t["rank_axiom_failures"]} rank-axiom and {t["gain_dominance_failures"]} gain-dominance '
                'failures under concave Q and convex g')
    return None


# ---------------------------------------------------------------------------
# Independent witness verification (shares no BFS or scorer code with the evaluators)
# ---------------------------------------------------------------------------

def _graph_from_code(cls: str, code: str) -> nx.Graph:
    n, pairs = nauty.parse(cls, code)
    g = nx.DiGraph() if cls == 'digraphs' else nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(pairs)
    return g


def exact_owa(graph: nx.Graph, node: int, setting: dict) -> Fraction:
    """Direct OWA with Fractions: sort all N memberships descending, weights Q(i/N) - Q((i-1)/N)."""
    setting = pilot.normalize_setting(setting)
    N = len(graph) - 1
    reverse = graph.reverse(copy=False) if graph.is_directed() else graph
    distances = nx.single_source_shortest_path_length(reverse, node)
    g = setting['discount']
    member = sorted((Fraction(1, d) if g['family'] == 'harmonic' else Fraction(g['delta']) ** d
                     for d in distances.values() if d), reverse=True)
    member += [Fraction(0)] * (N - len(member))
    q = pilot._exact_quantifier(setting['quantifier'])
    return sum(((q(Fraction(i, N)) - q(Fraction(i - 1, N))) * m for i, m in enumerate(member, 1)), Fraction(0))


def verify_expressivity_witness(w: dict, setting: dict) -> list[str]:
    """Exact re-verification of a certified non-reproducibility witness; returns error strings."""
    errors = []
    try:
        setting = pilot.normalize_setting(setting)
        if w['setting_id'] != setting['id'] or w['class'] not in LP_CLASSES:
            return ['witness setting or class does not match']
        graph = _graph_from_code(w['graph_class'], w['graph'])
        n = len(graph)
        if n != w['n'] or graph.number_of_edges() != w['size']:
            errors.append('graph code differs from the stated order or size')
        scores_ = [exact_owa(graph, v, setting) for v in range(n)]
        if [str(s) for s in scores_] != w['scores']:
            errors.append('stored scores differ from independent exact scores')
        reverse = graph.reverse(copy=False) if graph.is_directed() else graph
        profiles = [[sum(1 for d in nx.single_source_shortest_path_length(reverse, v).values() if 0 < d <= t)
                     for t in range(1, n)] for v in range(n)]
        if profiles != w['profiles']:
            errors.append('stored reach profiles differ from independent profiles')
        matrix = []
        for row in w['rows']:
            a, b = row['high'], row['low']
            if not (0 <= a < n and 0 <= b < n) or not scores_[a] > scores_[b]:
                errors.append('a row is not a strict score preference')
            elif row['vector'] != [x - y for x, y in zip(profiles[a], profiles[b])]:
                errors.append('a row is not the difference of the two reach profiles')
            matrix.append(row['vector'])
        vectors = {tuple(r['vector']) for r in w['rows']}
        distinct = sorted(set(scores_))
        for hi, lo in zip(distinct[1:], distinct):  # adjacent levels imply the whole strict order
            for a in range(n):
                for b in range(n):
                    if (scores_[a], scores_[b]) == (hi, lo) and tuple(
                            x - y for x, y in zip(profiles[a], profiles[b])) not in vectors:
                        errors.append('a strict preference between adjacent score levels has no row')
        lam = [Fraction(x) for x in w['lambda']]
        domain = 'free' if w['class'] == 'free' else 'nonnegative'
        if len(lam) != len(matrix) or not certificates.check_alternative(matrix, lam, domain):
            errors.append('the Farkas certificate does not verify exactly')
    except Exception as exc:  # a malformed witness is a verification failure, not a crash
        errors.append(f'witness could not be verified: {type(exc).__name__}: {exc}')
    return errors


def _float_scores(graph: nx.Graph, nodes, setting: dict) -> dict:
    q = pilot._float_quantifier(setting['quantifier'])
    g = pilot._float_discount(setting['discount'])
    return {v: scores.reach_score(scores.incoming_profile(graph, v), q, g) for v in nodes}


def verify_rank_witness(w: dict, cls: str, setting: dict, diagnostic: str) -> list[str]:
    """Re-derive the four scores of a rank witness with networkx BFS and ``scores.reach_score`` (floats) and
    check the claimed diagnostic on the stored scores.  Stored scores must agree with the independent float
    scores within ``pilot.FLOAT_TOLERANCE``."""
    errors = []
    try:
        setting = pilot.normalize_setting(setting)
        graph = _graph_from_code(cls, w['graph'])
        x, y = w['event']
        z = w['competitor']
        if graph.has_edge(x, y) or x == y or z == y:
            return ['witness event is not an absent pair or the competitor is the gainer']
        changed = graph.copy()
        changed.add_edge(x, y)
        before = _float_scores(graph, (y, z), setting)
        after = _float_scores(changed, (y, z), setting)
        got = {'y_before': before[y], 'z_before': before[z], 'y_after': after[y], 'z_after': after[z]}
        stored = {k: (Fraction(v) if isinstance(v, str) else v) for k, v in w['scores'].items()}
        for k, value in got.items():
            if abs(float(stored[k]) - value) > pilot.FLOAT_TOLERANCE * max(1.0, abs(value)):
                errors.append(f'{k} differs from the independent float score')
        flags = diagnose_pair(stored['y_before'], stored['z_before'], stored['y_after'], stored['z_after'])
        if not getattr(flags, diagnostic):
            errors.append(f'the stored scores do not exhibit {diagnostic}')
    except Exception as exc:
        errors.append(f'witness could not be verified: {type(exc).__name__}: {exc}')
    return errors
