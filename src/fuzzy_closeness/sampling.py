"""Pure core of the S4.5 sampling adapter: seeded random-graph models, directed policies, unit evaluation.

Every sample is identified by a canonical *spec* (model, order, parameters, directed policy, replicate index);
its seed is ``pilot.derive_seed(master_seed, canonical spec)`` so neither worker count nor order can change a
sample.  Graphs come from NetworkX generators (``gnp_random_graph``, ``barabasi_albert_graph``,
``stochastic_block_model``, ``random_geometric_graph``), which are deterministic for a fixed seed and library
version (the locked version is part of the run identity); the producer also persists every generated graph in
the canonical ``fcg-graph-1`` encoding before any unit that uses it may run, and validation regenerates it.

Directed policies for undirected generators (``reciprocal``, ``random_orientation``, ``mixed``,
``newer_to_older``) are documented in ``orient``; ``undirected`` keeps the sample undirected and evaluates edge
additions with the enumeration module (both endpoints as gainer).  Directed samples use ``pilot.evaluate_unit``
unchanged.
"""
from __future__ import annotations

import itertools
import json
import random
from fractions import Fraction

import networkx as nx

from . import enumeration, nauty, pilot

SAMPLING_VERSION = 'fcg-sampling-1'
GENERATOR = 'fcg-sample-1'
UNIT_KEY_VERSION = 'fcg-sample-unit-1'
RESULT_VERSION = 'fcg-sample-result-1'
MAX_GRAPHS = 200_000
MAX_N = 200
DEFAULT_BATCH = 10
MAX_BATCH = 100
DEFAULT_MAX_WITNESSES = 3
DIRECTED_MODELS = {'er_directed': ('p',), 'sbm_directed': ('k', 'p_in', 'p_out')}
UNDIRECTED_MODELS = {'er_undirected': ('p',), 'ba': ('m',), 'sbm_undirected': ('k', 'p_in', 'p_out'),
                     'rgg': ('radius',)}
MODELS = {**DIRECTED_MODELS, **UNDIRECTED_MODELS}
INT_PARAMS = ('m', 'k')
NATIVE = {'kind': 'native'}
POLICIES = ('reciprocal', 'random_orientation', 'mixed', 'newer_to_older', 'undirected')


def _rational(value, name, lo=0, hi=1):
    if isinstance(value, bool) or isinstance(value, float):
        raise ValueError(f'{name} must be an int or a string such as "1/4", not a float')
    try:
        out = Fraction(value)
    except (TypeError, ValueError, ZeroDivisionError):
        raise ValueError(f'{name} must be rational') from None
    if not lo <= out <= hi:
        raise ValueError(f'{name} must be in [{lo}, {hi}]')
    return out


def normalize_policy(policy, model: str) -> dict:
    if model in DIRECTED_MODELS:
        if policy not in (None, 'native', {'kind': 'native'}):
            raise ValueError(f'{model} is natively directed and takes no policy')
        return dict(NATIVE)
    spec = {'kind': policy} if isinstance(policy, str) else policy
    if not isinstance(spec, dict) or spec.get('kind') not in POLICIES:
        raise ValueError(f'policy must be one of {POLICIES}')
    kind = spec['kind']
    allowed = {'kind', 'reciprocal'} if kind == 'mixed' else {'kind'}
    if set(spec) - allowed or (kind == 'mixed' and 'reciprocal' not in spec):
        raise ValueError(f'invalid policy fields for {kind!r}')
    if kind == 'newer_to_older' and model != 'ba':
        raise ValueError('newer_to_older needs a growth order and is defined for model "ba" only')
    if kind == 'mixed':
        rho = _rational(spec['reciprocal'], 'reciprocal', 0, 1)
        if not 0 < rho < 1:
            raise ValueError('mixed needs 0 < reciprocal < 1')
        return {'kind': 'mixed', 'reciprocal': str(rho)}
    return {'kind': kind}


def normalize_params(model: str, params: dict) -> dict:
    """One concrete parameter assignment (scalars)."""
    names = MODELS[model]
    if not isinstance(params, dict) or set(params) != set(names):
        raise ValueError(f'{model} needs exactly the parameters {names}')
    out = {}
    for name in names:
        value = params[name]
        if name in INT_PARAMS:
            if type(value) is not int or value < 1:
                raise ValueError(f'{name} must be a positive integer')
            out[name] = value
        else:
            out[name] = str(_rational(value, name, 0, 1 if name != 'radius' else 2))
    return out


def normalize_config(config: dict) -> dict:
    keys = {'master_seed', 'settings', 'designs', 'max_witnesses', 'batch_size'}
    if not isinstance(config, dict) or set(config) - keys or not {'master_seed', 'settings', 'designs'} <= set(config):
        raise ValueError('invalid sampling config keys')
    seed, witnesses = config['master_seed'], config.get('max_witnesses', DEFAULT_MAX_WITNESSES)
    batch = config.get('batch_size', DEFAULT_BATCH)
    if (type(seed) is not int or seed < 0 or type(witnesses) is not int or not 0 <= witnesses <= 1000
            or type(batch) is not int or not 1 <= batch <= MAX_BATCH):
        raise ValueError('invalid master_seed, max_witnesses or batch_size')
    raw = config['settings']
    if not isinstance(raw, list) or not raw:
        raise ValueError('settings must be a nonempty list')
    settings = [pilot.normalize_setting(s) for s in raw]
    if len({s['id'] for s in settings}) != len(settings):
        raise ValueError('duplicate settings')
    designs = config['designs']
    if not isinstance(designs, list) or not designs:
        raise ValueError('designs must be a nonempty list')
    out = []
    for design in designs:
        if (not isinstance(design, dict) or set(design) - {'model', 'n', 'params', 'policies', 'graphs'}
                or not {'model', 'n', 'params', 'graphs'} <= set(design) or design['model'] not in MODELS):
            raise ValueError('invalid design')
        model, graphs = design['model'], design['graphs']
        ns = design['n']
        if (not isinstance(ns, list) or not ns or any(type(n) is not int or not 3 <= n <= MAX_N for n in ns)
                or type(graphs) is not int or graphs < 1):
            raise ValueError('design needs n values in 3..200 and a positive graph count')
        if len(set(ns)) != len(ns):
            raise ValueError('duplicate n values')
        grid = design['params']
        if not isinstance(grid, dict) or set(grid) != set(MODELS[model]) or any(
                not isinstance(v, list) or not v for v in grid.values()):
            raise ValueError(f'{model} params must map each of {MODELS[model]} to a nonempty list')
        combos = [normalize_params(model, dict(zip(sorted(grid), vals)))
                  for vals in itertools.product(*(grid[k] for k in sorted(grid)))]
        if model == 'ba' and any(c['m'] >= n for c in combos for n in ns):
            raise ValueError('Barabasi-Albert needs m < n')
        if model.startswith('sbm_') and any(c['k'] > n for c in combos for n in ns):
            raise ValueError('block count k must not exceed n')
        entry = {'model': model, 'n': ns, 'graphs': graphs,
                 'params': {name: sorted({c[name] for c in combos},
                                         key=(lambda v: v) if name in INT_PARAMS else Fraction)
                            for name in sorted(grid)}}
        if model in DIRECTED_MODELS:
            if 'policies' in design:
                raise ValueError(f'{model} is natively directed and takes no policies')
        else:
            if not isinstance(design.get('policies'), list) or not design['policies']:
                raise ValueError(f'{model} needs a nonempty policies list')
            entry['policies'] = [normalize_policy(p, model) for p in design['policies']]
            if len({pilot.canonical_json(p) for p in entry['policies']}) != len(entry['policies']):
                raise ValueError('duplicate policies')
        out.append(entry)
    cfg = {'master_seed': seed, 'settings': settings, 'max_witnesses': witnesses, 'batch_size': batch,
           'designs': out}
    if count_specs(cfg) > MAX_GRAPHS:
        raise ValueError(f'more than {MAX_GRAPHS} graphs')
    return cfg


def iter_specs(cfg: dict):
    """Deterministic sequence of sample specs: design, n, parameters (sorted names), policy, replicate."""
    for design in cfg['designs']:
        model = design['model']
        names = sorted(design['params'])
        for n in design['n']:
            for vals in itertools.product(*(design['params'][k] for k in names)):
                params = normalize_params(model, dict(zip(names, vals)))
                for policy in design.get('policies', [NATIVE]):
                    for replicate in range(design['graphs']):
                        yield {'generator': GENERATOR, 'model': model, 'n': n, 'params': params,
                               'policy': policy, 'replicate': replicate}


def count_specs(cfg: dict) -> int:
    return sum(len(d['n']) * len(d.get('policies', [NATIVE])) * d['graphs']
               * len(list(itertools.product(*d['params'].values()))) for d in cfg['designs'])


def _sbm_sizes(n: int, k: int) -> list[int]:
    if not 1 <= k <= n:
        raise ValueError('block count k must be in 1..n')
    base, extra = divmod(n, k)
    return [base + (i < extra) for i in range(k)]


def sample_seeds(spec: dict, master_seed: int) -> tuple[int, int]:
    text = pilot.canonical_json(spec)
    return (pilot.derive_seed(master_seed, text),
            pilot.derive_seed(master_seed, pilot.canonical_json({'orientation_of': spec})))


def orient(graph: nx.Graph, policy: dict, rng: random.Random) -> nx.DiGraph:
    """Directed policy for an undirected sample; edges are visited in sorted ``(u < v)`` order.

    ``reciprocal``: both arcs.  ``random_orientation``: one arc, ``u -> v`` if ``getrandbits(1) == 0`` else
    ``v -> u``.  ``mixed``: reciprocal if ``getrandbits(53) / 2**53 < rho`` (compared in integers), otherwise a
    random orientation as above.  ``newer_to_older``: ``v -> u`` for ``u < v`` (growth order of the
    Barabasi-Albert labels: a newer node points at the older node it attached to).
    """
    out = nx.DiGraph()
    out.add_nodes_from(range(len(graph)))
    kind = policy['kind']
    rho = Fraction(policy['reciprocal']) if kind == 'mixed' else None
    for u, v in sorted(tuple(sorted(e)) for e in graph.edges()):
        if kind == 'reciprocal':
            out.add_edges_from([(u, v), (v, u)])
        elif kind == 'newer_to_older':
            out.add_edge(v, u)
        elif kind == 'random_orientation':
            out.add_edge(*((u, v) if rng.getrandbits(1) == 0 else (v, u)))
        elif kind == 'mixed':
            if rng.getrandbits(53) * rho.denominator < rho.numerator * (1 << 53):
                out.add_edges_from([(u, v), (v, u)])
            else:
                out.add_edge(*((u, v) if rng.getrandbits(1) == 0 else (v, u)))
        else:
            raise ValueError(f'unknown policy {kind!r}')
    return out


def generate(spec: dict, master_seed: int) -> tuple[dict, int]:
    """``(canonical graph encoding, seed)`` of a sample spec; depends only on the spec and the master seed."""
    if spec.get('generator') != GENERATOR or spec.get('model') not in MODELS:
        raise ValueError('unknown sample generator or model')
    model, n, params, policy = spec['model'], spec['n'], spec['params'], spec['policy']
    seed, orientation_seed = sample_seeds(spec, master_seed)
    directed_native = model in DIRECTED_MODELS
    if model.startswith('er_'):
        graph = nx.gnp_random_graph(n, float(Fraction(params['p'])), seed=seed, directed=directed_native)
    elif model == 'ba':
        graph = nx.barabasi_albert_graph(n, params['m'], seed=seed)
    elif model.startswith('sbm_'):
        k = params['k']
        sizes = _sbm_sizes(n, k)
        p_in, p_out = float(Fraction(params['p_in'])), float(Fraction(params['p_out']))
        probs = [[p_in if i == j else p_out for j in range(k)] for i in range(k)]
        graph = nx.stochastic_block_model(sizes, probs, seed=seed, directed=directed_native)
    else:
        graph = nx.random_geometric_graph(n, float(Fraction(params['radius'])), seed=seed)
    fresh = nx.DiGraph() if directed_native else nx.Graph()
    fresh.add_nodes_from(range(n))
    fresh.add_edges_from((u, v) for u, v in graph.edges() if u != v)
    graph = fresh
    if not directed_native and policy['kind'] != 'undirected':
        graph = orient(graph, policy, random.Random(orientation_seed))
    return pilot.encode_graph(graph), seed


def unit_source(spec: dict, seed: int, master_seed: int) -> dict:
    return {'kind': 'sample', 'spec': spec, 'seed': seed, 'master_seed': master_seed}


def graph_code(enc: dict) -> str:
    """graph6 code of an undirected encoding (used to identify undirected sample witnesses)."""
    directed, n, edges = pilot._validated_encoding(enc)
    if directed:
        raise ValueError('graph6 needs an undirected graph')
    return nauty.encode_graph6(n, edges)


def evaluate_sample(enc: dict, setting: dict, source: dict, *, max_witnesses: int) -> dict:
    """Directed samples: the pilot evaluator verbatim.  Undirected samples: edge addition, both endpoints."""
    directed, n, edges = pilot._validated_encoding(enc)
    if directed:
        return pilot.evaluate_unit(pilot.make_unit(enc, setting, source), max_witnesses=max_witnesses)
    setting = pilot.normalize_setting(setting)
    acc = enumeration.RankAccumulator('undirected_sample', n, setting, max_witnesses)
    code = graph_code(enc)
    acc.add(code, edges)
    key = pilot.sha256_hex(pilot.canonical_json({'v': UNIT_KEY_VERSION, 'graph': enc, 'param': setting['id']}))
    coverage = {'generated': 1, 'processed': 1, 'expected': 1, 'codes_sha256': pilot.sha256_hex(code + '\n')}
    result = acc.result({'res': 0, 'mod': 1}, key, coverage)
    result['graph_key'] = pilot.graph_key(enc)
    return result


# ---------------------------------------------------------------------------
# Batches: the durable input of a unit and its evaluation
# ---------------------------------------------------------------------------

def iter_batches(cfg: dict):
    """Lists of consecutive replicate specs of ONE variant, at most ``batch_size`` long, in plan order."""
    for _, group in itertools.groupby(iter_specs(cfg), key=lambda sp: pilot.canonical_json(
            {k: v for k, v in sp.items() if k != 'replicate'})):
        group = list(group)
        for i in range(0, len(group), cfg['batch_size']):
            yield group[i:i + cfg['batch_size']]


def count_batches(cfg: dict) -> int:
    total = 0
    for d in cfg['designs']:
        variants = (len(d['n']) * len(d.get('policies', [NATIVE]))
                    * len(list(itertools.product(*d['params'].values()))))
        total += variants * -(-d['graphs'] // cfg['batch_size'])
    return total


def build_batch(specs: list, master_seed: int) -> bytes:
    """Canonical bytes of a batch: every sample's spec, seed and canonical graph, hashed per graph."""
    entries = []
    for spec in specs:
        enc, seed = generate(spec, master_seed)
        entries.append({'spec': spec, 'seed': seed, 'graph': enc, 'graph_key': pilot.graph_key(enc)})
    return pilot.canonical_json({'version': SAMPLING_VERSION, 'master_seed': master_seed,
                                 'graphs': entries}).encode('ascii')


def batch_payload(data: bytes) -> dict:
    """Parsed batch (strict); every graph encoding is validated."""
    obj = json.loads(data)
    if (not isinstance(obj, dict) or set(obj) != {'version', 'master_seed', 'graphs'}
            or obj['version'] != SAMPLING_VERSION or pilot.canonical_json(obj).encode('ascii') != data):
        raise ValueError('not a canonical sampling batch')
    for entry in obj['graphs']:
        if pilot.graph_key(entry['graph']) != entry['graph_key']:
            raise ValueError('graph key mismatch')
    return obj


def evaluate_batch(batch: dict, setting: dict, *, max_witnesses: int) -> dict:
    """Evaluate every graph of a batch under one setting; per-graph results are kept (the unit of
    replication is the graph)."""
    setting = pilot.normalize_setting(setting)
    results, totals = [], {'comparisons': 0, 'comparisons_unresolved': 0, 'missing': 0,
                           'diagnostics': {name: {'true': 0, 'false': 0, 'unresolved': 0}
                                           for name in pilot.DIAGNOSTICS}}
    violations = 0
    for entry in batch['graphs']:
        source = unit_source(entry['spec'], entry['seed'], batch['master_seed'])
        result = evaluate_sample(entry['graph'], setting, source, max_witnesses=max_witnesses)
        results.append({'spec': entry['spec'], 'seed': entry['seed'], 'graph_key': entry['graph_key'],
                        'result': result})
        counts = result['counts']
        totals['comparisons'] += counts['comparisons']
        totals['comparisons_unresolved'] += counts['comparisons_unresolved']
        totals['missing'] += counts.get('missing_arcs', counts.get('absent_pairs', 0))
        violations += bool(result['theorem_violation'])
        for name, tally in result['diagnostics'].items():
            for k in ('true', 'false', 'unresolved'):
                totals['diagnostics'][name][k] += tally[k]
    return {'result_version': RESULT_VERSION, 'sampling_version': SAMPLING_VERSION, 'setting_id': setting['id'],
            'graphs': len(results), 'graph_results': results, 'totals': totals,
            'theorem_violations': violations, 'witness_cap': max_witnesses,
            'unresolved_total': totals['comparisons_unresolved']}


def violation_reason(result: dict):
    if result['theorem_violations']:
        return (f'THEOREM VIOLATION in {result["theorem_violations"]} sampled graph(s) under {result["setting_id"]}: '
                'concave Q and convex g produced a certified rank-axiom or gain-dominance failure')
    return None
