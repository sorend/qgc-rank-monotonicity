"""S4.5 sampling core: models, seeds, directed policies, batches and evaluation (no coordinator here)."""
import json
import random

import networkx as nx
import pytest

from fuzzy_closeness import enumeration as E, nauty, pilot, sampling as S

H = {'family': 'harmonic'}
X2 = {'family': 'exponential', 'delta': '1/2'}
P2 = pilot.make_setting({'family': 'power', 'p': '2'}, H)
P1 = pilot.make_setting({'family': 'power', 'p': '1'}, X2)
HALF = pilot.make_setting({'family': 'power', 'p': '1/2'}, X2)
RAMP = pilot.make_setting({'family': 'ramp', 'threshold': '3/10'}, H)


def spec(model, n, params, policy=None, replicate=0):
    return {'generator': S.GENERATOR, 'model': model, 'n': n, 'params': S.normalize_params(model, params),
            'policy': S.normalize_policy(policy, model), 'replicate': replicate}


def config(**change):
    base = {'master_seed': 5, 'settings': [P2, HALF], 'batch_size': 2, 'designs': [
        {'model': 'er_directed', 'n': [5, 6], 'params': {'p': ['1/4']}, 'graphs': 3},
        {'model': 'ba', 'n': [6], 'params': {'m': [2]}, 'policies': ['reciprocal', 'undirected'], 'graphs': 2}]}
    base.update(change)
    return S.normalize_config(base)


# --- configuration -----------------------------------------------------------------------------------------

def test_config_is_idempotent_and_counts_specs_and_batches():
    cfg = config()
    assert S.normalize_config(cfg) == cfg
    specs = list(S.iter_specs(cfg))
    assert len(specs) == S.count_specs(cfg) == 3 * 2 + 2 * 2
    batches = list(S.iter_batches(cfg))
    assert len(batches) == S.count_batches(cfg) == 2 + 2 + 1 + 1
    assert [sp for b in batches for sp in b] == specs
    for b in batches:  # a batch never crosses a variant and never exceeds batch_size
        assert len(b) <= 2 and len({json.dumps({k: v for k, v in sp.items() if k != 'replicate'}) for sp in b}) == 1


def test_specs_are_distinct_and_deterministically_ordered():
    cfg = config()
    specs = list(S.iter_specs(cfg))
    assert len({pilot.canonical_json(sp) for sp in specs}) == len(specs)
    assert specs == list(S.iter_specs(S.normalize_config(json.loads(json.dumps(cfg)))))
    assert [sp['replicate'] for sp in specs[:3]] == [0, 1, 2] and specs[0]['n'] == 5 and specs[3]['n'] == 6


@pytest.mark.parametrize('change', [
    {'master_seed': -1}, {'master_seed': True}, {'settings': []}, {'settings': [P2, P2]}, {'batch_size': 0},
    {'batch_size': 101}, {'max_witnesses': -1}, {'unknown': 1}, {'designs': []},
    {'designs': [{'model': 'nope', 'n': [5], 'params': {}, 'graphs': 1}]},
    {'designs': [{'model': 'er_directed', 'n': [5], 'params': {'p': [0.25]}, 'graphs': 1}]},   # float, not rational
    {'designs': [{'model': 'er_directed', 'n': [5], 'params': {'p': ['3/2']}, 'graphs': 1}]},
    {'designs': [{'model': 'er_directed', 'n': [5, 5], 'params': {'p': ['1/4']}, 'graphs': 1}]},
    {'designs': [{'model': 'er_directed', 'n': [2], 'params': {'p': ['1/4']}, 'graphs': 1}]},
    {'designs': [{'model': 'er_directed', 'n': [5], 'params': {'p': ['1/4']}, 'graphs': 0}]},
    {'designs': [{'model': 'er_directed', 'n': [5], 'params': {'p': ['1/4']}, 'graphs': 1, 'policies': ['reciprocal']}]},
    {'designs': [{'model': 'er_undirected', 'n': [5], 'params': {'p': ['1/4']}, 'graphs': 1}]},
    {'designs': [{'model': 'er_undirected', 'n': [5], 'params': {'p': ['1/4']}, 'graphs': 1,
                  'policies': ['newer_to_older']}]},
    {'designs': [{'model': 'er_undirected', 'n': [5], 'params': {'p': ['1/4']}, 'graphs': 1,
                  'policies': ['reciprocal', 'reciprocal']}]},
    {'designs': [{'model': 'ba', 'n': [5], 'params': {'m': [5]}, 'policies': ['reciprocal'], 'graphs': 1}]},
    {'designs': [{'model': 'er_undirected', 'n': [5], 'params': {'p': ['1/4']}, 'graphs': 1,
                  'policies': [{'kind': 'mixed', 'reciprocal': 1.5}]}]},
    {'designs': [{'model': 'sbm_undirected', 'n': [5], 'params': {'k': [9], 'p_in': ['1/2'], 'p_out': ['1/9']},
                  'policies': ['reciprocal'], 'graphs': 1}]},
])
def test_invalid_sampling_configs_are_refused(change):
    with pytest.raises(ValueError):
        config(**change)


# --- seeds and generators ------------------------------------------------------------------------------------

ALL = [spec('er_directed', 8, {'p': '1/4'}), spec('er_undirected', 8, {'p': '1/3'}, 'random_orientation'),
       spec('ba', 9, {'m': 2}, 'newer_to_older'), spec('sbm_directed', 9, {'k': 3, 'p_in': '1/2', 'p_out': '1/10'}),
       spec('sbm_undirected', 9, {'k': 2, 'p_in': '1/2', 'p_out': '1/10'}, {'kind': 'mixed', 'reciprocal': '1/2'}),
       spec('rgg', 9, {'radius': '1/3'}, 'reciprocal'), spec('er_undirected', 8, {'p': '1/3'}, 'undirected')]


@pytest.mark.parametrize('sp', ALL, ids=lambda sp: f"{sp['model']}-{sp['policy']['kind']}")
def test_generation_is_a_pure_function_of_spec_and_master_seed(sp):
    enc, seed = S.generate(sp, 11)
    assert seed == pilot.derive_seed(11, pilot.canonical_json(sp))
    for _ in range(3):
        random.random()
        assert S.generate(sp, 11) == (enc, seed)  # global RNG use elsewhere changes nothing
    other = S.generate({**sp, 'replicate': 1}, 11)
    assert other[1] != seed
    assert S.generate(sp, 12)[1] != seed
    pilot.graph_key(enc)  # canonical encoding of nodes 0..n-1, no loops
    assert enc['n'] == sp['n'] and all(u != v for u, v in enc['edges'])
    assert enc['directed'] == (sp['policy']['kind'] not in ('undirected',))


def test_generation_does_not_depend_on_the_order_samples_are_drawn():
    forward = [S.generate(sp, 3) for sp in ALL]
    backward = [S.generate(sp, 3) for sp in reversed(ALL)][::-1]
    assert forward == backward


def test_model_sanity_checks_hand_computed():
    assert S.generate(spec('er_directed', 6, {'p': '0'}), 1)[0]['edges'] == []
    assert len(S.generate(spec('er_directed', 6, {'p': '1'}), 1)[0]['edges']) == 30
    assert len(S.generate(spec('er_undirected', 6, {'p': '1'}, 'undirected'), 1)[0]['edges']) == 15
    assert len(S.generate(spec('er_undirected', 6, {'p': '1'}, 'reciprocal'), 1)[0]['edges']) == 30
    assert len(S.generate(spec('ba', 10, {'m': 2}, 'undirected'), 1)[0]['edges']) == 2 * (10 - 2)
    assert len(S.generate(spec('rgg', 7, {'radius': '2'}, 'undirected'), 1)[0]['edges']) == 21  # diameter < 2
    enc, _ = S.generate(spec('sbm_undirected', 7, {'k': 2, 'p_in': '1', 'p_out': '0'}, 'undirected'), 1)
    sizes = S._sbm_sizes(7, 2)
    assert sizes == [4, 3] and len(enc['edges']) == 6 + 3
    assert all((u < 4) == (v < 4) for u, v in enc['edges'])  # no edge across the blocks
    directed, _ = S.generate(spec('sbm_directed', 6, {'k': 2, 'p_in': '1', 'p_out': '0'}), 1)
    assert directed['directed'] and len(directed['edges']) == 3 * 2 + 3 * 2


def test_ba_hubs_exist_and_growth_labels_are_older_first():
    enc, _ = S.generate(spec('ba', 30, {'m': 1}, 'newer_to_older'), 2)
    assert enc['directed'] and all(u > v for u, v in enc['edges'])  # every arc points from a newer to an older node
    degrees = nx.DiGraph([tuple(e) for e in enc['edges']]).in_degree()
    assert max(d for _, d in degrees) >= 3


# --- directed policies ---------------------------------------------------------------------------------------------

def path_graph():
    g = nx.Graph()
    g.add_edges_from([(0, 1), (1, 2), (2, 3), (3, 4)])
    return g


def arcs(policy, seed=1):
    return sorted(S.orient(path_graph(), S.normalize_policy(policy, 'ba'), random.Random(seed)).edges())


def test_policies_hand_checked_on_a_path():
    assert arcs('reciprocal') == [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)]
    assert arcs('newer_to_older') == [(1, 0), (2, 1), (3, 2), (4, 3)]
    one = arcs('random_orientation')
    assert len(one) == 4 and {frozenset(a) for a in one} == {frozenset(e) for e in path_graph().edges()}
    mixed = arcs({'kind': 'mixed', 'reciprocal': '1/2'})
    assert {frozenset(a) for a in mixed} == {frozenset(e) for e in path_graph().edges()} and 4 <= len(mixed) <= 8


def test_orientation_is_reproducible_and_seed_dependent_and_mixed_fraction_is_respected():
    assert arcs('random_orientation', 1) == arcs('random_orientation', 1)
    assert any(arcs('random_orientation', s) != arcs('random_orientation', 1) for s in range(2, 8))
    big = nx.gnp_random_graph(60, 0.3, seed=1)
    out = S.orient(big, {'kind': 'mixed', 'reciprocal': '1/4'}, random.Random(5))
    pairs = sum(1 for u, v in out.edges() if out.has_edge(v, u)) / 2
    assert out.number_of_edges() == big.number_of_edges() + pairs
    assert abs(pairs / big.number_of_edges() - 0.25) < 0.06
    with pytest.raises(ValueError):
        S.orient(big, {'kind': 'sideways'}, random.Random(1))


def test_policy_validation_and_graph6_helper():
    assert S.normalize_policy({'kind': 'mixed', 'reciprocal': '2/8'}, 'rgg') == {'kind': 'mixed', 'reciprocal': '1/4'}
    for bad in ('nope', {'kind': 'mixed'}, {'kind': 'mixed', 'reciprocal': '0'}, {'kind': 'reciprocal', 'x': 1},
                'newer_to_older'):
        with pytest.raises(ValueError):
            S.normalize_policy(bad, 'rgg')
    with pytest.raises(ValueError):
        S.normalize_policy('reciprocal', 'er_directed')
    enc, _ = S.generate(spec('er_undirected', 5, {'p': '1/2'}, 'undirected'), 2)
    assert nauty.parse_graph6(S.graph_code(enc)) == (5, tuple(map(tuple, enc['edges'])))
    with pytest.raises(ValueError):
        S.graph_code(S.generate(spec('er_directed', 5, {'p': '1/2'}), 2)[0])


# --- batches ------------------------------------------------------------------------------------------------------

def test_batch_bytes_are_canonical_validated_and_tamper_evident():
    specs = [spec('er_directed', 6, {'p': '1/4'}, replicate=i) for i in range(3)]
    data = S.build_batch(specs, 4)
    assert data == S.build_batch(specs, 4) and S.build_batch(specs, 5) != data
    batch = S.batch_payload(data)
    assert [e['spec'] for e in batch['graphs']] == specs and batch['master_seed'] == 4
    assert all(e['graph_key'] == pilot.graph_key(e['graph']) and e['seed'] == S.generate(e['spec'], 4)[1]
               for e in batch['graphs'])
    for bad in (data.replace(b'"n":6', b'"n":7', 1), data + b' ', data[:-2] + b'}}', b'{}', b'[]'):
        with pytest.raises(ValueError):
            S.batch_payload(bad)


# --- evaluation ---------------------------------------------------------------------------------------------------

def test_directed_samples_use_the_pilot_evaluator_verbatim():
    enc, seed = S.generate(spec('er_directed', 7, {'p': '1/4'}), 3)
    source = S.unit_source(spec('er_directed', 7, {'p': '1/4'}), seed, 3)
    for s in (P2, HALF, RAMP):
        got = S.evaluate_sample(enc, s, source, max_witnesses=3)
        assert got == pilot.evaluate_unit(pilot.make_unit(enc, s, source), max_witnesses=3)


def exact_oracle(enc, s):
    """Brute-force edge-addition tallies with direct Fraction OWA (no shared code with the evaluator)."""
    n = enc['n']
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(map(tuple, enc['edges']))
    before = {v: E.exact_owa(g, v, s) for v in range(n)}
    tally = {name: [0, 0] for name in pilot.DIAGNOSTICS}
    for u in range(n):
        for v in range(u + 1, n):
            if g.has_edge(u, v):
                continue
            h = g.copy()
            h.add_edge(u, v)
            after = {w: E.exact_owa(h, w, s) for w in range(n)}
            for y in (u, v):
                for z in range(n):
                    if z != y:
                        flags = E.diagnose_pair(before[y], before[z], after[y], after[z])
                        for name in pilot.DIAGNOSTICS:
                            tally[name][0 if getattr(flags, name) else 1] += 1
    return tally


@pytest.mark.parametrize('s', [P2, P1, RAMP])
def test_undirected_samples_use_edge_addition_with_both_endpoints_and_match_the_oracle(s):
    sp = spec('er_undirected', 8, {'p': '1/3'}, 'undirected')
    enc, seed = S.generate(sp, 9)
    result = S.evaluate_sample(enc, s, S.unit_source(sp, seed, 9), max_witnesses=3)
    oracle = exact_oracle(enc, s)
    for name in pilot.DIAGNOSTICS:
        assert [result['diagnostics'][name]['true'], result['diagnostics'][name]['false']] == oracle[name], name
    assert result['class'] == 'undirected_sample' and result['theorem_check']['status'] == 'not_applicable'
    assert result['graph_key'] == pilot.graph_key(enc) and result['coverage']['processed'] == 1
    assert S.evaluate_sample(enc, s, {}, max_witnesses=3) == result  # source metadata never enters a result


def test_batch_evaluation_keeps_per_graph_results_and_exact_totals():
    cfg = config()
    batch = S.batch_payload(S.build_batch(list(S.iter_batches(cfg))[0], 5))
    result = S.evaluate_batch(batch, P2, max_witnesses=3)
    assert result['graphs'] == len(result['graph_results']) == len(batch['graphs'])
    assert result['totals']['comparisons'] == sum(r['result']['counts']['comparisons'] for r in result['graph_results'])
    for name in pilot.DIAGNOSTICS:
        assert result['totals']['diagnostics'][name]['true'] == sum(
            r['result']['diagnostics'][name]['true'] for r in result['graph_results'])
    assert [r['graph_key'] for r in result['graph_results']] == [e['graph_key'] for e in batch['graphs']]
    assert json.loads(pilot.canonical_json(result)) == result and S.violation_reason(result) is None
    mixed = S.batch_payload(S.build_batch(list(S.iter_batches(cfg))[-1], 5))  # the undirected variant
    assert S.evaluate_batch(mixed, P2, max_witnesses=3)['graph_results'][0]['result']['class'] == 'undirected_sample'


def test_concave_theorem_regime_holds_on_every_directed_sample():
    cfg = S.normalize_config({'master_seed': 7, 'settings': [P1, RAMP, HALF], 'designs': [
        {'model': 'er_directed', 'n': [8, 12], 'params': {'p': ['1/10', '1/4']}, 'graphs': 4},
        {'model': 'sbm_directed', 'n': [10], 'params': {'k': [2], 'p_in': ['1/2'], 'p_out': ['1/10']}, 'graphs': 4},
        {'model': 'ba', 'n': [10], 'params': {'m': [1, 2]}, 'policies': ['newer_to_older', 'random_orientation',
                                                                       {'kind': 'mixed', 'reciprocal': '1/2'}],
         'graphs': 3}]})
    for batch_specs in S.iter_batches(cfg):
        batch = S.batch_payload(S.build_batch(batch_specs, 7))
        for s in cfg['settings']:
            assert S.evaluate_batch(batch, s, max_witnesses=3)['theorem_violations'] == 0


def test_a_theorem_violation_in_any_graph_is_reported(monkeypatch):
    real = pilot._theorem_check

    def forced(regime, diagnostics, witnesses):
        return {**real(regime, diagnostics, witnesses), 'status': 'VIOLATION', 'rank_axiom_failures': 1,
                'gain_dominance_failures': 0}
    monkeypatch.setattr(pilot, '_theorem_check', forced)
    batch = S.batch_payload(S.build_batch([spec('er_directed', 5, {'p': '1/4'}, replicate=i) for i in range(2)], 1))
    with pytest.warns(pilot.TheoremViolationWarning):
        result = S.evaluate_batch(batch, P1, max_witnesses=1)
    assert result['theorem_violations'] == 2 and 'THEOREM VIOLATION' in S.violation_reason(result)


def test_float_settings_report_unresolved_comparisons():
    batch = S.batch_payload(S.build_batch([spec('er_directed', 12, {'p': '1/4'}, replicate=i) for i in range(3)], 1))
    result = S.evaluate_batch(batch, pilot.make_setting({'family': 'power', 'p': '1/10'}, X2), max_witnesses=3)
    assert result['unresolved_total'] == sum(r['result']['counts']['comparisons_unresolved']
                                             for r in result['graph_results'])
