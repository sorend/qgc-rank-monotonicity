"""S3.4: the committed reversal witnesses are re-derived by independent exact arithmetic and by the library scorers."""
import importlib.util
import json
from fractions import Fraction
from pathlib import Path

import pytest

from fuzzy_closeness import pilot
from fuzzy_closeness.scores import (
    exponential_discount, harmonic_discount, incoming_profile, most_quantifier, owa_score, power_quantifier,
    reach_score,
)

ROOT = Path(__file__).resolve().parents[1]
BUNDLE = json.loads((ROOT / 'research/s3-reversal-certificates.json').read_text())
SPEC = importlib.util.spec_from_file_location('certify_reversals', ROOT / 'experiments/certify_reversals.py')
CERT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CERT)
ENTRIES = BUNDLE['certified']


def library_functions(setting):
    q = setting['quantifier']
    quant = most_quantifier if q['family'] == 'most' else power_quantifier(float(q['p']))
    d = setting['discount']
    disc = harmonic_discount if d['family'] == 'harmonic' else exponential_discount(float(Fraction(d['delta'])))
    return quant, disc


@pytest.mark.parametrize('entry', ENTRIES, ids=lambda e: f"{e['setting_id']}-{e['kind']}")
def test_witness_is_an_exact_reversal_and_agrees_with_both_library_scorers(entry):
    graph = entry['graph']
    assert pilot.graph_key(graph) == entry['graph_key']
    cert = CERT.certify(graph, entry['arc'], entry['gainer'], entry['competitor'], entry['setting'])
    assert cert == entry['certificate'] and cert['reversal']
    assert cert['strict_lead_before'] == (entry['kind'] == 'strict-lead')
    quant, disc = library_functions(entry['setting'])
    x, y = entry['arc']
    z = entry['competitor']
    before, after = pilot.decode_graph(graph), pilot.decode_graph(graph)
    after.add_edge(x, y)
    for g, node, key in ((before, y, 'y_before'), (before, z, 'z_before'), (after, y, 'y_after'), (after, z, 'z_after')):
        exact = float(Fraction(cert['scores'][key]))
        assert owa_score(g, node, quant, disc) == pytest.approx(exact, abs=1e-12)
        assert reach_score(incoming_profile(g, node), quant, disc) == pytest.approx(exact, abs=1e-12)


def test_bundle_covers_r2_r4_and_most_and_has_no_uncertified_entries():
    assert BUNDLE['not_certified'] == []
    families = {(e['setting']['quantifier']['family'], e['setting']['quantifier'].get('p')) for e in ENTRIES}
    assert {('power', '2'), ('power', '4'), ('most', None)} <= families
    assert all(isinstance(e['graph']['n'], int) and e['graph']['directed'] for e in ENTRIES)


ORLIKE = json.loads((ROOT / 'research/s3-orlike-certificates.json').read_text())
ORSPEC = importlib.util.spec_from_file_location('certify_orlike', ROOT / 'experiments/certify_orlike.py')
ORMOD = importlib.util.module_from_spec(ORSPEC)
ORSPEC.loader.exec_module(ORMOD)


def test_orlike_ramp_witnesses_are_exact_midpoint_separations_matching_the_library_scorers():
    from fuzzy_closeness.scores import ramp_quantifier
    from fuzzy_closeness.certificates import check_alternative
    import networkx as nx
    assert len(ORLIKE['ramp']) == 4
    for item in ORLIKE['ramp']:
        w = item['witness']
        fresh = ORMOD.evaluate([tuple(p) for p in w['ab']], item['quantifier'], item['discount'])
        assert fresh['scores'] == w['scores'] and fresh['free_sign_alternative_checked']
        n, arcs, (x, m, y) = ORMOD.build([tuple(p) for p in w['ab']])
        assert n == w['n'] and [list(a) for a in arcs] == [list(a) for a in w['arcs']]
        rows = w['rows_R']
        assert [2 * a for a in rows['m']] == [b + c for b, c in zip(rows['x'], rows['y'])]
        graph = nx.DiGraph()
        graph.add_nodes_from(range(n))
        graph.add_edges_from(arcs)
        d = item['discount']
        disc = harmonic_discount if d['family'] == 'harmonic' else exponential_discount(float(Fraction(d['delta'])))
        quant = ramp_quantifier(0.3)
        got = {k: owa_score(graph, v, quant, disc) for k, v in (('x', x), ('m', m), ('y', y))}
        exact = {k: float(Fraction(v)) for k, v in w['scores'].items()}
        for k in 'xmy':
            assert got[k] == pytest.approx(exact[k], abs=1e-12)
        assert got['m'] > max(got['x'], got['y']) + 1e-6
        pref = [[a - b for a, b in zip(rows['m'], rows[k])] for k in ('x', 'y')]
        assert check_alternative(pref, (Fraction(1, 2), Fraction(1, 2)), 'free')


def test_orlike_sqrt_witness_enclosures_separate_strictly_and_the_certificate_holds():
    s = ORLIKE['sqrt']
    assert s['n'] == 27 and s['N'] == 26 and s['m_strictly_above_both'] and s['free_sign_alternative_checked']
    again = ORMOD.sqrt_witness()
    assert again['m_strictly_above_both'] and again['free_sign_alternative_checked']
    assert again['harmonic_score_x2_enclosures'] == s['harmonic_score_x2_enclosures']
