"""Independently certify directed rank-reversal witnesses found by a `pilot` run (task S3.4).

Usage: python experiments/certify_reversals.py RUN_DIR [--out research/s3-reversal-certificates.json]
                                              [--settings SUBSTR ...]

For each exact-rational setting that has a reversal in the run, the smallest stored witness (fewest nodes, then
graph_key; the pilot stores at most 10 witnesses per unit, so this is the smallest found, not a proven minimum), separately for
strict-lead (C(y) > C(z) before) and tie-start (C(y) = C(z) before) is re-derived with self-contained Fraction arithmetic that shares no code with
`fuzzy_closeness`: incoming BFS, the direct OWA score (sort all N memberships descending, weights
Q(i/N)-Q((i-1)/N)), and the strict-reversal test C(y) >= C(z) before and C'(z) > C'(y) after adding x->y.
Float-tolerance settings are never certified here.
"""
import argparse
import json
import sys
from collections import deque
from fractions import Fraction
from pathlib import Path


def frac(text):
    return Fraction(text)


def quantifier(spec):
    fam = spec['family']
    if fam == 'power':
        p = frac(spec['p'])
        if p.denominator != 1:
            raise ValueError('only integer powers are exact')
        return lambda r: r ** int(p)
    if fam == 'most':
        a, b = frac(spec['a']), frac(spec['b'])
        return lambda r: Fraction(0) if r <= a else Fraction(1) if r >= b else (r - a) / (b - a)
    if fam == 'ramp':
        th = frac(spec['threshold'])
        return lambda r: min(r / th, Fraction(1))
    raise ValueError(f'unsupported quantifier family {fam}')


def discount(spec):
    if spec['family'] == 'harmonic':
        return lambda t: Fraction(1, t)
    if spec['family'] == 'exponential':
        d = frac(spec['delta'])
        return lambda t: d ** t
    raise ValueError(spec['family'])


def incoming_distances(n, arcs, v):
    radj = [[] for _ in range(n)]
    for a, b in arcs:
        radj[b].append(a)
    dist = {v: 0}
    queue = deque([v])
    while queue:
        u = queue.popleft()
        for w in radj[u]:
            if w not in dist:
                dist[w] = dist[u] + 1
                queue.append(w)
    return dist


def score(n, arcs, v, q, g):
    """Direct OWA: memberships of the N=n-1 other nodes, sorted descending, weights from Q on the k/N grid."""
    dist = incoming_distances(n, arcs, v)
    big_n = n - 1
    memberships = sorted((g(dist[u]) if u in dist else Fraction(0) for u in range(n) if u != v), reverse=True)
    return sum((q(Fraction(i, big_n)) - q(Fraction(i - 1, big_n))) * m for i, m in enumerate(memberships, 1))


def certify(graph, arc, y, z, setting):
    n = graph['n']
    arcs = [tuple(e) for e in graph['edges']]
    x, head = arc
    assert graph['directed'] and head == y and z != y and x != y
    assert (x, y) not in arcs and 0 <= x < n and 0 <= y < n and 0 <= z < n
    q, g = quantifier(setting['quantifier']), discount(setting['discount'])
    after = arcs + [(x, y)]
    s = {'y_before': score(n, arcs, y, q, g), 'z_before': score(n, arcs, z, q, g),
         'y_after': score(n, after, y, q, g), 'z_after': score(n, after, z, q, g)}
    return {'scores': {k: str(v) for k, v in s.items()},
            'reversal': bool(s['y_before'] >= s['z_before'] and s['z_after'] > s['y_after']),
            'strict_lead_before': bool(s['y_before'] > s['z_before']),
            'y_improves': bool(s['y_after'] > s['y_before'])}


def setting_spec(setting_id):
    """Parse ids like 'Q=power:2;g=exp:3/4' and 'Q=most:3/10:4/5;g=harmonic'."""
    qpart, gpart = setting_id.split(';')
    qf = qpart[2:].split(':')
    gf = gpart[2:].split(':')
    if qf[0] == 'power':
        quant = {'family': 'power', 'p': qf[1]}
    elif qf[0] == 'most':
        quant = {'family': 'most', 'a': qf[1], 'b': qf[2]}
    else:
        return None
    disc = {'family': 'harmonic'} if gf[0] == 'harmonic' else {'family': 'exponential', 'delta': gf[1]}
    return {'quantifier': quant, 'discount': disc}


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('run_dir')
    ap.add_argument('--out', default='research/s3-reversal-certificates.json')
    ap.add_argument('--settings', nargs='*', default=['Q=power:2;', 'Q=power:4;', 'Q=most'])
    args = ap.parse_args(argv)
    run = Path(args.run_dir)
    if not json.loads((run / 'validation.json').read_text()).get('passed'):
        sys.exit('run is not validated')
    best = {}
    for path in sorted((run / 'artifacts').glob('*.result.json')):
        r = json.loads(path.read_text())
        sid = r['setting_id']
        if r['arithmetic'] != 'exact-rational' or not any(sid.startswith(p) for p in args.settings):
            continue
        for w in r['witnesses']['reversal']:
            sc = {k: Fraction(v) for k, v in w['scores'].items()}
            kind = 'strict-lead' if sc['y_before'] > sc['z_before'] else 'tie-start'
            cand = (r['n'], r['graph_key'], w['arc'], w['competitor'])
            if (sid, kind) not in best or cand < best[(sid, kind)][0]:
                best[(sid, kind)] = (cand, r, w)
    bundle, failures = [], []
    for (sid, kind), (_, r, w) in sorted(best.items()):
        graph = json.loads((run / 'inputs' / f'{r["graph_key"]}.json').read_text())
        spec = setting_spec(sid)
        cert = certify(graph, w['arc'], w['arc'][1], w['competitor'], spec)
        agrees = cert['scores'] == {k: w['scores'][k] for k in cert['scores']}
        entry = {'setting_id': sid, 'kind': kind, 'setting': spec, 'graph_key': r['graph_key'], 'graph': graph,
                 'arc': w['arc'], 'gainer': w['arc'][1], 'competitor': w['competitor'], 'certificate': cert,
                 'agrees_with_pilot_scores': agrees}
        (bundle if cert['reversal'] and agrees and cert['strict_lead_before'] == (kind == 'strict-lead')
         else failures).append(entry)
    out = {'run_id': run.name, 'certified': bundle, 'not_certified': failures}
    Path(args.out).write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')
    for e in bundle + failures:
        print(e['setting_id'], e['kind'], 'n=%d' % e['graph']['n'], 'REVERSAL' if e in bundle else 'FAILED', e['certificate']['scores'])
    if failures:
        sys.exit(1)


if __name__ == '__main__':
    main()
