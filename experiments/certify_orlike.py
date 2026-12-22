"""Certify free-sign linear-expressivity separations for OR-LIKE (concave) quantifiers (task S3.5 cross-check).

Usage: python experiments/certify_orlike.py [--out research/s3-orlike-certificates.json] [--max-n 60]

Construction (analytic, see the paper): three labelled components x, m, y; component v has b_v sources, a_v of which
point at the label and b_v - a_v at one hub source that points at the label.  Then R_v(1) = a_v and R_v(t) = b_v for
t >= 2, so 2 R_m = R_x + R_y at EVERY radius, and any free-sign linear cumulative-reach score satisfies
2 L(m) = L(x) + L(y).  If the quantifier-guided score ranks m strictly above (or strictly below) both x and y, the
two preference rows sum to zero, and lambda = (1/2, 1/2) (normalized, as the checker requires) is an exact Farkas certificate of infeasibility.

This script (a) searches, per concave exact-rational setting (ramp 3/10 with harmonic and exponential discounts), the
smallest such graph by vertex count, (b) recomputes the scores with self-contained Fraction arithmetic (incoming BFS on
the explicitly built graph, direct OWA), (c) checks the certificate with the library's exact checker, and (d) also
verifies the hand-derived sqrt witness of the paper with rational enclosures of the square roots (strict gaps).
"""
import argparse
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from certify_reversals import discount, incoming_distances, quantifier, score  # noqa: E402
from fuzzy_closeness.certificates import check_alternative  # noqa: E402


def build(labels):
    """labels: [(a, b)] for x, m, y.  Returns (n, arcs, label vertex ids)."""
    arcs, ids, nxt = [], [], 0
    for a, b in labels:
        label = nxt
        srcs = list(range(nxt + 1, nxt + 1 + b))
        nxt += 1 + b
        for i, s in enumerate(srcs):
            arcs.append((s, label) if i < a else (s, srcs[0]))
        ids.append(label)
    return nxt, arcs, ids


def reach_row(n, arcs, v):
    dist = incoming_distances(n, arcs, v)
    top = max((d for u, d in dist.items() if u != v), default=0)
    return [sum(1 for u, d in dist.items() if u != v and d <= t) for t in range(1, max(top, 2) + 1)]


def evaluate(labels, qspec, dspec):
    n, arcs, (x, m, y) = build(labels)
    q, g = quantifier(qspec), discount(dspec)
    sc = {k: score(n, arcs, v, q, g) for k, v in (('x', x), ('m', m), ('y', y))}
    rows = {k: reach_row(n, arcs, v) for k, v in (('x', x), ('m', m), ('y', y))}
    width = max(map(len, rows.values()))
    rows = {k: r + [r[-1]] * (width - len(r)) for k, r in rows.items()}
    above = sc['m'] > sc['x'] and sc['m'] > sc['y']
    below = sc['m'] < sc['x'] and sc['m'] < sc['y']
    if not (above or below):
        return None
    sign = 1 if above else -1
    pref = [[sign * (rows['m'][t] - rows[k][t]) for t in range(width)] for k in ('x', 'y')]
    assert all(a + b == 0 for a, b in zip(*pref)) or [sum(c) for c in zip(*pref)] == [0] * width
    cert_ok = check_alternative(pref, (Fraction(1, 2), Fraction(1, 2)), 'free')
    return {'n': n, 'arcs': arcs, 'labels': {'x': x, 'm': m, 'y': y}, 'ab': labels,
            'scores': {k: str(v) for k, v in sc.items()}, 'm_position': 'above both' if above else 'below both',
            'rows_R': rows, 'preference_rows': pref, 'lambda': ['1/2', '1/2'], 'free_sign_alternative_checked': bool(cert_ok)}


def smallest(qspec, dspec, max_n):
    for n_total in range(8, max_n + 1):
        big_n = n_total - 1
        total_b = big_n - 2
        for bx in range(1, total_b):
            for bm in range(1, total_b - bx):
                by = total_b - bx - bm
                if by < 1 or 2 * bm != bx + by:
                    continue
                for ax in range(1, bx + 1):
                    for ay in range(1, by + 1):
                        if (ax + ay) % 2:
                            continue
                        am = (ax + ay) // 2
                        if not 1 <= am <= bm:
                            continue
                        res = evaluate([(ax, bx), (am, bm), (ay, by)], qspec, dspec)
                        if res:
                            return res
    return None


def sqrt_bounds(q, digits=40):
    scale = 10 ** digits
    lo = Fraction(isqrt(q.numerator * scale * scale // q.denominator), scale)
    return lo, lo + Fraction(1, scale)


def sqrt_witness():
    """Hand-derived witness: (a,b) = (3,6), (2,8), (1,10); harmonic score = (sqrt(a/N)+sqrt(b/N))/2, N=26."""
    labels = [(3, 6), (2, 8), (1, 10)]
    n, arcs, ids = build(labels)
    big_n = n - 1
    out = {'n': n, 'N': big_n, 'arcs': len(arcs), 'labels': dict(zip('xmy', ids))}
    rows = {k: reach_row(n, arcs, v) for k, v in zip('xmy', ids)}
    out['rows_R'] = rows
    enc = {}
    for k, (a, b) in zip('xmy', labels):
        enc[k] = [sum(c) for c in zip(sqrt_bounds(Fraction(a, big_n)), sqrt_bounds(Fraction(b, big_n)))]
    out['harmonic_score_x2_enclosures'] = {k: [str(v[0]), str(v[1])] for k, v in enc.items()}
    out['m_strictly_above_both'] = bool(enc['m'][0] > enc['x'][1] and enc['m'][0] > enc['y'][1])
    pref = [[rows['m'][t] - rows[k][t] for t in range(len(rows['m']))] for k in 'xy']
    out['free_sign_alternative_checked'] = bool(check_alternative(pref, (Fraction(1, 2), Fraction(1, 2)), 'free'))
    return out


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default='research/s3-orlike-certificates.json')
    ap.add_argument('--max-n', type=int, default=60)
    args = ap.parse_args(argv)
    result = {'ramp': [], 'sqrt': sqrt_witness()}
    for dspec in ({'family': 'harmonic'}, {'family': 'exponential', 'delta': '1/4'},
                  {'family': 'exponential', 'delta': '1/2'}, {'family': 'exponential', 'delta': '3/4'}):
        qspec = {'family': 'ramp', 'threshold': '3/10'}
        res = smallest(qspec, dspec, args.max_n)
        result['ramp'].append({'quantifier': qspec, 'discount': dspec, 'witness': res})
        print('ramp 3/10', dspec, 'n=%s' % (res and res['n']), res and res['scores'])
    print('sqrt witness:', result['sqrt']['n'], 'vertices; m strictly above both:', result['sqrt']['m_strictly_above_both'],
          'certificate checked:', result['sqrt']['free_sign_alternative_checked'])
    ok = all(r['witness'] and r['witness']['free_sign_alternative_checked'] for r in result['ramp']) \
        and result['sqrt']['m_strictly_above_both'] and result['sqrt']['free_sign_alternative_checked']
    Path(args.out).write_text(json.dumps(result, indent=1, sort_keys=True) + '\n')
    if not ok:
        sys.exit(1)


if __name__ == '__main__':
    main()
