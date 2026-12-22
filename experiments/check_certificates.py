#!/usr/bin/env python3
"""Re-check every exact certificate behind the paper and print the counts of its Table 1.

Usage: python experiments/check_certificates.py

Reads research/s3-reversal-certificates.json (22 rank reversals) and research/s3-orlike-certificates.json
(midpoint separations) and recomputes them from the stored graphs:

* each reversal with the self-contained Fraction arithmetic of experiments/certify_reversals.py (incoming BFS,
  descending-sort OWA): the four exact scores must equal the stored ones, C(y) >= C(z) before and C'(z) > C'(y)
  after adding the arc, and the strict-lead / tie-start label must match;
* each or-like ramp witness with experiments/certify_orlike.py, including its exact Farkas certificate;
* the square-root witness of Theorem 7 with rational enclosures of the square roots.

Exits 1 if anything disagrees. Writes nothing.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'experiments'))
import certify_orlike  # noqa: E402
import certify_reversals  # noqa: E402


def check_reversals(bundle):
    errors = []
    counts = {'total': 0, 'strict_lead': 0, 'tie_start': 0, 'power': 0, 'power_target_improves': 0,
              'most': 0, 'most_target_unchanged': 0}
    if bundle['not_certified']:
        errors.append(f"{len(bundle['not_certified'])} entries are marked not certified")
    for e in bundle['certified']:
        label = f"{e['setting_id']} {e['kind']} n={e['graph']['n']}"
        cert = certify_reversals.certify(e['graph'], e['arc'], e['gainer'], e['competitor'], e['setting'])
        if cert != e['certificate']:
            errors.append(f'{label}: recomputed certificate differs from the stored one')
        if not cert['reversal']:
            errors.append(f'{label}: not a reversal')
        if cert['strict_lead_before'] != (e['kind'] == 'strict-lead'):
            errors.append(f'{label}: strict-lead label does not match the scores')
        s = {k: Fraction(v) for k, v in cert['scores'].items()}
        counts['total'] += 1
        counts['strict_lead' if s['y_before'] > s['z_before'] else 'tie_start'] += 1
        if e['setting']['quantifier']['family'] == 'power':
            counts['power'] += 1
            counts['power_target_improves'] += s['y_after'] > s['y_before']
        else:
            counts['most'] += 1
            counts['most_target_unchanged'] += s['y_after'] == s['y_before']
        print(f"{label}: C(y) {cert['scores']['y_before']} -> {cert['scores']['y_after']}, "
              f"C(z) {cert['scores']['z_before']} -> {cert['scores']['z_after']}  ok")
    return counts, errors


def check_orlike(bundle):
    errors = []
    for item in bundle['ramp']:
        w = item['witness']
        fresh = certify_orlike.evaluate([tuple(p) for p in w['ab']], item['quantifier'], item['discount'])
        if fresh['scores'] != w['scores'] or not fresh['free_sign_alternative_checked']:
            errors.append(f"ramp witness {w['ab']} under {item['discount']}: does not recompute")
    s = certify_orlike.sqrt_witness()
    if not (s['m_strictly_above_both'] and s['free_sign_alternative_checked']
            and s['harmonic_score_x2_enclosures'] == bundle['sqrt']['harmonic_score_x2_enclosures']):
        errors.append('square-root witness does not recompute')
    print(f"or-like: {len(bundle['ramp'])} ramp witnesses and the 27-vertex square-root witness  ok")
    return errors


def main():
    reversals = json.loads((ROOT / 'research/s3-reversal-certificates.json').read_text())
    orlike = json.loads((ROOT / 'research/s3-orlike-certificates.json').read_text())
    counts, errors = check_reversals(reversals)
    errors += check_orlike(orlike)
    print('Table 1 counts:', json.dumps(counts))
    if errors:
        print('\n'.join(errors), file=sys.stderr)
        sys.exit(1)
    print('all certificates verified')


if __name__ == '__main__':
    main()
