"""Summarize a validated `pilot` run from its committed result artifacts only.

Usage: python experiments/summarize_pilot.py RUN_DIR [--out summary.json]

Refuses a run whose validation.json is not passed/complete. Units sharing (graph_key, setting_id) are deduplicated
(the plan repeats two labelled graphs; see PilotAdapter docs), and the number of duplicates is reported.
"""
import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

DIAGS = ('reversal', 'rank_axiom_failure', 'strict_rank_failure', 'strict_lead_to_tie', 'gain_dominance_failure',
         'strict_score_improvement')


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('run_dir')
    ap.add_argument('--out')
    args = ap.parse_args(argv)
    run = Path(args.run_dir)
    report = json.loads((run / 'validation.json').read_text())
    manifest_state = json.loads((run / 'progress.json').read_text()).get('state')
    if not report.get('passed') or manifest_state != 'complete':
        sys.exit(f'run is not validated and complete (passed={report.get("passed")}, state={manifest_state})')
    seen, dup = set(), 0
    per = defaultdict(lambda: defaultdict(int))
    witnesses = defaultdict(list)
    by_n = defaultdict(lambda: defaultdict(int))
    for path in sorted((run / 'artifacts').glob('*.result.json')):
        r = json.loads(path.read_text())
        k = (r['graph_key'], r['setting_id'])
        if k in seen:
            dup += 1
            continue
        seen.add(k)
        s = per[r['setting_id']]
        s['units'] += 1
        s['theorem_applies_units'] += bool(r['theorem_check']['applies'])
        s['theorem_violations'] += bool(r['theorem_violation'])
        for key in ('comparisons', 'comparisons_fully_resolved', 'comparisons_unresolved', 'rank_eligible'):
            s[key] += r['counts'][key]
        for d in DIAGS:
            s[d] += r['diagnostics'][d]['true']
            s[d + '_unresolved'] += r['diagnostics'][d]['unresolved']
        if r['diagnostics']['rank_axiom_failure']['true'] or r['diagnostics']['reversal']['true']:
            by_n[r['setting_id']][r['n']] += 1
            if len(witnesses[r['setting_id']]) < 3:
                witnesses[r['setting_id']].append({'n': r['n'], 'graph_key': r['graph_key'],
                                                   'witness': r['witnesses'].get('reversal')[:1]})
    out = {'run_id': report['run_id'], 'unique_units': len(seen), 'duplicate_units_skipped': dup,
           'per_setting': {k: dict(v) for k, v in sorted(per.items())},
           'units_with_reversal_or_rank_failure_by_n': {k: dict(v) for k, v in sorted(by_n.items())},
           'example_witnesses': dict(witnesses)}
    text = json.dumps(out, indent=1, sort_keys=True)
    if args.out:
        Path(args.out).write_text(text + '\n')
    print(text)


if __name__ == '__main__':
    main()
