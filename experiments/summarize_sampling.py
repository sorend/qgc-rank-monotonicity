"""Summarize a validated, complete `sampling` run (S4) from its committed result artifacts only.

Usage: python experiments/summarize_sampling.py RUN_DIR [--out summary.json] [--bootstrap N]

Refuses a run that is not complete and validated (validation.json passed, progress.json state == complete). Reads
manifest.json, validation.json, progress.json and artifacts/*.result.json; never opens state.sqlite and never
writes inside the run directory.

Unit of replication: the *graph*. Every graph-setting row of every unit is one observation, deduplicated on
(graph_key, setting_id) (a repeated labelled graph is counted once; the surviving row is the first in the order
(setting, model, params, policy, n, replicate); duplicates are reported, split into within-design-cell and
across-cell). Aggregation levels, all per setting:

  cells                   model x params x policy x n        (the design cell, usually 12 graphs)
  by_model_policy_n       model x policy x n                 (parameters pooled)
  by_evaluator_n          evaluator x n                      (evaluator: `arc` = single-arc additions to a digraph,
                                                              `edge` = undirected edge additions, policy `undirected`)
  by_evaluator            evaluator                          (all orders pooled)

Statistic 1 (primary): the fraction of graphs with at least one certified failure of each diagnostic (reversal,
strict-lead-to-tie, rank-axiom failure, strict-rank failure, gain-dominance failure), with the exact
Clopper-Pearson 95% interval and the Wilson 95% interval of the binomial proportion over graphs (graphs are
independent draws). `graphs_with_unresolved` counts graphs with an unresolved comparison for that diagnostic; the
fraction with a certified failure is a lower bound on the fraction that fails.
Statistic 2: the comparison-level rate (failure comparisons / comparisons, pooled ratio of sums) of reversal,
rank-axiom failure and gain-dominance failure with a percentile bootstrap 95% interval that resamples *graphs*
(not comparisons) with replacement (default 1000 resamples, seeded from the cell label, numpy if importable; computed only when the
numerator is non-zero, otherwise the interval is [0, 0] with `bootstrap: null`).

Theorem regime: graphs whose unit has `theorem_check.applies` (directed single-arc additions, concave Q, convex g).
Any rank-axiom or gain-dominance failure there is reported at the top as an anomaly. Unresolved comparisons are
counted, never treated as failures.
"""
import argparse
import hashlib
import itertools
import random
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import summary_common as sc  # noqa: E402

try:  # numpy ships with scikit-learn; the pure-Python fallback gives the same kind of interval, different draws
    import numpy as np
except ImportError:  # pragma: no cover
    np = None

FAIL = sc.FAILURE_DIAGS
BOOT = {'reversal': 0, 'rank_axiom_failure': 1, 'gain_dominance_failure': 2}


def policy_label(policy):
    return f'mixed:{policy["reciprocal"]}' if policy['kind'] == 'mixed' else policy['kind']


def params_label(params):
    return ','.join(f'{k}={v}' for k, v in sorted(params.items()))


def expected_rows(cfg):
    total = 0
    for design in cfg['designs']:
        grid = list(itertools.product(*[design['params'][k] for k in sorted(design['params'])])) or [()]
        pols = design.get('policies') or ['native']
        total += len(design['n']) * len(grid) * len(pols) * design['graphs'] * len(cfg['settings'])
    return total


def compact(res):
    """Keep only what the aggregates need; the result dicts (with witnesses) are dropped immediately."""
    d = res['diagnostics']
    return (res['counts']['comparisons'], res['counts']['comparisons_unresolved'], res['arithmetic'],
            bool(res['theorem_check']['applies']), bool(res['theorem_violation']),
            tuple((d[k]['true'], d[k]['unresolved']) for k in FAIL))


class Cell:
    def __init__(self):
        self.graphs = self.comparisons = self.unresolved = self.graphs_unresolved = self.regime = 0
        self.with_true = [0] * len(FAIL)
        self.with_unres = [0] * len(FAIL)
        self.tally = [0] * len(FAIL)
        self.tally_unres = [0] * len(FAIL)
        self.rows = []
        self.arith = set()

    def add(self, row):
        comps, unres, arith, applies, _, diag = row
        self.graphs += 1
        self.comparisons += comps
        self.unresolved += unres
        self.graphs_unresolved += bool(unres)
        self.regime += applies
        self.arith.add(arith)
        for i, (t, u) in enumerate(diag):
            self.with_true[i] += t > 0
            self.with_unres[i] += u > 0
            self.tally[i] += t
            self.tally_unres[i] += u
        self.rows.append((comps, diag[0][0], diag[2][0], diag[4][0]))  # reversal, rank-axiom, gain-dominance


def bootstrap(rows, col, label, reps):
    seed = int.from_bytes(hashlib.sha256(f'{label}|{col}'.encode()).digest()[:8], 'big')
    if np is not None:
        arr = np.asarray(rows, dtype=np.int64)
        idx = np.random.default_rng(seed).integers(0, len(rows), size=(reps, len(rows)))
        den = arr[idx, 0].sum(axis=1)
        num = arr[idx, col + 1].sum(axis=1)
        rates = np.sort(np.where(den > 0, num / np.maximum(den, 1), 0.0))
        return [float(rates[int(0.025 * (reps - 1))]), float(rates[int(round(0.975 * (reps - 1)))])]
    rng = random.Random(seed)
    rates = []
    for _ in range(reps):
        picks = rng.choices(rows, k=len(rows))
        den = sum(p[0] for p in picks)
        rates.append(sum(p[col + 1] for p in picks) / den if den else 0.0)
    rates.sort()
    return [rates[int(0.025 * (reps - 1))], rates[int(round(0.975 * (reps - 1)))]]


def render(cell, label, reps):
    out = {'graphs': cell.graphs, 'comparisons': cell.comparisons, 'arithmetic': sorted(cell.arith),
           'graphs_in_theorem_regime': cell.regime, 'unresolved_comparisons': cell.unresolved,
           'unresolved_comparison_fraction': sc.ratio(cell.unresolved, cell.comparisons),
           'graphs_with_unresolved': cell.graphs_unresolved,
           'graphs_with_unresolved_fraction': sc.ratio(cell.graphs_unresolved, cell.graphs), 'diagnostics': {}}
    for i, d in enumerate(FAIL):
        k = cell.with_true[i]
        row = {'graphs_with': k, 'graph_fraction': sc.ratio(k, cell.graphs),
               'clopper_pearson95': sc.clopper_pearson(k, cell.graphs), 'wilson95': sc.wilson(k, cell.graphs),
               'graphs_with_unresolved': cell.with_unres[i], 'failure_comparisons': cell.tally[i],
               'unresolved_comparisons': cell.tally_unres[i], 'comparison_rate': sc.ratio(cell.tally[i], cell.comparisons)}
        if d in BOOT:
            if not cell.tally[i]:
                row['comparison_rate_bootstrap95'], row['bootstrap'] = [0.0, 0.0], None
            elif reps and cell.graphs > 1:
                row['comparison_rate_bootstrap95'] = bootstrap(cell.rows, BOOT[d], label, reps)
                row['bootstrap'] = {'resamples': reps, 'unit': 'graph', 'method': 'percentile'}
            else:
                row['comparison_rate_bootstrap95'], row['bootstrap'] = None, None
        out['diagnostics'][d] = row
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('run_dir')
    ap.add_argument('--out')
    ap.add_argument('--bootstrap', type=int, default=1000, help='graph-level bootstrap resamples (0 disables)')
    args = ap.parse_args(argv)
    docs = sc.require_complete(args.run_dir, 'sampling')
    cfg = docs['manifest']['config']
    planned = docs['validation']['coverage']['planned_total']
    rows, units, violations = [], 0, []
    for key, r in sc.iter_results(docs['run_dir'], planned):
        units += 1
        if r['theorem_violations']:
            violations.append({'unit': key, 'setting_id': r['setting_id'], 'count': r['theorem_violations']})
        for g in r['graph_results']:
            sp = g['spec']
            rows.append(((r['setting_id'], sp['model'], params_label(sp['params']), policy_label(sp['policy']),
                          sp['n'], sp['replicate']), g['graph_key'], compact(g['result'])))
    exp_rows = expected_rows(cfg)
    anomalies = []
    if len(rows) != exp_rows:
        anomalies.append(f'{len(rows)} graph-setting rows read but the configured designs imply {exp_rows}')
    read = len(rows)
    rows.sort(key=lambda t: t[0])
    seen, dup_within, dup_across, first_dups = {}, 0, 0, []
    levels = [defaultdict(Cell) for _ in range(4)]
    cells, by_mpn, by_en, by_e = levels
    regime = defaultdict(int)
    arith = defaultdict(set)
    for (sid, model, params, policy, n, rep), gkey, row in rows:
        cell_id = (model, params, policy, n)
        prev = seen.get((gkey, sid))
        if prev is not None:
            if prev == cell_id:
                dup_within += 1
            else:
                dup_across += 1
            if len(first_dups) < 10:
                first_dups.append({'graph_key': gkey, 'setting_id': sid, 'first': list(prev),
                                   'duplicate': [model, params, policy, n, rep]})
            continue
        seen[(gkey, sid)] = cell_id
        evaluator = 'edge' if policy == 'undirected' else 'arc'
        comps, unres, ar, applies, violation, diag = row
        arith[sid].add(ar)
        if violation:
            anomalies.append(f'THEOREM VIOLATION graph {gkey} setting {sid}')
        if applies:
            regime['graphs'] += 1
            regime[evaluator + '_graphs'] += 1
            regime['comparisons'] += comps
            regime['unresolved_comparisons'] += unres
            regime['reversals'] += diag[0][0]
            regime['rank_axiom_failures'] += diag[2][0]
            regime['gain_dominance_failures'] += diag[4][0]
            regime['graphs_with_failure'] += bool(diag[2][0] or diag[4][0])
        cells[(model, params, policy, n, sid)].add(row)
        by_mpn[(model, policy, n, sid)].add(row)
        by_en[(evaluator, n, sid)].add(row)
        by_e[(evaluator, sid)].add(row)
    if regime['rank_axiom_failures'] or regime['gain_dominance_failures']:
        anomalies.append('RANK-AXIOM OR GAIN-DOMINANCE FAILURE INSIDE THE THEOREM REGIME')
    if violations:
        anomalies.append(f'{len(violations)} units flagged theorem violations by the adapter')
    notes = []
    if regime['unresolved_comparisons']:
        notes.append(f'{regime["unresolved_comparisons"]} comparisons inside the theorem regime are unresolved '
                     '(fractional powers, float tolerance); they are not failures')

    reps = args.bootstrap

    def sk(k):
        return k[:-1] + (sc.setting_sort_key(k[-1]),)

    def dump(level, fields):
        res = []
        for key in sorted(level, key=sk):
            entry = render(level[key], '|'.join(map(str, key)), reps)
            entry.update(dict(zip(fields, key)))
            entry['setting'] = key[-1]
            res.append(entry)
        return res

    out = {
        'summary_version': 'fcg-s4-sampling-summary-1',
        'run': sc.run_info(docs, {'graph_setting_rows_read': read, 'master_seed': cfg['master_seed'],
                                  'settings_configured': len(cfg['settings']), 'planned_units': planned,
                                  'expected_graph_setting_rows': exp_rows}),
        'dedup': {'rule': '(graph_key, setting_id); survivor = first row in the order (setting, model, params, '
                          'policy, n, replicate)',
                  'rows_read': read, 'unique_rows': len(seen), 'duplicates_skipped': dup_within + dup_across,
                  'duplicates_within_design_cell': dup_within, 'duplicates_across_cells': dup_across,
                  'first_duplicates': first_dups},
        'method': {'unit_of_replication': 'graph',
                   'primary': 'fraction of graphs with >= 1 certified failure; Clopper-Pearson 95% (exact) and '
                              'Wilson 95% intervals of the binomial proportion over graphs',
                   'secondary': f'pooled comparison-level rate with a graph-level percentile bootstrap 95% '
                                f'({reps} resamples), only when the numerator is non-zero',
                   'evaluator': 'arc = single-arc additions on a digraph (theorem regime applies to concave Q with '
                                'convex g); edge = undirected edge additions (directed theorem not applied)'},
        'theorem_regime': dict(regime, definition='directed samples (evaluator arc), concave Q, convex g',
                               violation_units=violations),
        'designs': cfg['designs'],
        'settings': [dict(sc.parse_setting(s), arithmetic=sorted(arith[s]))
                     for s in sorted(arith, key=sc.setting_sort_key)],
        'cells': dump(cells, ('model', 'params', 'policy', 'n')),
        'by_model_policy_n': dump(by_mpn, ('model', 'policy', 'n')),
        'by_evaluator_n': dump(by_en, ('evaluator', 'n')),
        'by_evaluator': dump(by_e, ('evaluator',)),
        'notes': notes,
        'anomalies': sorted(set(anomalies)),
    }
    text = sc.write_json(sc.round_floats(out, 9), args.out,
                        compact=('cells', 'by_model_policy_n', 'by_evaluator_n', 'by_evaluator'))
    if args.out:
        print(f'wrote {args.out} ({docs["run_id"]}, {units} units, {len(seen)} unique graph-setting rows, '
              f'{len(out["anomalies"])} anomalies)')
    else:
        print(text)
    for a in out['anomalies']:
        print('ANOMALY:', a, file=sys.stderr)


if __name__ == '__main__':
    main()
