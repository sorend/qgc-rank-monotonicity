"""Summarize a validated, complete `enumeration` run (S4) from its committed result artifacts only.

Usage: python experiments/summarize_enumeration.py RUN_DIR [--out summary.json]

Refuses a run that is not complete and validated (validation.json passed, progress.json state == complete). Reads
manifest.json, validation.json, progress.json and artifacts/*.result.json; never opens state.sqlite and never
writes inside the run directory.

`rank` runs: per setting and per order n, graphs, absent pairs, gainer events, comparisons and the
true/false/unresolved count of every diagnostic (reversal, strict-lead-to-tie, their union the rank-axiom failure,
strict-rank failure, gain-dominance failure, strict score improvement), the same restricted to competitors outside
the added pair (`diagnostics_third_party`), theorem-regime units/violations, and the minimum-size witness of every
failure diagnostic (by order, smallest by vertices, smallest by arcs/edges).

`expressivity` runs: per setting, class (free sign / nonnegative) and order, graphs, reproducible, separated and
unresolved counts, and the smallest certified witness (fewest vertices, then edges; fewest edges, then vertices)
with its graph code, exact scores and exact lambda.

Dedup rule: nauty emits one representative per isomorphism class and a unit is one (class, n, shard, setting), so
nothing is deduplicated inside a run; a repeated unit key is an error. Rates are tallies divided by comparisons; an
unresolved comparison is never counted as a failure (the interval [true, true + unresolved] / comparisons is given).
"""
import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import summary_common as sc  # noqa: E402

KNOWN_CLASS_SIZES = {
    'digraphs': {2: 3, 3: 16, 4: 218, 5: 9608, 6: 1540944},
    'undirected_connected': {2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117, 9: 261080},
    'undirected_all': {2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346, 9: 274668},
}
COUNT_KEYS = ('graphs', 'graphs_with_absent_pair', 'edges_or_arcs_total', 'absent_pairs', 'gainer_events',
              'comparisons', 'comparisons_fully_resolved', 'comparisons_unresolved', 'rank_eligible',
              'rank_hypothesis_unresolved')
WITNESS_DIAGS = ('reversal', 'strict_lead_to_tie', 'rank_axiom_failure', 'strict_rank_failure',
                 'gain_dominance_failure')


def _zero_rank():
    return {'units': 0, 'units_with_unresolved': 0, 'counts': dict.fromkeys(COUNT_KEYS, 0),
            'diagnostics': {d: {'true': 0, 'false': 0, 'unresolved': 0} for d in sc.DIAGS},
            'diagnostics_third_party': {d: {'true': 0, 'false': 0, 'unresolved': 0} for d in sc.DIAGS}}


def _add_rank(acc, r):
    acc['units'] += 1
    acc['units_with_unresolved'] += bool(r['counts']['comparisons_unresolved'])
    for k in COUNT_KEYS:
        acc['counts'][k] += r['counts'][k]
    for block in ('diagnostics', 'diagnostics_third_party'):
        for d in sc.DIAGS:
            for t in ('true', 'false', 'unresolved'):
                acc[block][d][t] += r[block][d][t]


def _finish_rank(acc):
    c = acc['counts']
    total, elig, third = c['comparisons'], c['rank_eligible'], c['comparisons'] - c['gainer_events']
    rates = {}
    for d in sc.DIAGS:
        t = acc['diagnostics'][d]
        row = {'per_comparison': sc.ratio(t['true'], total),
               'per_comparison_upper_if_unresolved_were_failures': sc.ratio(t['true'] + t['unresolved'], total)}
        if d in ('reversal', 'strict_lead_to_tie', 'rank_axiom_failure', 'strict_rank_failure'):
            row['per_rank_eligible_comparison'] = sc.ratio(t['true'], elig)
        tp = acc['diagnostics_third_party'][d]
        row['third_party_per_comparison'] = sc.ratio(tp['true'], third)
        rates[d] = row
    acc['rates'] = rates
    acc['third_party_comparisons'] = third
    return acc


def _witness_better(a, b):
    return b is None or (a['size'], a['graph']) < (b['size'], b['graph'])


def summarize_rank(items, cfg):
    per = {}
    mins = defaultdict(dict)  # (setting, diag) -> n -> witness
    anomalies = []
    status_units = defaultdict(lambda: defaultdict(int))
    for r in items:
        sid, n = r['setting_id'], r['n']
        s = per.setdefault(sid, {'setting': sc.parse_setting(sid), 'arithmetic': r['arithmetic'],
                                 'theorem_applies': r['theorem_check']['applies'], 'total': _zero_rank(),
                                 'by_n': {}, 'theorem_violation_units': 0})
        if s['arithmetic'] != r['arithmetic'] or s['theorem_applies'] != r['theorem_check']['applies']:
            anomalies.append(f'{sid}: units disagree on arithmetic or theorem applicability')
        _add_rank(s['total'], r)
        _add_rank(s['by_n'].setdefault(n, _zero_rank()), r)
        s['theorem_violation_units'] += bool(r['theorem_violation'])
        status_units[sid][r['theorem_check']['status']] += 1
        for name, row in r['diagnostics'].items():
            if sum(row.values()) != r['counts']['comparisons']:
                anomalies.append(f'{sid} n={n} shard {r["shard"]}: {name} tally does not add up to the comparisons')
        if r['diagnostics_third_party']['reversal']['true'] + r['diagnostics_third_party']['reversal']['false'] \
                + r['diagnostics_third_party']['reversal']['unresolved'] != r['counts']['comparisons'] - r['counts']['gainer_events']:
            anomalies.append(f'{sid} n={n}: third-party tally is not comparisons - gainer events')
        d = r['diagnostics']
        if not r['counts']['comparisons_unresolved'] and \
                d['rank_axiom_failure']['true'] != d['reversal']['true'] + d['strict_lead_to_tie']['true']:
            anomalies.append(f'{sid} n={n}: rank-axiom failures != reversals + strict-lead-to-tie')
        for name in WITNESS_DIAGS:
            w = r['minimum_witnesses'].get(name)
            if w is not None:
                w = dict(w, n=n)
                if _witness_better(w, mins[(sid, name)].get(n)):
                    mins[(sid, name)][n] = w
        if r['theorem_violation']:
            anomalies.append(f'THEOREM VIOLATION unit in {sid} n={n}')
    out_settings = {}
    for sid in sorted(per, key=sc.setting_sort_key):
        s = per[sid]
        _finish_rank(s['total'])
        s['by_n'] = {str(n): _finish_rank(v) for n, v in sorted(s['by_n'].items())}
        wit = {}
        for name in WITNESS_DIAGS:
            by_n = mins.get((sid, name), {})
            w = {'by_n': {str(n): by_n[n] for n in sorted(by_n)}}
            w['smallest_by_vertices'] = by_n[min(by_n)] if by_n else None
            w['smallest_by_edges'] = min(by_n.values(), key=lambda x: (x['size'], x['n'], x['graph'])) if by_n else None
            wit[name] = w
        s['minimum_witnesses'] = wit
        s['theorem_check_status_units'] = dict(status_units[sid])
        out_settings[sid] = s
    return out_settings, anomalies


def graph_counts_by_n(per_settings, cls, anomalies):
    """Verify that every setting saw the same graphs per order, equal to the known class size."""
    known = KNOWN_CLASS_SIZES[cls]
    out = {}
    ns = sorted({int(n) for s in per_settings.values() for n in s['by_n']})
    for n in ns:
        counts = {sid: s['by_n'][str(n)]['counts']['graphs'] for sid, s in per_settings.items() if str(n) in s['by_n']}
        values = set(counts.values())
        expected = known.get(n)
        ok = len(values) == 1 and (expected is None or values == {expected})
        if len(values) != 1:
            anomalies.append(f'n={n}: settings disagree on the number of graphs: {sorted(values)}')
        elif expected is not None and values != {expected}:
            anomalies.append(f'n={n}: {values.pop()} graphs but the known class size is {expected}')
        out[str(n)] = {'observed': sorted(values)[0] if len(values) == 1 else sorted(values), 'expected_known': expected,
                       'matches_known_class_size': bool(ok and expected is not None)}
        for k in ('absent_pairs', 'gainer_events', 'comparisons', 'edges_or_arcs_total'):
            vals = {s['by_n'][str(n)]['counts'][k] for s in per_settings.values() if str(n) in s['by_n']}
            if len(vals) != 1:
                anomalies.append(f'n={n}: settings disagree on {k}: {sorted(vals)}')
            else:
                out[str(n)][k] = vals.pop()
    return out


def theorem_regime_block(per_settings):
    regime = [s for s in per_settings.values() if s['theorem_applies']]
    return {
        'definition': 'digraphs only: concave Q (power <= 1, ramp) with convex g (harmonic, exponential); '
                      'no rank-axiom failure and no gain-dominance failure is allowed (theorem main/finite)',
        'settings': [s['setting']['setting_id'] for s in regime],
        'units': sum(s['total']['units'] for s in regime),
        'comparisons': sum(s['total']['counts']['comparisons'] for s in regime),
        'unresolved_comparisons': sum(s['total']['counts']['comparisons_unresolved'] for s in regime),
        'rank_axiom_failures': sum(s['total']['diagnostics']['rank_axiom_failure']['true'] for s in regime),
        'reversals': sum(s['total']['diagnostics']['reversal']['true'] for s in regime),
        'gain_dominance_failures': sum(s['total']['diagnostics']['gain_dominance_failure']['true'] for s in regime),
        'violation_units': sum(s['theorem_violation_units'] for s in regime)}


def concave_not_theorem_block(per_settings):
    """Concave-Q settings in a class where the directed theorem is not applied (undirected edge additions)."""
    rows = [s for s in per_settings.values() if not s['theorem_applies'] and s['setting']['concave']]
    return {'note': 'counts are data: the directed single-arc theorem is not applied to undirected edge additions',
            'settings': [s['setting']['setting_id'] for s in rows],
            'rank_axiom_failures': sum(s['total']['diagnostics']['rank_axiom_failure']['true'] for s in rows),
            'reversals': sum(s['total']['diagnostics']['reversal']['true'] for s in rows),
            'gain_dominance_failures': sum(s['total']['diagnostics']['gain_dominance_failure']['true'] for s in rows)}


def _zero_expr():
    return {'graphs': 0, 'reproducible': 0, 'separated': 0, 'unresolved': 0}


def summarize_expressivity(items, cfg):
    per = {}
    anomalies = []
    mins = defaultdict(dict)  # (sid, class) -> n -> witness
    for r in items:
        sid, n = r['setting_id'], r['n']
        s = per.setdefault(sid, {'setting': sc.parse_setting(sid), 'arithmetic': r['arithmetic'],
                                 'linear_control': r['linear_control'], 'units': 0, 'unresolved_reasons': {},
                                 'solver': defaultdict(int), 'classes': {c: {'total': _zero_expr(), 'by_n': {}}
                                                                         for c in ('free', 'nonnegative')}})
        s['units'] += 1
        if s['linear_control'] != r['linear_control']:
            anomalies.append(f'{sid}: units disagree on linear_control')
        for k, v in r['counts'].items():
            if k != 'graphs':
                s['solver'][k] += v
        for reason, c in r.get('unresolved_reasons', {}).items():
            s['unresolved_reasons'][reason] = s['unresolved_reasons'].get(reason, 0) + c
        for cl in ('free', 'nonnegative'):
            row = r['classes'][cl]
            if row['reproducible'] + row['separated'] + row['unresolved'] != r['counts']['graphs']:
                anomalies.append(f'{sid} n={n}: {cl} counts do not add up to the graphs of the unit')
            node = s['classes'][cl]
            by_n = node['by_n'].setdefault(n, _zero_expr())
            for tgt in (node['total'], by_n):
                tgt['graphs'] += r['counts']['graphs']
                for k in ('reproducible', 'separated', 'unresolved'):
                    tgt[k] += row[k]
            w = r['smallest_witness'].get(cl)
            if w is not None:
                best = mins[(sid, cl)].get(n)
                if best is None or (w['size'], w['graph']) < (best['size'], best['graph']):
                    mins[(sid, cl)][n] = w
        if r['classes']['free']['separated'] > r['classes']['nonnegative']['separated']:
            anomalies.append(f'{sid} n={n}: more free-sign than nonnegative separations (impossible)')
    out = {}
    for sid in sorted(per, key=sc.setting_sort_key):
        s = per[sid]
        s['solver'] = dict(s['solver'])
        for cl in ('free', 'nonnegative'):
            node = s['classes'][cl]
            tot = node['total']
            tot['separated_fraction'] = sc.ratio(tot['separated'], tot['graphs'])
            tot['separated_wilson95'] = sc.wilson(tot['separated'], tot['graphs'])
            node['by_n'] = {str(n): v for n, v in sorted(node['by_n'].items())}
            by_n = mins.get((sid, cl), {})
            node['smallest_by_vertices'] = by_n[min(by_n)] if by_n else None
            node['smallest_by_edges'] = min(by_n.values(), key=lambda x: (x['size'], x['n'], x['graph'])) if by_n else None
            node['smallest_by_n'] = {str(n): by_n[n] for n in sorted(by_n)}
        if s['linear_control']:
            for cl in ('free', 'nonnegative'):
                if s['classes'][cl]['total']['separated']:
                    anomalies.append(f'LINEAR CONTROL {sid} has {s["classes"][cl]["total"]["separated"]} separated '
                                     f'graphs in class {cl}')
        out[sid] = s
    return out, anomalies


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('run_dir')
    ap.add_argument('--out')
    args = ap.parse_args(argv)
    docs = sc.require_complete(args.run_dir, 'enumeration')
    cfg = docs['manifest']['config']
    cls, mode = cfg['class'], cfg['mode']
    planned = docs['validation']['coverage']['planned_total']
    items, keys = [], set()
    for key, r in sc.iter_results(docs['run_dir'], planned):
        unit = (r['class'], r['n'], r['shard']['res'], r['shard']['mod'], r['setting_id'])
        if unit in keys:
            sys.exit(f'duplicate unit {unit}')
        keys.add(unit)
        if r['class'] != cls or r['mode'] != mode:
            sys.exit(f'result {key} is class {r["class"]} mode {r["mode"]}, manifest says {cls} {mode}')
        items.append(r)
    info = sc.run_info(docs, {'class': cls, 'mode': mode, 'n_min': cfg['n_min'], 'n_max': cfg['n_max'],
                              'settings_configured': len(cfg['settings']), 'planned_units': planned,
                              'max_witnesses': cfg.get('max_witnesses')})
    out = {'run': info, 'summary_version': 'fcg-s4-enumeration-summary-1',
           'dedup': 'none needed: nauty emits one representative per isomorphism class; one unit per '
                    '(class, n, shard, setting); duplicates are an error',
           'unresolved_policy': 'unresolved comparisons/graphs are counted, never treated as failures or '
                                'separations; rates are given with the unresolved upper bound'}
    if mode == 'rank':
        settings, anomalies = summarize_rank(items, cfg)
        out['graph_counts_by_n'] = graph_counts_by_n(settings, cls, anomalies)
        out['per_setting'] = settings
        out['settings_by_arithmetic'] = {a: sum(1 for s in settings.values() if s['arithmetic'] == a)
                                         for a in sorted({s['arithmetic'] for s in settings.values()})}
        out['theorem_regime'] = theorem_regime_block(settings)
        out['concave_quantifier_outside_theorem'] = concave_not_theorem_block(settings)
        if out['theorem_regime']['rank_axiom_failures'] or out['theorem_regime']['gain_dominance_failures']:
            anomalies.append('RANK-AXIOM OR GAIN-DOMINANCE FAILURE INSIDE THE THEOREM REGIME')
        out['units_with_unresolved'] = sum(s['total']['units_with_unresolved'] for s in settings.values())
        out['totals_over_settings'] = {
            d: {t: sum(s['total']['diagnostics'][d][t] for s in settings.values())
                for t in ('true', 'false', 'unresolved')} for d in sc.DIAGS}
    else:
        settings, anomalies = summarize_expressivity(items, cfg)
        gc = {}
        for n in sorted({int(k) for s in settings.values() for k in s['classes']['free']['by_n']}):
            vals = {s['classes']['free']['by_n'][str(n)]['graphs'] for s in settings.values()}
            exp = KNOWN_CLASS_SIZES[cls].get(n)
            if len(vals) != 1 or (exp is not None and vals != {exp}):
                anomalies.append(f'n={n}: graph counts {sorted(vals)} vs known class size {exp}')
            gc[str(n)] = {'observed': sorted(vals)[0] if len(vals) == 1 else sorted(vals), 'expected_known': exp,
                          'matches_known_class_size': len(vals) == 1 and exp is not None and vals == {exp}}
        out['graph_counts_by_n'] = gc
        out['per_setting'] = settings
        controls = [sid for sid, s in settings.items() if s['linear_control']]
        out['linear_control'] = {
            'settings': controls,
            'separated_free': sum(settings[c]['classes']['free']['total']['separated'] for c in controls),
            'separated_nonnegative': sum(settings[c]['classes']['nonnegative']['total']['separated'] for c in controls),
            'graphs': sum(settings[c]['classes']['free']['total']['graphs'] for c in controls)}
        out['totals_over_settings'] = {
            cl: {k: sum(s['classes'][cl]['total'][k] for s in settings.values())
                 for k in ('graphs', 'reproducible', 'separated', 'unresolved')} for cl in ('free', 'nonnegative')}
    out['anomalies'] = sorted(set(anomalies))
    text = sc.write_json(out, args.out)
    if args.out:
        print(f'wrote {args.out} ({docs["run_id"]}, {mode}, {len(items)} units, {len(out["anomalies"])} anomalies)')
    else:
        print(text)
    for a in out['anomalies']:
        print('ANOMALY:', a, file=sys.stderr)


if __name__ == '__main__':
    main()
