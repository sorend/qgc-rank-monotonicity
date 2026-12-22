"""Summarize a validated, complete `public-graphs` run (S5) from its committed result artifacts only.

Usage: python experiments/summarize_public.py RUN_DIR [--out summary.json] [--manifest research/s5-public-manifest.json]

Refuses a run that is not complete and validated (validation.json passed, progress.json state == complete). Reads
manifest.json, validation.json, progress.json and artifacts/*.result.json; never opens state.sqlite or the
ranking.npz / part.npz payloads and never writes inside the run directory.

Output (one JSON object):
  graphs            per graph: n, directed, checksum, BFS coverage (batches, widest eccentricity, reachable ordered
                    pairs, nodes that reach nobody, whether every ordered pair is reachable = strongly connected /
                    connected), the preprocessing statistics from the committed s5-public-manifest.json, units and
                    unresolved units, and resources
  settings          the 58 settings with family, p, discount and arithmetic (exact-rational or float-tolerance)
  ranking_table     one tidy row per (graph, setting): ties, margins/ambiguity, and tau_b / identical weak order /
                    top-k overlaps (k = 10, 50, 100; secondary, the cut can fall inside a tie group) against the
                    linear control with the same discount, plain harmonic centrality, Wasserman-Faust closeness and,
                    for power settings, the exact high-power limit order and the first-order low-power limit order
  andness_path      the power-family rows as a tidy table over the exponent p (tau_b against each comparison,
                    tie fractions, outcome, arithmetic), ordered by (graph, discount, p)
  checks            consistency checks and everything surprising (anomalies)

Exactness: `exact-rational` settings (integer powers, most, ramp, step) are ordered exactly (clusters closer than
rel_tol are resolved with exact rational scores); `float-tolerance` settings (fractional powers) are float only:
adjacent classes inside the tolerance are merged into a reported tie group, outcome `unresolved`, never silently
ordered. tau_b is None when a ranking is constant (e.g. step quantifiers on a graph where nobody is reached by half
the others).

Resources: result files do not record per-graph runtime or RAM; `resources` carries the recorded proxies (part and
ranking artifact sizes) and the run-level wall-clock bound from manifest/progress. Per-graph dry-run timings are in
research/s5-public-notes.md and are labelled there as not research evidence.
"""
import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import summary_common as sc  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
COMPARISONS = ('linear_same_discount', 'harmonic_centrality', 'closeness_wf', 'high_power_limit', 'low_power_limit')
SHORT = {'linear_same_discount': 'linear', 'harmonic_centrality': 'harmonic', 'closeness_wf': 'closeness',
         'high_power_limit': 'high', 'low_power_limit': 'low'}


def row_of(r):
    s = sc.parse_setting(r['setting_id'])
    m, t = r['margins'], r['ties']
    row = {'graph': r['graph'], 'n': r['n'], 'setting_id': r['setting_id'], 'family': s['family'], 'p': s['p'],
           'p_str': s['p_str'], 'quantifier': s['quantifier'], 'discount': s['discount'],
           'arithmetic': r['arithmetic'], 'outcome': 'unresolved' if m['ambiguous_unresolved'] else 'done',
           'classes': r['classes'], 'groups': r['groups'],
           'ties_certain': t['certain_pair_fraction'], 'ties_ambiguous': t['ambiguous_pair_fraction'],
           'ties_merged': t['merged_pair_fraction'], 'min_rel_gap': m['min_rel_gap'],
           'ambiguous_adjacent_pairs': m['ambiguous_adjacent_pairs'], 'ambiguous_clusters': m['ambiguous_clusters'],
           'ambiguous_classes': m['ambiguous_classes'], 'ambiguous_resolved_exactly': m['ambiguous_resolved_exactly'],
           'ambiguous_unresolved': m['ambiguous_unresolved'], 'profile_id': r['profile_id']}
    for name in COMPARISONS:
        c = r['compare'].get(name)
        if c is None:
            continue
        k = c.get('top_k', {})
        cell = {'tau_b': c['tau_b'], 'identical': c['identical_weak_order'],
                'top10': (k.get('10') or {}).get('overlap'), 'top50': (k.get('50') or {}).get('overlap'),
                'top100': (k.get('100') or {}).get('overlap'),
                'tied_at_cut': any((k.get(x) or {}).get('tied_at_cut_a') or (k.get(x) or {}).get('tied_at_cut_b')
                                   for x in ('10', '50', '100'))}
        if 'limit_ambiguous_pairs' in c:
            cell['limit_ambiguous_pairs'] = c['limit_ambiguous_pairs']
        row[SHORT[name]] = cell
    return row


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('run_dir')
    ap.add_argument('--out')
    ap.add_argument('--manifest', default=str(ROOT / 'research' / 's5-public-manifest.json'))
    args = ap.parse_args(argv)
    docs = sc.require_complete(args.run_dir, 'public-graphs')
    cfg = docs['manifest']['config']
    planned = docs['validation']['coverage']['planned_total']
    panel = {}
    mpath = Path(args.manifest)
    if mpath.is_file():
        panel = json.loads(mpath.read_text()).get('panel', {})
    graphs = {g['name']: dict(g) for g in cfg['graphs']}
    for g in graphs.values():
        g.update(bfs_units=0, widest_ecc=0, reachable_pairs=0, zero_reach_nodes=0, part_bytes=0, rank_units=0,
                 ranking_bytes=0, unresolved_units=0, batches=[])
    rows, anomalies = [], []
    for key, r in sc.iter_results(docs['run_dir'], planned):
        g = graphs[r['graph']]
        if r['graph_sha256'] != g['sha256']:
            anomalies.append(f'{r["graph"]}: unit graph checksum differs from the config')
        if r['stage'] == 'bfs':
            g['bfs_units'] += 1
            g['widest_ecc'] = max(g['widest_ecc'], r['max_ecc'])
            g['reachable_pairs'] += r['reachable_pairs']
            g['zero_reach_nodes'] += r['zero_reach_nodes']
            g['part_bytes'] += r['part_bytes']
            g['batches'].append((r['start'], r['stop']))
        elif r['stage'] == 'rank':
            row = row_of(r)
            rows.append(row)
            g['rank_units'] += 1
            g['ranking_bytes'] += r['ranking_bytes']
            g['unresolved_units'] += row['outcome'] == 'unresolved'
        else:
            anomalies.append(f'unknown stage {r["stage"]!r} in {key}')
    rows.sort(key=lambda x: (list(graphs).index(x['graph']), sc.setting_sort_key(x['setting_id'])))
    settings = {}
    for row in rows:
        s = settings.setdefault(row['setting_id'], dict(sc.parse_setting(row['setting_id']),
                                                        arithmetic=row['arithmetic']))
        if s['arithmetic'] != row['arithmetic']:
            anomalies.append(f'{row["setting_id"]}: arithmetic differs between graphs')

    out_graphs = {}
    for name, g in graphs.items():
        n = g['n']
        covered = sorted(g.pop('batches'))
        contiguous = bool(covered) and covered[0][0] == 0 and covered[-1][1] == n and \
            all(a[1] == b[0] for a, b in zip(covered, covered[1:]))
        if not contiguous:
            anomalies.append(f'{name}: BFS batches do not tile 0..{n}')
        pairs = g['reachable_pairs']
        g.update(all_ordered_pairs_reachable=pairs == n * (n - 1),
                 reachable_pair_fraction=pairs / (n * (n - 1)) if n > 1 else None,
                 hypotheses_of_corollary_worstdistance={
                     'strongly_connected_or_connected': pairs == n * (n - 1),
                     'strictly_decreasing_discounts': ['harmonic', 'exp:1/4', 'exp:1/2', 'exp:3/4'],
                     'note': 'strict discounts hold for every setting in the panel; connectivity is per graph'})
        g['resources'] = {'runtime_seconds': None, 'peak_rss_bytes': None, 'recorded': False,
                          'artifact_bytes': {'bfs_parts': g.pop('part_bytes'), 'rankings': g.pop('ranking_bytes')},
                          'note': 'per-graph runtime and RAM are not recorded in the result files'}
        if name in panel and panel[name].get('graph_sha256') == g['sha256']:
            g['preprocessing'] = {'role': panel[name].get('role'), 'stats': panel[name].get('stats'),
                                  'transform': panel[name].get('transform')}
        g['expected_rank_units'] = len(cfg['settings']) if cfg.get('settings') else len(settings)
        if g['rank_units'] != g['expected_rank_units']:
            anomalies.append(f'{name}: {g["rank_units"]} ranking units, expected {g["expected_rank_units"]}')
        out_graphs[name] = g

    # checks
    checks = {'ranking_units': len(rows), 'settings': len(settings),
              'unresolved_units': sum(r['outcome'] == 'unresolved' for r in rows),
              'unresolved_units_validated': docs['validation']['coverage']['unresolved']}
    if checks['unresolved_units'] != checks['unresolved_units_validated']:
        anomalies.append(f'{checks["unresolved_units"]} unresolved ranking units found but validation reports '
                         f'{checks["unresolved_units_validated"]}')
    checks['unresolved_list'] = [{'graph': r['graph'], 'setting': r['setting_id'], 'ambiguous_unresolved':
                                  r['ambiguous_unresolved'], 'min_rel_gap': r['min_rel_gap']}
                                 for r in rows if r['outcome'] == 'unresolved']
    bad_exact = [r for r in rows if r['arithmetic'] == 'exact-rational' and r['ambiguous_unresolved']]
    if bad_exact:
        anomalies.append(f'{len(bad_exact)} exact-rational rankings with unresolved ambiguity')
    p1 = [r for r in rows if r['family'] == 'power' and r['p_str'] == '1']
    checks['p1_reproduces_linear'] = {
        'rows': len(p1), 'identical_weak_order': sum(bool(r['linear']['identical']) for r in p1),
        'tau_b_equals_one': sum(r['linear']['tau_b'] == 1.0 for r in p1),
        'harmonic_rows': sum(r['discount'] == 'harmonic' for r in p1),
        'harmonic_centrality_identical': sum(bool(r['harmonic']['identical']) for r in p1 if r['discount'] == 'harmonic')}
    if checks['p1_reproduces_linear']['identical_weak_order'] != len(p1):
        anomalies.append('power p=1 does not reproduce its linear control on every graph')
    if checks['p1_reproduces_linear']['harmonic_centrality_identical'] != checks['p1_reproduces_linear']['harmonic_rows']:
        anomalies.append('power p=1 with the harmonic discount does not reproduce harmonic centrality on every graph')
    nan_tau = defaultdict(list)
    for r in rows:
        for name in SHORT.values():
            if name in r and r[name]['tau_b'] is None:
                nan_tau[r['graph']].append(f'{r["setting_id"]}:{name}')
    checks['tau_b_undefined_constant_ranking'] = {g: {'count': len(v), 'examples': v[:6]} for g, v in nan_tau.items()}
    power = [r for r in rows if r['family'] == 'power']
    ident_high = defaultdict(list)
    for r in power:
        if r.get('high', {}).get('identical'):
            ident_high[r['graph']].append(r['setting_id'])
    checks['finite_p_equal_to_high_power_limit_order'] = dict(ident_high)

    path = []
    for r in power:
        row = {k: r[k] for k in ('graph', 'discount', 'p', 'p_str', 'arithmetic', 'outcome', 'classes',
                                 'ties_certain', 'ties_merged', 'min_rel_gap')}
        for name in SHORT.values():
            row['tau_' + name] = r[name]['tau_b'] if name in r else None
            row['identical_' + name] = r[name]['identical'] if name in r else None
        path.append(row)
    path.sort(key=lambda x: (list(graphs).index(x['graph']),
                             sc.DISCOUNT_ORDER.index(x['discount']), x['p']))
    summary_path = {}
    for name in graphs:
        for disc in ('harmonic', 'exp:1/2'):
            seq = [x for x in path if x['graph'] == name and x['discount'] == disc]
            if not seq:
                continue
            tl = [(x['tau_linear'], x['p']) for x in seq if x['tau_linear'] is not None]
            th = [(x['tau_high'], x['p']) for x in seq if x['tau_high'] is not None]
            summary_path[f'{name}|{disc}'] = {
                'p_grid': [x['p_str'] for x in seq],
                'tau_linear_min': min(tl) if tl else None, 'tau_linear_at_largest_p': tl[-1] if tl else None,
                'tau_high_at_largest_p': th[-1] if th else None,
                'tau_linear_unimodal_in_p': _unimodal([t for t, _ in tl])}
    out = {'summary_version': 'fcg-s5-public-summary-1',
           'run': sc.run_info(docs, {'bfs_batch': cfg['bfs_batch'], 'rel_tol': cfg['rel_tol'],
                                     'top_k': cfg.get('top_k'), 'planned_units': planned}),
           'exactness': {'exact-rational': 'ordered by float with every cluster closer than rel_tol resolved by '
                                           'exact rational scores; ambiguity never unresolved',
                         'float-tolerance': 'float scores; clusters within rel_tol merged into a reported tie group; '
                                            'outcome unresolved when any exist',
                         'settings_exact': sorted(k for k, v in settings.items() if v['arithmetic'] == 'exact-rational'),
                         'settings_float': sorted(k for k, v in settings.items() if v['arithmetic'] != 'exact-rational')},
           'graphs': out_graphs, 'settings': list(settings.values()), 'ranking_table': rows,
           'andness_path': path, 'andness_path_summary': summary_path, 'checks': checks,
           'anomalies': sorted(set(anomalies))}
    text = sc.write_json(out, args.out, compact=('ranking_table', 'andness_path', 'settings'))
    if args.out:
        print(f'wrote {args.out} ({docs["run_id"]}, {len(rows)} ranking rows, {len(graphs)} graphs, '
              f'{len(out["anomalies"])} anomalies)')
    else:
        print(text)
    for a in out['anomalies']:
        print('ANOMALY:', a, file=sys.stderr)


def _unimodal(values):
    """True when the sequence rises (weakly) to one maximum and falls (weakly) afterwards."""
    if len(values) < 3:
        return None
    k = values.index(max(values))
    return all(a <= b + 1e-12 for a, b in zip(values[:k], values[1:k + 1])) and \
        all(a + 1e-12 >= b for a, b in zip(values[k:], values[k + 1:]))


if __name__ == '__main__':
    main()
