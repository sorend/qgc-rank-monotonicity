#!/usr/bin/env python3
r"""Typeset the S4/S5 summary JSON files as LaTeX macros, pgfplots figures and tidy CSV (standard library only).

Reads the committed summaries in research/ (written by experiments/summarize_*.py; see experiments/summarize_all.sh)

    s4-digraphs-rank-summary.json   s4-digraphs-expressivity-summary.json
    s4-conn-rank-summary.json       s4-conn-expressivity-summary.json        (connected undirected graphs)
    s4-all-rank-summary.json        s4-all-expressivity-summary.json         (all undirected graphs)
    s4-sampling-summary.json        s5-public-summary.json
    s2-pilot-summary.json           s3-orlike-certificates.json              (pilot counts, or-like witnesses)

and writes

    data/generated/s4s5.tex         one \newcommand per table, figure and number (the witness-table convention:
                                    \input it in the preamble, after preamble/drafting; it loads pgfplots itself).
                                    A group whose summary does not exist yet defines each of its macros as
                                    \todo{<id>}{summary missing}, so a missing result is a visible placeholder and an
                                    error in a finalbuild.
    data/generated/data/*.csv       the tidy tables behind every table and figure (UTF-8, header row)

Usage:  python experiments/make_s4s5_tables.py [--research DIR] [--out DIR] [--strict]

`--strict` exits 1 if a summary lists anomalies (theorem-regime failures, a separated linear control, counts that do
not match the known class sizes, ...); without it they are printed to stderr and counted in \sfiveAnomalies. No number
is typed by hand: every value comes from the JSON files.

Macros (T is Digraphs, Connected or All):
  \enumCoverageTableT \enumReversalTableT \enumDiagnosticsTableT \enumWitnessTableT \enumWitnessAxiomTableT
  \enumWitnessDetailTableT \enumReversalPlotT \enumExpressivityTableT \enumExpressivityWitnessTableT
  \enumExpressivityDetailTableT and the numbers \enumT<Graphs|Comparisons|Settings|ReversalSettings|Reversals|
  RegimeUnits|RegimeFailures|Separated|Unresolved|LinearControlSeparated>
  \samplingReversalTable<Arc|Edge> \samplingReversalByNTable<Arc|Edge> \samplingReversalPlot<Arc|Edge> and the numbers
  \samplingGraphs \samplingDuplicates \samplingRegimeGraphs \samplingRegimeFailures \samplingUnresolvedFraction
  \publicGraphsTable \publicTauLinearTable \publicTauHighTable \publicTieTable \publicAndnessPathLinear
  \publicAndnessPathHigh \publicAndnessPathLow and the numbers \publicGraphs \publicRankingUnits \publicUnresolvedUnits
  Derived numbers used in the prose (all computed here, none typed by hand; macro names contain no digits):
  \enumT<Regime|Concave|NonConcave>..., \enumT<Group><Reversal|LeadTie|Axiom><Total|Settings|Min|Max|Vertices|Edges>
  (Group: Linear, PowThreeHalves, PowTwo, PowFour, Most, Ramp, Step), \enumDigraphsWindow... and \enumWindowTable (the
  finite-size window of the named-family proposition checked cell by cell), \enumT<Expr...> (expressivity extremes),
  \sampling<Arc|Edge><Group>Harmonic<Pooled|NSmall|NMid|NLarge>, \sampling{Regime,Window,...}..., \pilot... and
  \pilotTable, \orlike... and \orlikeTable, \public... (controls, limit-order agreement, ties, ambiguity).
  \enumT<ConcaveEndpointAxiom|ConcaveThirdParty{Axiom,Reversal,LeadTie,Settings,Vertices,SettingList}|RankAxiomUnresolved|
  MaxOrder|GraphsMaxOrder> split the concave rank-axiom failures into endpoint and third-party competitors.
  \enumConnectedPending is the single \todo{S4-conn-rank} while the connected rank summary is missing (its numbers
  print as [?] and its tables are labelled stubs so that references stay defined); it is empty otherwise.
"""
import argparse
import csv
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import summary_common as sc  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CLASSES = (('Digraphs', 'digraphs', 'loopless digraphs'), ('Connected', 'conn', 'connected undirected graphs'),
           ('All', 'all', 'undirected graphs (connected or not)'))
DISC_TEX = {'exp:1/4': r'$\delta=\tfrac14$', 'exp:1/2': r'$\delta=\tfrac12$', 'exp:3/4': r'$\delta=\tfrac34$',
            'harmonic': 'harmonic'}
DISC_NAME = {'exp:1/4': r'$\delta=1/4$', 'exp:1/2': r'$\delta=1/2$', 'exp:3/4': r'$\delta=3/4$', 'harmonic': 'harmonic'}
COLORS = ('blue', 'red', 'green!50!black', 'orange', 'violet', 'cyan!70!black', 'magenta', 'brown', 'gray', 'black')
MARKS = ('*', 'square*', 'triangle*', 'diamond*', 'pentagon*', 'star', 'x', '+', 'oplus', 'asterisk')
SPECIAL = {'\\': r'\textbackslash{}', '{': r'\{', '}': r'\}', '#': r'\#', '%': r'\%', '&': r'\&', '_': r'\_',
           '^': r'\^{}', '~': r'\~{}', '$': r'\$', '`': r'\textasciigrave{}', '"': r'\textquotedbl{}',
           '|': r'\textbar{}', '<': r'\textless{}', '>': r'\textgreater{}'}
FLOAT_NOTE = r' $^{f}$ Float scores with tolerance $10^{-9}$ (fractional powers); not an exact certificate.'


def esc(text):
    return ''.join(SPECIAL.get(c, c) for c in str(text))


def code(text):
    return r'\texttt{' + esc(text) + '}'


def num(x):
    return f'{x:,}'.replace(',', r'\,')


def pct(x, digits=2):
    if x is None:
        return '--'
    v = 100 * x
    if v == 0:
        return '0'
    return f'{v:.{digits}f}' if v >= 10 ** -digits else f'<{10 ** -digits:g}'


def frac_tex(s):
    f = Fraction(s)
    return str(f.numerator) if f.denominator == 1 else rf'\tfrac{{{f.numerator}}}{{{f.denominator}}}'


def score_tex(s, exact):
    """Exact fractions for exact settings; six significant digits for float-scored settings."""
    return f'${frac_tex(s)}$' if exact else f'${float(Fraction(s)):.6g}$'


def quant_tex(qid):
    fam, *a = qid.split(':')
    if fam == 'power':
        f = Fraction(a[0])
        return f'$r^{{{f.numerator}/{f.denominator}}}$' if f.denominator != 1 else f'$r^{{{f.numerator}}}$'
    if fam == 'most':
        return r"``most''"
    f = Fraction(a[0])
    return rf'{fam} $\tfrac{{{f.numerator}}}{{{f.denominator}}}$'


def setting_tex(sid):
    s = sc.parse_setting(sid)
    return f'{quant_tex(s["quantifier"])}, {DISC_TEX[s["discount"]]}'


def load(path):
    return json.loads(path.read_text()) if path.is_file() else None


def write_csv(path, header, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('w', newline='', encoding='utf-8') as fh:
        w = csv.writer(fh, lineterminator='\n')
        w.writerow(header)
        w.writerows(rows)


def tabular(spec, header, rows, caption, label, size='small', stretch=None, tabcolsep=None):
    lines = ['\\begin{table}[t]', f'\\centering\\{size}']
    if tabcolsep:
        lines.append(f'\\setlength{{\\tabcolsep}}{{{tabcolsep}}}')
    if stretch:
        lines.append(f'\\renewcommand{{\\arraystretch}}{{{stretch}}}')
    lines += [f'\\caption{{{caption}}}', f'\\label{{{label}}}', f'\\begin{{tabular}}{{{spec}}}', '\\toprule',
              ' & '.join(header) + ' \\\\', '\\midrule', *rows, '\\bottomrule', '\\end{tabular}', '\\end{table}']
    return '\n'.join(lines)


def longtable(spec, header, rows, caption, label, size='footnotesize'):
    head = ' & '.join(header) + ' \\\\'
    return '\n'.join([f'{{\\{size}\\setlength{{\\tabcolsep}}{{3pt}}', f'\\begin{{longtable}}{{{spec}}}',
                      f'\\caption{{{caption}}}\\label{{{label}}}\\\\', '\\toprule', head, '\\midrule', '\\endfirsthead',
                      '\\toprule', head, '\\midrule', '\\endhead', '\\bottomrule', '\\endfoot', *rows,
                      '\\end{longtable}}'])


def axis_options(xlabel, ylabel, extra=''):
    return (f'width=0.92\\linewidth,height=5.4cm,xmode=log,xlabel={{{xlabel}}},ylabel={{{ylabel}}},'
            f'legend style={{font=\\scriptsize,draw=none,fill=none}},tick label style={{font=\\scriptsize}},'
            f'label style={{font=\\small}},grid=both,grid style={{gray!20}}{extra}')


def addplot(coords, i, label=None, hollow=False):
    pts = ' '.join(f'({x:.10g},{y:.10g})' for x, y in coords)
    color = COLORS[i % len(COLORS)]
    if hollow:
        style = f'color={color},only marks,mark=o,mark size=2.4pt,forget plot'
    else:
        style = f'color={color},mark={MARKS[i % len(MARKS)]},mark size=1.6pt,thick'
    out = f'\\addplot[{style}] coordinates {{{pts}}};'
    if label is not None and not hollow:
        out += f'\\addlegendentry{{{label}}}'
    return out


def figure(body, caption, label):
    return '\n'.join(['\\begin{figure}[t]', '\\centering', '\\begin{tikzpicture}', body, '\\end{tikzpicture}',
                      f'\\caption{{{caption}}}', f'\\label{{{label}}}', '\\end{figure}'])


# ---------------------------------------------------------------- enumeration

RANK_NAMES = ('CoverageTable', 'ReversalTable', 'DiagnosticsTable', 'WitnessTable', 'WitnessAxiomTable',
              'WitnessDetailTable', 'ReversalPlot')
RANK_NUMBERS = ('Graphs', 'Comparisons', 'Settings', 'ReversalSettings', 'Reversals', 'RegimeUnits', 'RegimeFailures')
EXPR_NAMES = ('ExpressivityTable', 'ExpressivityWitnessTable', 'ExpressivityDetailTable')
EXPR_NUMBERS = ('Separated', 'Unresolved', 'LinearControlSeparated')

# Quantifier groups used by the derived numbers (family and exponent as written in the setting identifiers).
GROUPS = (('Linear', lambda st: st['family'] == 'power' and st['p_str'] == '1'),
          ('PowThreeHalves', lambda st: st['family'] == 'power' and st['p_str'] == '3/2'),
          ('PowTwo', lambda st: st['family'] == 'power' and st['p_str'] == '2'),
          ('PowFour', lambda st: st['family'] == 'power' and st['p_str'] == '4'),
          ('Most', lambda st: st['family'] == 'most'),
          ('Ramp', lambda st: st['family'] == 'ramp'),
          ('Step', lambda st: st['family'] == 'step'))
KINDS = (('Reversal', 'reversal'), ('LeadTie', 'strict_lead_to_tie'), ('Axiom', 'rank_axiom_failure'))
RANK_EXTRA = (['RegimeSettings', 'RegimeComparisons', 'RegimeRankFailures', 'RegimeGainFailures', 'RankUnresolved',
               'ConcaveSettings', 'ConcaveReversals', 'ConcaveAxiom', 'ConcaveThirdPartyAxiom', 'ConcaveEndpointAxiom',
               'ConcaveThirdPartyReversal', 'ConcaveThirdPartyLeadTie', 'ConcaveThirdPartySettings',
               'ConcaveThirdPartyVertices', 'ConcaveThirdPartySettingList', 'RankAxiomUnresolved', 'MaxOrder', 'GraphsMaxOrder', 'NonConcaveAxiom', 'NonConcaveThirdPartyAxiom',
               'NonConcaveSettings', 'ConcaveStrictRank',
               'ConcaveStrictRankQuantifiers',
               'WindowCells', 'WindowComparisons', 'WindowFailures', 'WindowOutsideCells', 'WindowOutsideFailingCells']
              + [f'{g}{k}{s}' for g, _ in GROUPS for k, _ in KINDS for s in ('Total', 'Settings', 'Min', 'Max')]
              + [f'{g}{k}{s}' for g, _ in GROUPS for k in ('Reversal', 'Axiom') for s in ('Vertices', 'Edges')])
EXPR_EXTRA = ['ExprGraphs', 'ExprSettings', 'ExprSeparatedSettings', 'ExprSeparatedSettingsNonneg', 'ExprSeparatedNonneg',
              'ExprMinVertices', 'ExprMinEdges', 'ExprConcaveSettings', 'ExprConcaveSeparated', 'ExprMaxCount',
              'ExprMaxPercent']
PENDING_TEXT = r'\textcolor{red!70!black}{\textbf{[?]}}'
STUB_LABELS = {'CoverageTable': 'tab:enum-coverage', 'ReversalTable': 'tab:enum-reversal',
               'DiagnosticsTable': 'tab:enum-diagnostics', 'WitnessTable': 'tab:enum-witness-reversal',
               'WitnessAxiomTable': 'tab:enum-witness-axiom', 'WitnessDetailTable': 'tab:enum-witness-detail',
               'ReversalPlot': 'fig:enum-reversal', 'ExpressivityTable': 'tab:enum-expressivity',
               'ExpressivityWitnessTable': 'tab:enum-expressivity-witness',
               'ExpressivityDetailTable': 'tab:enum-expressivity-detail'}


def rank_macro_names(T):
    return ([f'enum{n}{T}' for n in RANK_NAMES] + [f'enum{T}{n}' for n in RANK_NUMBERS]
            + [f'enum{T}{n}' for n in RANK_EXTRA])


def expr_macro_names(T):
    return ([f'enum{n}{T}' for n in EXPR_NAMES] + [f'enum{T}{n}' for n in EXPR_NUMBERS]
            + [f'enum{T}{n}' for n in EXPR_EXTRA])


def quant_rows(settings):
    return sorted({s['setting']['quantifier'] for s in settings.values()}, key=sc.quantifier_sort_key)


def group_extras(T, ps):
    """Totals, per-setting extremes and smallest-witness sizes of each quantifier group (all discounts pooled)."""
    names = {}
    for g, match in GROUPS:
        sel = [s for s in ps.values() if match(s['setting'])]
        for k, diag in KINDS:
            counts = [s['total']['diagnostics'][diag]['true'] for s in sel]
            names[f'enum{T}{g}{k}Total'] = num(sum(counts))
            names[f'enum{T}{g}{k}Settings'] = str(sum(1 for c in counts if c))
            names[f'enum{T}{g}{k}Min'] = num(min(counts)) if counts else '0'
            names[f'enum{T}{g}{k}Max'] = num(max(counts)) if counts else '0'
        for k, diag in (('Reversal', 'reversal'), ('Axiom', 'rank_axiom_failure')):
            ws = [s['minimum_witnesses'][diag]['smallest_by_vertices'] for s in sel]
            ws = [w for w in ws if w]
            best = min(((w['n'], w['size']) for w in ws), default=None)
            names[f'enum{T}{g}{k}Vertices'] = str(best[0]) if best else r'\textit{none}'
            names[f'enum{T}{g}{k}Edges'] = str(best[1]) if best else r'\textit{none}'
    return names


def window_check(ps, csvdir, tag):
    """Gain-dominance failures inside and outside the finite-size window of Proposition `families` (powers > 1)."""
    rows, tex = [], []
    inside_cells = inside_comps = inside_fail = outside_cells = outside_failing = 0
    for sid in sorted(ps, key=sc.setting_sort_key):
        s = ps[sid]
        st = s['setting']
        if st['family'] != 'power' or st['p'] <= 1:
            continue
        alpha = Fraction(st['p_str'])
        for n_str, b in s['by_n'].items():
            n = int(n_str)
            if n < 3:
                continue
            nn = n - 1
            if alpha.denominator == 1:
                lval = Fraction(nn) ** int(alpha) - Fraction(nn - 1) ** int(alpha)
                lt = str(lval) if lval.denominator == 1 else f'{float(lval):.4f}'
            else:
                lval = nn ** float(alpha) - (nn - 1) ** float(alpha)
                lt = f'{lval:.4f}'
            if st['discount'] == 'harmonic':
                thr = Fraction(nn + 1, nn)
            else:
                thr = 1 / Fraction(st['discount'].split(':')[1])
            if abs(float(lval) - float(thr)) < 1e-9:
                raise ValueError(f'window test too close to call for {sid}, n={n}')
            inside = float(lval) <= float(thr)
            fails = b['diagnostics']['gain_dominance_failure']['true']
            comps = b['counts']['comparisons']
            if inside:
                inside_cells += 1
                inside_comps += comps
                inside_fail += fails
            else:
                outside_cells += 1
                outside_failing += 1 if fails else 0
            rows.append([sid, n, lt, float(thr), inside, comps, fails])
            tex.append(f'{setting_tex(sid)} & {n} & ${lt}$ & ${frac_tex(str(thr))}$ & {"yes" if inside else "no"} & '
                       f'{num(comps)} & {num(fails)} \\\\')
    write_csv(csvdir / f'enum_window_{tag}.csv',
              ['setting', 'n', 'L_N', 'threshold', 'inside_window', 'comparisons', 'gain_dominance_failures'], rows)
    table = longtable(
        'lrrrcrr', ['Setting', '$n$', '$L_{N}$', 'threshold', 'inside', 'comparisons', 'gain-dom. failures'], tex,
        'Gain-dominance failures inside and outside the finite-size window of the named-family proposition, for the '
        'convex power quantifiers on all loopless digraphs with 3 to 5 vertices ($N=n-1$). The threshold is $1/\\delta$ '
        'for the exponential discount and $(N+1)/N$ for the harmonic discount; a cell lies inside if $L_{N}$ does '
        'not exceed it. Exponent $\\tfrac32$ uses float scores with tolerance.', 'tab:enum-window')
    return {'WindowCells': num(inside_cells), 'WindowComparisons': num(inside_comps),
            'WindowFailures': num(inside_fail), 'WindowOutsideCells': num(outside_cells),
            'WindowOutsideFailingCells': num(outside_failing)}, table


def rank_extras(T, tag, ps, d, csvdir):
    names = {}
    regime = d['theorem_regime']
    names[f'enum{T}RegimeSettings'] = str(len(regime['settings']))
    names[f'enum{T}RegimeComparisons'] = num(regime['comparisons'])
    names[f'enum{T}RegimeRankFailures'] = num(regime['rank_axiom_failures'])
    names[f'enum{T}RegimeGainFailures'] = num(regime['gain_dominance_failures'])
    names[f'enum{T}RankUnresolved'] = num(sum(s['total']['counts']['comparisons_unresolved'] for s in ps.values()))
    conc = [s for s in ps.values() if s['setting']['concave'] is True]
    names[f'enum{T}ConcaveSettings'] = str(len(conc))
    names[f'enum{T}ConcaveReversals'] = num(sum(s['total']['diagnostics']['reversal']['true'] for s in conc))
    names[f'enum{T}ConcaveAxiom'] = num(sum(s['total']['diagnostics']['rank_axiom_failure']['true'] for s in conc))
    names[f'enum{T}ConcaveThirdPartyAxiom'] = num(
        sum(s['total']['diagnostics_third_party']['rank_axiom_failure']['true'] for s in conc))
    third = [s for s in conc if s['total']['diagnostics_third_party']['rank_axiom_failure']['true']]
    names[f'enum{T}ConcaveEndpointAxiom'] = num(
        sum(s['total']['diagnostics']['rank_axiom_failure']['true']
            - s['total']['diagnostics_third_party']['rank_axiom_failure']['true'] for s in conc))
    names[f'enum{T}ConcaveThirdPartyReversal'] = num(
        sum(s['total']['diagnostics_third_party']['reversal']['true'] for s in conc))
    names[f'enum{T}ConcaveThirdPartyLeadTie'] = num(
        sum(s['total']['diagnostics_third_party']['strict_lead_to_tie']['true'] for s in conc))
    names[f'enum{T}ConcaveThirdPartySettings'] = str(len(third))
    names[f'enum{T}ConcaveThirdPartyVertices'] = str(min(
        (int(n) for s in third for n, b in s['by_n'].items()
         if b['diagnostics_third_party']['rank_axiom_failure']['true']), default=0))
    names[f'enum{T}ConcaveThirdPartySettingList'] = '; '.join(
        setting_tex(s['setting']['setting_id']) for s in third) or 'none'
    names[f'enum{T}RankAxiomUnresolved'] = num(sum(
        s['total']['diagnostics']['rank_axiom_failure']['unresolved'] for s in ps.values()))
    counts = d['graph_counts_by_n']
    top = max(counts, key=int)
    if not all(c['matches_known_class_size'] for c in counts.values() if c['expected_known'] is not None):
        raise SystemExit(f'{T}: graph counts do not match the known class sizes')
    names[f'enum{T}MaxOrder'] = top
    names[f'enum{T}GraphsMaxOrder'] = num(counts[top]['observed'])
    other = [s for s in ps.values() if s['setting']['concave'] is not True]
    names[f'enum{T}NonConcaveSettings'] = str(len(other))
    names[f'enum{T}NonConcaveAxiom'] = num(sum(s['total']['diagnostics']['rank_axiom_failure']['true']
                                               for s in other))
    names[f'enum{T}NonConcaveThirdPartyAxiom'] = num(
        sum(s['total']['diagnostics_third_party']['rank_axiom_failure']['true'] for s in other))
    names[f'enum{T}ConcaveStrictRank'] = num(sum(s['total']['diagnostics']['strict_rank_failure']['true']
                                                  for s in conc))
    names[f'enum{T}ConcaveStrictRankQuantifiers'] = ', '.join(sorted({
        quant_tex(s['setting']['quantifier']) for s in conc
        if s['total']['diagnostics']['strict_rank_failure']['true']})) or 'none'
    names.update(group_extras(T, ps))
    if T == 'Digraphs':
        w, table = window_check(ps, csvdir, tag)
        names.update({f'enum{T}{k}': v for k, v in w.items()})
        names['enumWindowTable'] = table
    else:
        names.update({f'enum{T}{k}': '0' for k in ('WindowCells', 'WindowComparisons', 'WindowFailures',
                                                    'WindowOutsideCells', 'WindowOutsideFailingCells')})
    return names


def enum_rank(T, tag, desc, d, csvdir):
    ps = d['per_setting']
    n_min, n_max = d['run']['n_min'], d['run']['n_max']
    names = {}
    by_cell = {(s['setting']['quantifier'], s['setting']['discount']): s for s in ps.values()}
    qs = quant_rows(ps)
    has_float = any(s['arithmetic'] != 'exact-rational' for s in ps.values())
    gcounts = d['graph_counts_by_n']
    graphs_total = sum(v['observed'] for v in gcounts.values())
    comps_total = sum(v['comparisons'] for v in gcounts.values())
    directed = T == 'Digraphs'
    unit = 'arcs' if directed else 'edges'
    flag = r'$^{f}$'

    rows, rows_n, rows_w = [], [], []
    for sid, s in ps.items():
        t, dg, st = s['total'], s['total']['diagnostics'], s['setting']
        rows.append([T, sid, st['quantifier'], st['p'] if st['p'] is not None else '', st['discount'],
                     s['arithmetic'], s['theorem_applies'], t['counts']['comparisons'], t['counts']['rank_eligible'],
                     t['counts']['comparisons_unresolved']] + [dg[x]['true'] for x in sc.DIAGS] +
                    [100 * (t['rates'][x]['per_comparison'] or 0) for x in sc.FAILURE_DIAGS])
        for n, b in s['by_n'].items():
            rows_n.append([T, sid, n, b['counts']['graphs'], b['counts']['comparisons'], b['counts']['rank_eligible'],
                           b['counts']['comparisons_unresolved']] + [b['diagnostics'][x]['true'] for x in sc.DIAGS])
        for diag, w in s['minimum_witnesses'].items():
            for n, x in w['by_n'].items():
                rows_w.append([T, sid, diag, n, x['size'], x['graph'], x['event'][0], x['event'][1], x['competitor'],
                               x['scores']['y_before'], x['scores']['z_before'], x['scores']['y_after'],
                               x['scores']['z_after']])
    write_csv(csvdir / f'enum_rank_{tag}_by_setting.csv',
              ['class', 'setting', 'quantifier', 'p', 'discount', 'arithmetic', 'theorem_regime', 'comparisons',
               'rank_eligible', 'unresolved_comparisons'] + list(sc.DIAGS) + [f'rate_pct_{x}' for x in sc.FAILURE_DIAGS],
              rows)
    write_csv(csvdir / f'enum_rank_{tag}_by_n.csv',
              ['class', 'setting', 'n', 'graphs', 'comparisons', 'rank_eligible', 'unresolved_comparisons']
              + list(sc.DIAGS), rows_n)
    write_csv(csvdir / f'enum_witnesses_{tag}.csv',
              ['class', 'setting', 'diagnostic', 'n', 'arcs_or_edges', 'graph_code', 'event_x', 'event_y',
               'competitor', 'y_before', 'z_before', 'y_after', 'z_after'], rows_w)

    cov = [f'{n} & {num(v["observed"])} & {num(v["absent_pairs"])} & {num(v["comparisons"])} & '
           f'{"yes" if v["matches_known_class_size"] else "no"} \\\\' for n, v in gcounts.items()]
    names[f'enumCoverageTable{T}'] = tabular(
        'rrrrc', ['$n$', 'graphs', 'absent arcs' if directed else 'absent pairs', 'comparisons', 'class size'], cov,
        f'Exhaustive coverage of {desc} with {n_min} to {n_max} vertices, up to isomorphism (generated with nauty). '
        f'Comparisons are graph--{"arc" if directed else "edge"}--competitor triples and are the same for every '
        f'setting. The last column states that the number of graphs equals the published class size (OEIS).',
        f'tab:enum-coverage-{tag}')

    body = []
    for q in qs:
        cells = []
        for did in sc.DISCOUNT_ORDER:
            s = by_cell.get((q, did))
            if s is None:
                cells.append('--')
                continue
            tt = s['total']
            rev, rate = tt['diagnostics']['reversal'], tt['rates']['reversal']['per_comparison']
            cell = f'{num(rev["true"])} ({pct(rate)}\\%)' if rev['true'] else '0'
            if tt['counts']['comparisons_unresolved']:
                cell += r'$^{\dagger}$'
            if s['arithmetic'] != 'exact-rational':
                cell += flag
            cells.append(cell)
        body.append(f'{quant_tex(q)} & ' + ' & '.join(cells) + ' \\\\')
    notes = ''
    if has_float:
        notes = FLOAT_NOTE
        if any(s['total']['counts']['comparisons_unresolved'] for s in ps.values()):
            notes += (r' $^{\dagger}$ Some comparisons are unresolved and are counted as non-failures; the count is '
                      r'a lower bound.')
    regime = d['theorem_regime']
    if directed:
        thm = (f' In the theorem regime (concave $\\quant$, convex $\\disc$; {regime["units"]} shard--setting units, '
               f'{num(regime["comparisons"])} comparisons) there are {regime["rank_axiom_failures"]} rank-axiom '
               f'failures and {regime["gain_dominance_failures"]} gain-dominance failures.')
    else:
        thm = (' The single-arc theorem is not applied to undirected edge additions, which add two arcs; the '
               'counts are data.')
    names[f'enumReversalTable{T}'] = tabular(
        'lcccc', ['Quantifier'] + [DISC_TEX[x] for x in sc.DISCOUNT_ORDER], body,
        f'Reversals ($\\score{{y}}\\ge\\score{{z}}$ and $\\scoreP{{y}}<\\scoreP{{z}}$) among all {num(comps_total)} '
        f'comparisons on {num(graphs_total)} {desc} with {n_min} to {n_max} vertices: count and share of the '
        f'comparisons. Exhaustive within this class; every graph is counted once.{thm}{notes}',
        f'tab:enum-reversal-{tag}', stretch='1.15')

    body = []
    for q in qs:
        s = by_cell.get((q, 'harmonic'))
        if s is not None:
            dg = s['total']['diagnostics']
            body.append(f'{quant_tex(q)} & ' + ' & '.join(num(dg[x]['true']) for x in sc.FAILURE_DIAGS) + ' \\\\')
    names[f'enumDiagnosticsTable{T}'] = tabular(
        'lrrrrr', ['Quantifier', 'reversal', 'lead$\\to$tie', 'rank-axiom', 'strict-rank', 'gain-dom.'], body,
        f'Counts of each failure type for the harmonic discount over the same {num(comps_total)} comparisons as in '
        f'\\cref{{tab:enum-reversal-{tag}}}. Rank-axiom failures are reversals plus strict leads that become ties; '
        f'strict-rank failures also count ties that stay ties; gain dominance is unconditional. Other discounts are '
        f'in the supplementary data.' + (' The fractional-power rows use float scores with tolerance $10^{-9}$.' if has_float else ''),
        f'tab:enum-diagnostics-{tag}')

    for diag, nm, lab, what in (('reversal', 'WitnessTable', 'reversal', 'reversal'),
                                ('rank_axiom_failure', 'WitnessAxiomTable', 'axiom',
                                 'rank-axiom failure (reversal or strict lead to tie)')):
        body = []
        for q in qs:
            cells = []
            for did in sc.DISCOUNT_ORDER:
                s = by_cell.get((q, did))
                w = None if s is None else s['minimum_witnesses'][diag]['smallest_by_vertices']
                cells.append('--' if w is None else f'{w["n"]}\\,/\\,{w["size"]}' +
                             (flag if s['arithmetic'] != 'exact-rational' else ''))
            body.append(f'{quant_tex(q)} & ' + ' & '.join(cells) + ' \\\\')
        names[f'enum{nm}{T}'] = tabular(
            'lcccc', ['Quantifier'] + [DISC_TEX[x] for x in sc.DISCOUNT_ORDER], body,
            f'Smallest {what} in the exhaustive class of {desc} with at most {n_max} vertices: vertices\\,/\\,{unit}, '
            f'fewest vertices first and then fewest {unit}. A dash means that no graph in the class fails.'
            + (FLOAT_NOTE if has_float else ''), f'tab:enum-witness-{lab}-{tag}')

    drows = []
    for sid, s in ps.items():
        exact = s['arithmetic'] == 'exact-rational'
        rev = s['minimum_witnesses']['reversal']['smallest_by_vertices']
        for diag, short in (('reversal', 'reversal'), ('rank_axiom_failure', 'axiom')):
            w = s['minimum_witnesses'][diag]['smallest_by_vertices']
            if w is None or (diag == 'rank_axiom_failure' and w == rev):
                continue
            if diag == 'reversal' and w == s['minimum_witnesses']['rank_axiom_failure']['smallest_by_vertices']:
                short = 'both'
            v = w['scores']
            drows.append(f'{setting_tex(sid)} & {short} & {w["n"]} & {w["size"]} & {code(w["graph"])} & '
                         f'${w["event"][0]}{{\\to}}{w["event"][1]}$ & {w["competitor"]} & '
                         f'{score_tex(v["y_before"], exact)} & {score_tex(v["z_before"], exact)} & '
                         f'{score_tex(v["y_after"], exact)} & {score_tex(v["z_after"], exact)} \\\\')
    if not drows:
        drows = ['\\multicolumn{11}{c}{no failure in this class} \\\\']
    names[f'enumWitnessDetailTable{T}'] = longtable(
        'llrrllrllll', ['Setting', 'type', '$n$', unit, 'code', 'added', '$z$', '$C(y)$', '$C(z)$', "$C'(y)$",
                        "$C'(z)$"], drows,
        f'Smallest failing graph per setting in the class of {desc} up to {n_max} vertices, with its '
        f'{"digraph6" if directed else "graph6"} code, the added {"arc" if directed else "edge"} $x\\to y$, the '
        f'competitor $z$ and the scores before and after; \\textit{{both}} means that the same graph is the smallest reversal and '
        f'the smallest rank-axiom failure. Exact fractions for exact settings, six significant '
        f'digits for float-scored settings.', f'tab:enum-witness-detail-{tag}')

    series = []
    for i, did in enumerate(sc.DISCOUNT_ORDER):
        pts = sorted((st['setting']['p'], 100 * (st['total']['rates']['reversal']['per_comparison'] or 0))
                     for st in ps.values() if st['setting']['family'] == 'power' and st['setting']['discount'] == did)
        series.append(addplot(pts, i, DISC_NAME[did]))
    top = max([100 * (st['total']['rates']['reversal']['per_comparison'] or 0) for st in ps.values()
               if st['setting']['family'] == 'power'] + [0.0])
    axis = ('\\begin{axis}[' + axis_options('exponent $p$ of $r^{p}$', 'reversals per 100 comparisons',
                                            f',legend pos=north west,ymin=0,ymax={1.08 * top if top else 1:.6g}')
            + ']\n' + '\n'.join(series) + '\n\\end{axis}')
    names[f'enumReversalPlot{T}'] = figure(
        axis, f'Reversal rate of the power quantifiers $r^{{p}}$ over all {num(comps_total)} comparisons on {desc} '
        f'with {n_min} to {n_max} vertices, by discount. Exhaustive, no sampling. Fractional exponents use float '
        f'scores with tolerance.', f'fig:enum-reversal-{tag}')

    names[f'enum{T}Graphs'] = num(graphs_total)
    names[f'enum{T}Comparisons'] = num(comps_total)
    names[f'enum{T}Settings'] = str(len(ps))
    names[f'enum{T}ReversalSettings'] = str(sum(1 for s in ps.values() if s['total']['diagnostics']['reversal']['true']))
    names[f'enum{T}Reversals'] = num(sum(s['total']['diagnostics']['reversal']['true'] for s in ps.values()))
    names[f'enum{T}RegimeUnits'] = num(regime['units'])
    names[f'enum{T}RegimeFailures'] = num(regime['rank_axiom_failures'] + regime['gain_dominance_failures'])
    names.update(rank_extras(T, tag, ps, d, csvdir))
    return names


def expr_extras(T, ps, d):
    names = {}
    graphs = sum(v['observed'] for v in d['graph_counts_by_n'].values())
    names[f'enum{T}ExprGraphs'] = num(graphs)
    names[f'enum{T}ExprSettings'] = str(len(ps))
    free = {sid: s['classes']['free']['total']['separated'] for sid, s in ps.items()}
    nonneg = {sid: s['classes']['nonnegative']['total']['separated'] for sid, s in ps.items()}
    names[f'enum{T}ExprSeparatedSettings'] = str(sum(1 for v in free.values() if v))
    names[f'enum{T}ExprSeparatedSettingsNonneg'] = str(sum(1 for v in nonneg.values() if v))
    names[f'enum{T}ExprSeparatedNonneg'] = num(sum(nonneg.values()))
    ws = [s['classes'][cl]['smallest_by_vertices'] for s in ps.values() for cl in ('free', 'nonnegative')]
    best = min(((w['n'], w['size']) for w in ws if w), default=None)
    names[f'enum{T}ExprMinVertices'] = str(best[0]) if best else r'\textit{none}'
    names[f'enum{T}ExprMinEdges'] = str(best[1]) if best else r'\textit{none}'
    conc = [sid for sid, s in ps.items() if s['setting']['concave'] is True]
    names[f'enum{T}ExprConcaveSettings'] = str(len(conc))
    names[f'enum{T}ExprConcaveSeparated'] = num(sum(free[s] + nonneg[s] for s in conc))
    top = max(free.values(), default=0)
    names[f'enum{T}ExprMaxCount'] = num(top)
    names[f'enum{T}ExprMaxPercent'] = pct(top / graphs if graphs else 0, 1)
    return names


def enum_expr(T, tag, desc, d, csvdir):
    ps = d['per_setting']
    n_max = d['run']['n_max']
    names = {}
    by_cell = {(s['setting']['quantifier'], s['setting']['discount']): s for s in ps.values()}
    qs = quant_rows(ps)
    directed = T == 'Digraphs'
    unit = 'arcs' if directed else 'edges'
    tot = d['totals_over_settings']
    graphs = sum(v['observed'] for v in d['graph_counts_by_n'].values())
    lc = d['linear_control']
    rows, rows_n = [], []
    for sid, s in ps.items():
        for cl in ('free', 'nonnegative'):
            c = s['classes'][cl]
            t, w = c['total'], c['smallest_by_vertices']
            rows.append([T, sid, s['setting']['quantifier'], s['setting']['discount'], s['linear_control'], cl,
                         t['graphs'], t['reproducible'], t['separated'], t['unresolved'],
                         '' if t['separated_fraction'] is None else t['separated_fraction'],
                         w['n'] if w else '', w['size'] if w else '', w['graph'] if w else ''])
            for n, b in c['by_n'].items():
                rows_n.append([T, sid, cl, n, b['graphs'], b['reproducible'], b['separated'], b['unresolved']])
    write_csv(csvdir / f'enum_expressivity_{tag}.csv',
              ['class', 'setting', 'quantifier', 'discount', 'linear_control', 'weight_class', 'graphs',
               'reproducible', 'separated', 'unresolved', 'separated_fraction', 'witness_n', 'witness_arcs_or_edges',
               'witness_code'], rows)
    write_csv(csvdir / f'enum_expressivity_{tag}_by_n.csv',
              ['class', 'setting', 'weight_class', 'n', 'graphs', 'reproducible', 'separated', 'unresolved'], rows_n)

    body = []
    for q in qs:
        cells = []
        for did in sc.DISCOUNT_ORDER:
            s = by_cell.get((q, did))
            cells.append('--' if s is None else f'{s["classes"]["free"]["total"]["separated"]}\\,/\\,'
                                                f'{s["classes"]["nonnegative"]["total"]["separated"]}')
        body.append(f'{quant_tex(q)}{" (linear control)" if q == "power:1" else ""} & ' + ' & '.join(cells) + ' \\\\')
    names[f'enumExpressivityTable{T}'] = tabular(
        'lcccc', ['Quantifier'] + [DISC_TEX[x] for x in sc.DISCOUNT_ORDER], body,
        f'Graphs among all {num(graphs)} {desc} with at most {n_max} vertices whose score ranking has an exact dual '
        f'certificate that no linear cumulative-reach score reproduces it: free-sign\\,/\\,nonnegative weights. The '
        f'linear control $r^{{1}}$ has {lc["separated_free"] + lc["separated_nonnegative"]} separations. Unresolved '
        f'graphs over all settings: {tot["free"]["unresolved"]} (free), {tot["nonnegative"]["unresolved"]} '
        f'(nonnegative); an unresolved graph is never counted as separated.',
        f'tab:enum-expressivity-{tag}', stretch='1.1')

    body = []
    for q in qs:
        cells = []
        for did in sc.DISCOUNT_ORDER:
            s = by_cell.get((q, did))
            parts = []
            for cl in ('free', 'nonnegative'):
                w = None if s is None else s['classes'][cl]['smallest_by_vertices']
                parts.append('--' if w is None else f'{w["n"]},{w["size"]}')
            cells.append('\\,/\\,'.join(parts))
        body.append(f'{quant_tex(q)} & ' + ' & '.join(cells) + ' \\\\')
    names[f'enumExpressivityWitnessTable{T}'] = tabular(
        'lcccc', ['Quantifier'] + [DISC_TEX[x] for x in sc.DISCOUNT_ORDER], body,
        f'Smallest certified separating graph in the class of {desc} up to {n_max} vertices, written as '
        f'vertices,{unit} for free-sign\\,/\\,nonnegative weights; fewest vertices first. A dash means that no graph '
        f'of the class is separated.', f'tab:enum-expressivity-witness-{tag}')

    drows = []
    for sid, s in ps.items():
        for cl in ('free', 'nonnegative'):
            w = s['classes'][cl]['smallest_by_vertices']
            if w is None:
                continue
            lam = ', '.join(f'${frac_tex(x)}$' for x in w['lambda'] if Fraction(x) != 0)
            drows.append(f'{setting_tex(sid)} & {"free" if cl == "free" else "nonneg."} & {w["n"]} & {w["size"]} & '
                         f'{code(w["graph"])} & {len(w["rows"])} & {lam} \\\\')
    if not drows:
        drows = ['\\multicolumn{7}{c}{no separated graph in this class} \\\\']
    names[f'enumExpressivityDetailTable{T}'] = longtable(
        'llrrlrl', ['Setting', 'weights', '$n$', unit, 'code', 'rows', 'nonzero $\\lambda$'], drows,
        f'Smallest separated graph per setting and weight class ({desc}, up to {n_max} vertices), with the number of '
        f'preference rows and the nonzero entries of the exact Farkas multiplier. Rows, reach profiles and exact '
        f'scores are in the supplementary data.', f'tab:enum-expressivity-detail-{tag}')
    names[f'enum{T}Separated'] = num(tot['free']['separated'])
    names[f'enum{T}Unresolved'] = num(tot['free']['unresolved'] + tot['nonnegative']['unresolved'])
    names[f'enum{T}LinearControlSeparated'] = str(lc['separated_free'] + lc['separated_nonnegative'])
    names.update(expr_extras(T, ps, d))
    return names


# ---------------------------------------------------------------- sampling

SAMPLING_GROUPS = tuple((g, m) for g, m in GROUPS if g in ('Linear', 'PowTwo', 'PowFour', 'Most', 'Ramp'))
SAMPLING_ORDERS = ('Pooled', 'NSmall', 'NMid', 'NLarge')
SAMPLING_NAMES = ([f'samplingReversal{k}{e}' for e in ('Arc', 'Edge') for k in ('Table', 'ByNTable', 'Plot')]
                  + ['samplingGraphs', 'samplingDuplicates', 'samplingRegimeGraphs', 'samplingRegimeFailures',
                     'samplingUnresolvedFraction', 'samplingArcGraphs', 'samplingEdgeGraphs', 'samplingRegimeSettings',
                     'samplingRegimeComparisons', 'samplingRegimeUnresolved', 'samplingRegimeUpper',
                     'samplingOrders', 'samplingReplicates', 'samplingVariants', 'samplingUnresolvedComparisons',
                     'samplingWindowInside', 'samplingWindowCells']
                  + [f'sampling{e}{g}Harmonic{o}' for e in ('Arc', 'Edge') for g, _ in SAMPLING_GROUPS
                     for o in SAMPLING_ORDERS])


def regime_ids_all(d):
    return [s['setting_id'] if isinstance(s, dict) else s for s in d['settings']]


def sampling(d, csvdir):
    names = {}
    ev_desc = {'arc': 'single-arc additions on sampled digraphs', 'edge': 'undirected edge additions on sampled graphs'}
    rows = []
    for level in ('by_evaluator', 'by_evaluator_n', 'by_model_policy_n'):
        for e in d[level]:
            st = sc.parse_setting(e['setting'])
            for diag in sc.FAILURE_DIAGS:
                x = e['diagnostics'][diag]
                rows.append([level] + [e.get(k, '') for k in ('evaluator', 'model', 'policy', 'n')] +
                            [e['setting'], st['quantifier'], '' if st['p'] is None else st['p'], st['discount'], diag,
                             e['graphs'], x['graphs_with'], x['graph_fraction'], x['clopper_pearson95'][0],
                             x['clopper_pearson95'][1], x['wilson95'][0], x['wilson95'][1], e['comparisons'],
                             x['failure_comparisons'], x['comparison_rate'], e['unresolved_comparison_fraction']])
    write_csv(csvdir / 'sampling_graph_fractions.csv',
              ['level', 'evaluator', 'model', 'policy', 'n', 'setting', 'quantifier', 'p', 'discount', 'diagnostic',
               'graphs', 'graphs_with_failure', 'graph_fraction', 'cp95_low', 'cp95_high', 'wilson95_low',
               'wilson95_high', 'comparisons', 'failure_comparisons', 'comparison_rate',
               'unresolved_comparison_fraction'], rows)
    ns = sorted({e['n'] for e in d['by_evaluator_n']})
    for e_key, E in (('arc', 'Arc'), ('edge', 'Edge')):
        pooled = {e['setting']: e for e in d['by_evaluator'] if e['evaluator'] == e_key}
        by_en = {(e['n'], e['setting']): e for e in d['by_evaluator_n'] if e['evaluator'] == e_key}
        if not pooled:
            for k in ('Table', 'ByNTable', 'Plot'):
                names[f'samplingReversal{k}{E}'] = r'\textit{(no samples of this kind)}'
            continue
        qs = sorted({sc.parse_setting(s)['quantifier'] for s in pooled}, key=sc.quantifier_sort_key)
        gr = sorted({e['graphs'] for e in pooled.values()})
        body = []
        for q in qs:
            cells = []
            for did in sc.DISCOUNT_ORDER:
                e = pooled.get(f'Q={q};g={did}')
                if e is None:
                    cells.append('--')
                    continue
                cell = pct(e['diagnostics']['reversal']['graph_fraction'], 1)
                cells.append(cell + (r'$^{\dagger}$' if e['unresolved_comparisons'] else ''))
            body.append(f'{quant_tex(q)} & ' + ' & '.join(cells) + ' \\\\')
        n_set = ','.join(map(str, ns))
        names[f'samplingReversalTable{E}'] = tabular(
            'lcccc', ['Quantifier'] + [DISC_TEX[x] for x in sc.DISCOUNT_ORDER], body,
            f'Percentage of sampled graphs with at least one reversal under {ev_desc[e_key]}, pooled over models, '
            f'parameters and orders $n\\in\\{{{n_set}\\}}$ ({num(gr[0])}{"" if len(gr) == 1 else "--" + num(gr[-1])} '
            f'graphs per entry after removing repeated labelled graphs). The graph is the unit of replication; '
            f'intervals are in \\cref{{tab:sampling-byn-{e_key}}}. $^{{\\dagger}}$ Fractional power with unresolved '
            f'comparisons (counted as non-failures).', f'tab:sampling-reversal-{e_key}', stretch='1.1')
        any_setting = next(iter(pooled))
        per_n = ', '.join(f'$n={n}$: {num(by_en[(n, any_setting)]["graphs"])}' for n in ns if (n, any_setting) in by_en)
        body = []
        for q in qs:
            cells = []
            for n in ns:
                e = by_en.get((n, f'Q={q};g=harmonic'))
                if e is None:
                    cells.append('--')
                    continue
                x = e['diagnostics']['reversal']
                cells.append(f'{pct(x["graph_fraction"], 1)} [{pct(x["clopper_pearson95"][0], 1)}, '
                             f'{pct(x["clopper_pearson95"][1], 1)}]')
            body.append(f'{quant_tex(q)} & ' + ' & '.join(cells) + ' \\\\')
        names[f'samplingReversalByNTable{E}'] = tabular(
            'l' + 'c' * len(ns), ['Quantifier'] + [f'$n={n}$' for n in ns], body,
            f'Percentage of sampled graphs with at least one reversal, harmonic discount, {ev_desc[e_key]}, with the '
            f'exact Clopper--Pearson 95\\% interval over graphs in brackets. Graphs per column: {per_n}.',
            f'tab:sampling-byn-{e_key}', size='footnotesize', stretch='1.1')
        axes = []
        for j, n in enumerate(ns):
            series = []
            for i, did in enumerate(sc.DISCOUNT_ORDER):
                pts = sorted((sc.parse_setting(sid)['p'], 100 * e['diagnostics']['reversal']['graph_fraction'])
                             for (nn, sid), e in by_en.items()
                             if nn == n and sc.parse_setting(sid)['family'] == 'power'
                             and sc.parse_setting(sid)['discount'] == did)
                series.append(addplot(pts, i, DISC_NAME[did] if j == 0 else None))
            opts = (f'width=0.34\\linewidth,height=4.6cm,xmode=log,xlabel={{$p$}},ymin=0,ymax=100,'
                    f'at={{({j * 0.335:.3f}\\linewidth,0)}},anchor=south west,title={{$n={n}$}},'
                    f'title style={{font=\\small}},tick label style={{font=\\tiny}},label style={{font=\\scriptsize}},'
                    f'grid=both,grid style={{gray!20}},'
                    + ('ylabel={graphs with a reversal (\\%)},legend style={font=\\tiny,draw=none,fill=none},'
                       'legend pos=north west' if j == 0 else 'yticklabels={}'))
            axes.append(f'\\begin{{axis}}[{opts}]\n' + '\n'.join(series) + '\n\\end{axis}')
        names[f'samplingReversalPlot{E}'] = figure(
            '\n'.join(axes), f'Fraction of sampled graphs with at least one reversal for the power quantifiers '
            f'$r^{{p}}$ under {ev_desc[e_key]}, by order $n$ and discount. Each point pools all sampled models and '
            f'parameters; the graph is the unit of replication (intervals: \\cref{{tab:sampling-byn-{e_key}}} and the '
            f'supplementary data).', f'fig:sampling-reversal-{e_key}')
    r = d['theorem_regime']
    names['samplingGraphs'] = num(d['dedup']['unique_rows'] // max(1, len(d['settings'])))
    names['samplingDuplicates'] = num(d['dedup']['duplicates_skipped'])
    names['samplingRegimeGraphs'] = num(r.get('graphs', 0))
    names['samplingRegimeFailures'] = num(r.get('rank_axiom_failures', 0) + r.get('gain_dominance_failures', 0))
    comps = sum(e['comparisons'] for e in d['by_evaluator'])
    unres = sum(e['unresolved_comparisons'] for e in d['by_evaluator'])
    names['samplingUnresolvedFraction'] = pct(unres / comps if comps else 0, 3) + '\\%'
    names['samplingUnresolvedComparisons'] = num(unres)
    arc = [e for e in d['by_evaluator'] if e['evaluator'] == 'arc']
    edge = [e for e in d['by_evaluator'] if e['evaluator'] == 'edge']
    names['samplingArcGraphs'] = num(arc[0]['graphs']) if arc else '0'
    names['samplingEdgeGraphs'] = num(edge[0]['graphs']) if edge else '0'
    regime_ids = [e['setting'] for e in arc if (lambda st: st['concave'] is True)(sc.parse_setting(e['setting']))]
    names['samplingRegimeSettings'] = str(len(regime_ids))
    names['samplingRegimeComparisons'] = num(r.get('comparisons', 0))
    names['samplingRegimeUnresolved'] = num(r.get('unresolved_comparisons', 0))
    names['samplingRegimeUpper'] = pct(max((e['diagnostics']['reversal']['clopper_pearson95'][1] for e in arc
                                            if e['setting'] in regime_ids), default=0), 2)
    ords = sorted({c['n'] for c in d['by_evaluator_n']})
    cells = inside = 0
    for sid in regime_ids_all(d):
        st = sc.parse_setting(sid)
        if st['family'] != 'power' or st['p'] <= 1:
            continue
        for n in ords:
            nn, a = n - 1, st['p']
            lval = nn ** a - (nn - 1) ** a
            thr = (nn + 1) / nn if st['discount'] == 'harmonic' else 1 / float(Fraction(st['discount'].split(':')[1]))
            cells += 1
            inside += lval <= thr
    names['samplingWindowCells'], names['samplingWindowInside'] = str(cells), str(inside)
    names['samplingOrders'] = ', '.join(map(str, ords[:-1])) + (' and ' if len(ords) > 1 else '') + str(ords[-1])
    names['samplingReplicates'] = str(sorted({x['graphs'] for x in d['designs']})[0])
    names['samplingVariants'] = str(len({(c['model'], json.dumps(c['params'], sort_keys=True), c.get('policy'))
                                         for c in d['cells']}))
    for e_key, E in (('arc', 'Arc'), ('edge', 'Edge')):
        pooled = {e['setting']: e for e in d['by_evaluator'] if e['evaluator'] == e_key}
        by_en = {(e['n'], e['setting']): e for e in d['by_evaluator_n'] if e['evaluator'] == e_key}
        for g, match in SAMPLING_GROUPS:
            ids = [sid for sid in pooled if match(sc.parse_setting(sid)) and sid.endswith(';g=harmonic')]
            sid = ids[0] if ids else None
            names[f'sampling{E}{g}HarmonicPooled'] = (
                pct(pooled[sid]['diagnostics']['reversal']['graph_fraction'], 1) if sid else '--')
            for tag, n in zip(SAMPLING_ORDERS[1:], ords):
                e = by_en.get((n, sid))
                names[f'sampling{E}{g}Harmonic{tag}'] = pct(e['diagnostics']['reversal']['graph_fraction'], 1) if e else '--'
    return names


# ---------------------------------------------------------------- pilot

PILOT_NAMES = ['pilotTable', 'pilotUnits', 'pilotGraphs', 'pilotDuplicates', 'pilotSettings', 'pilotComparisons',
               'pilotRegimeSettings', 'pilotRegimeUnits', 'pilotRegimeComparisons', 'pilotRegimeRankFailures',
               'pilotRegimeGainFailures', 'pilotRegimeViolations', 'pilotRegimeStrictRank',
               'pilotRegimeStrictRankSettings', 'pilotRegimeStrictRankQuantifier']


def pilot(d, csvdir):
    ps = d['per_setting']
    names = {}
    regime = [s for s in ps.values() if s['theorem_applies_units'] > 0]
    n_settings = len(ps)
    units = d['unique_units']
    names['pilotUnits'] = num(units)
    names['pilotGraphs'] = num(units // n_settings)
    names['pilotDuplicates'] = num(d['duplicate_units_skipped'])
    names['pilotSettings'] = str(n_settings)
    names['pilotComparisons'] = num(sum(s['comparisons'] for s in ps.values()))
    names['pilotRegimeSettings'] = str(len(regime))
    names['pilotRegimeUnits'] = num(sum(s['units'] for s in regime))
    names['pilotRegimeComparisons'] = num(sum(s['comparisons'] for s in regime))
    names['pilotRegimeRankFailures'] = num(sum(s['rank_axiom_failure'] for s in regime))
    names['pilotRegimeGainFailures'] = num(sum(s['gain_dominance_failure'] for s in regime))
    names['pilotRegimeViolations'] = num(sum(s['theorem_violations'] for s in regime))
    names['pilotRegimeStrictRank'] = num(sum(s['strict_rank_failure'] for s in regime))
    strict = [sid for sid, s in ps.items() if s['theorem_applies_units'] > 0 and s['strict_rank_failure']]
    names['pilotRegimeStrictRankSettings'] = str(len(strict))
    names['pilotRegimeStrictRankQuantifier'] = ', '.join(sorted({quant_tex(sc.parse_setting(x)['quantifier'])
                                                                  for x in strict}))
    by_q = {}
    for sid, s in ps.items():
        by_q.setdefault(sc.parse_setting(sid)['quantifier'], []).append((sid, s))
    rows, body = [], []
    for q in sorted(by_q, key=sc.quantifier_sort_key):
        ss = [s for _, s in by_q[q]]
        agg = {k: sum(s[k] for s in ss) for k in ('comparisons', 'reversal', 'strict_lead_to_tie',
                                                   'gain_dominance_failure', 'strict_rank_failure')}
        st = sc.parse_setting(by_q[q][0][0])
        frac = st['family'] == 'power' and Fraction(st['p_str']).denominator != 1
        rows.append([q, len(ss), sum(s['units'] for s in ss), agg['comparisons'], agg['reversal'],
                     agg['strict_lead_to_tie'], agg['gain_dominance_failure'], agg['strict_rank_failure']])
        body.append(f'{quant_tex(q)}{r"$^{f}$" if frac else ""} & {num(agg["comparisons"])} & {num(agg["reversal"])} '
                    f'& {num(agg["strict_lead_to_tie"])} & {num(agg["gain_dominance_failure"])} & '
                    f'{num(agg["strict_rank_failure"])} \\\\')
    write_csv(csvdir / 'pilot_by_quantifier.csv',
              ['quantifier', 'settings', 'units', 'comparisons', 'reversal', 'strict_lead_to_tie',
               'gain_dominance_failure', 'strict_rank_failure'], rows)
    names['pilotTable'] = tabular(
        'lrrrrr', ['Quantifier', 'comparisons', 'reversal', 'lead$\\to$tie', 'gain-dom.', 'strict-rank'], body,
        f'Pilot search over {num(units)} graph--setting units: counts of each failure type over all comparisons, '
        f'pooled over the four discounts of each quantifier. Strict-rank failures count leads that become ties and '
        f'ties that stay ties. $^{{f}}$ Float scores with tolerance $10^{{-9}}$ (fractional powers); not an exact '
        f'certificate.', 'tab:pilot')
    return names


# ---------------------------------------------------------------- or-like certificates

ORLIKE_NAMES = ['orlikeTable', 'orlikeRampWitnesses', 'orlikeRampMinVertices', 'orlikeRampMaxVertices',
                'orlikeSqrtVertices', 'orlikeSqrtArcs', 'orlikeSqrtWidth', 'orlikeSqrtGap']


def sci(x):
    mant, exp = f'{x:.1e}'.split('e')
    return rf'${mant}\times10^{{{int(exp)}}}$'


def orlike(d, csvdir):
    names = {}
    rows, body = [], []
    for r in d['ramp']:
        w, disc = r['witness'], r['discount']
        dtxt = 'harmonic' if disc['family'] == 'harmonic' else DISC_TEX['exp:' + disc['delta']]
        sc_ = w['scores']
        order = ' > '.join(k for k, _ in sorted(((k, Fraction(v)) for k, v in sc_.items()), key=lambda kv: -kv[1]))
        ab = ' '.join(f'({a},{b})' for a, b in w['ab'])
        rows.append([disc.get('delta', 'harmonic'), w['n'], len(w['arcs']), ab, sc_['x'], sc_['m'], sc_['y'],
                     w['free_sign_alternative_checked']])
        body.append(f'{dtxt} & {w["n"]} & {len(w["arcs"])} & {ab} & ${frac_tex(sc_["x"])}$ & ${frac_tex(sc_["m"])}$ '
                    f'& ${frac_tex(sc_["y"])}$ \\\\')
        if sc_['m'] and not (Fraction(sc_['m']) > Fraction(sc_['x']) and Fraction(sc_['m']) > Fraction(sc_['y'])):
            raise ValueError(f'ramp witness {dtxt}: m is not strictly above both ends')
    write_csv(csvdir / 'orlike_ramp_witnesses.csv',
              ['discount', 'n', 'arcs', 'ab_x_m_y', 'score_x', 'score_m', 'score_y', 'free_sign_alternative_checked'],
              rows)
    thr = Fraction(d['ramp'][0]['quantifier']['threshold'])
    names['orlikeTable'] = tabular(
        'lrrcccc', ['Discount', '$n$', 'arcs', '$(a_v,b_v)$ for $x,m,y$', '$C(x)$', '$C(m)$', '$C(y)$'], body,
        f'Exact-rational or-like witnesses for the ramp quantifier $\\min(r/{frac_tex(str(thr))},1)$: directed '
        f'disconnected graphs of the construction of the separation theorem whose midpoint $m$ scores strictly above '
        f'both endpoints, with exact rational scores. $(a_v,b_v)$ is the number of sources at distance one and the '
        f'total number of sources of each label.', 'tab:orlike', size='footnotesize')
    ns = [r['witness']['n'] for r in d['ramp']]
    names['orlikeRampWitnesses'] = str(len(ns))
    names['orlikeRampMinVertices'] = str(min(ns))
    names['orlikeRampMaxVertices'] = str(max(ns))
    sq = d['sqrt']
    names['orlikeSqrtVertices'] = str(sq['n'])
    names['orlikeSqrtArcs'] = str(sq['arcs'])
    enc = {k: [Fraction(x) for x in v] for k, v in sq['harmonic_score_x2_enclosures'].items()}
    names['orlikeSqrtWidth'] = sci(float(max(hi - lo for lo, hi in enc.values())))
    gap = enc['m'][0] - max(enc['x'][1], enc['y'][1])
    if not (gap > 0 and sq['m_strictly_above_both'] and sq['free_sign_alternative_checked']):
        raise ValueError('sqrt witness not verified')
    names['orlikeSqrtGap'] = f'{float(gap):.4f}'
    return names

# ---------------------------------------------------------------- public graphs

PUBLIC_NAMES = ['publicGraphsTable', 'publicTauLinearTable', 'publicTauHighTable', 'publicTieTable',
                'publicAndnessPathLinear', 'publicAndnessPathHigh', 'publicAndnessPathLow', 'publicGraphs',
                'publicRankingUnits', 'publicUnresolvedUnits', 'publicSettings', 'publicPOneRows', 'publicPOneIdentical',
                'publicHarmonicRows', 'publicHarmonicIdentical', 'publicPowerRows', 'publicHighIdentical',
                'publicLowIdentical', 'publicTauHighMax', 'publicTauLowMin', 'publicAmbiguousUnits',
                'publicAmbiguousExactUnits', 'publicConstantUnits', 'publicTieMax', 'publicTieOtherMax',
                'publicConnectedGraphs', 'publicDirectedGraphs', 'publicLinearHighGraphs', 'publicMaxExponent']
TAU_KEYS = ('linear', 'harmonic', 'closeness', 'high', 'low')


def public(d, csvdir):
    names = {}
    graphs = list(d['graphs'])
    path = d['andness_path']
    write_csv(csvdir / 'public_andness_path.csv',
              ['graph', 'discount', 'p', 'p_str', 'arithmetic', 'outcome'] + [f'tau_{k}' for k in TAU_KEYS]
              + ['ties_certain', 'ties_merged', 'min_rel_gap'],
              [[x['graph'], x['discount'], x['p'], x['p_str'], x['arithmetic'], x['outcome']]
               + ['' if x['tau_' + k] is None else x['tau_' + k] for k in TAU_KEYS]
               + [x['ties_certain'], x['ties_merged'], x['min_rel_gap']] for x in path])
    write_csv(csvdir / 'public_ranking.csv',
              ['graph', 'setting', 'family', 'p', 'discount', 'arithmetic', 'outcome', 'classes', 'ties_certain',
               'ties_merged', 'min_rel_gap', 'ambiguous_adjacent_pairs', 'ambiguous_unresolved']
              + [f'tau_{k}' for k in TAU_KEYS] + ['top10_linear', 'top100_linear'],
              [[r['graph'], r['setting_id'], r['family'], '' if r['p'] is None else r['p'], r['discount'],
                r['arithmetic'], r['outcome'], r['classes'], r['ties_certain'], r['ties_merged'], r['min_rel_gap'],
                r['ambiguous_adjacent_pairs'], r['ambiguous_unresolved']]
               + ['' if k not in r or r[k]['tau_b'] is None else r[k]['tau_b'] for k in TAU_KEYS]
               + [r['linear']['top10'], r['linear']['top100']] for r in d['ranking_table']])
    write_csv(csvdir / 'public_graphs.csv',
              ['graph', 'n', 'directed', 'reachable_pair_fraction', 'all_ordered_pairs_reachable', 'zero_reach_nodes',
               'widest_eccentricity', 'ranking_units', 'unresolved_units'],
              [[n, g['n'], g['directed'], g['reachable_pair_fraction'], g['all_ordered_pairs_reachable'],
                g['zero_reach_nodes'], g['widest_ecc'], g['rank_units'], g['unresolved_units']]
               for n, g in d['graphs'].items()])
    body = [f'{esc(n)} & {num(g["n"])} & {"directed" if g["directed"] else "undirected"} & '
            f'{pct(g["reachable_pair_fraction"], 1)} & {num(g["zero_reach_nodes"])} & {g["widest_ecc"]} & '
            f'{"yes" if g["all_ordered_pairs_reachable"] else "no"} & {g["unresolved_units"]} \\\\'
            for n, g in d['graphs'].items()]
    names['publicGraphsTable'] = tabular(
        'lrlrrrcr', ['Graph', '$n$', 'type', 'reach (\\%)', 'no reach', 'ecc.', 'conn.', 'unres.'], body,
        "Public graph panel (preprocessed SNAP graphs; the road network is a 5\\,000-vertex breadth-first sample). "
        "``Reach'' is the share of ordered pairs with a path, ``no reach'' the number of vertices that no vertex "
        "reaches, ``ecc.'' the largest incoming eccentricity, ``conn.'' states that every ordered pair is reachable "
        "(strongly connected for digraphs), the connectivity hypothesis of \\cref{cor:worstdistance}; the "
        "discounts used are strictly decreasing. ``Unres.'' counts settings with float-only ambiguity (not failures).",
        'tab:public-graphs', size='footnotesize', tabcolsep='3.5pt')
    cols = ('1/100', '1/10', '1/2', '3/2', '2', '4', '16', '32')

    def cell_of(n, p, key):
        x = next((r for r in path if r['graph'] == n and r['discount'] == 'harmonic' and r['p_str'] == p), None)
        return None if x is None else x[key]

    def header():
        return ['Graph'] + [f'$p={frac_tex(p)}$' + ('' if Fraction(p).denominator == 1 else '$^{f}$') for p in cols]

    for key, nm, label, caption in (
            ('tau_linear', 'publicTauLinearTable', 'tab:public-tau-linear',
             'Kendall $\\tau_b$ between the ranking by $r^{p}$ with the harmonic discount and the linear control '
             '($p=1$, same discount). Columns marked $^{f}$ use float scores with tolerance $10^{-12}$ (ambiguous '
             'clusters are merged into reported ties); integer exponents are exact.'),
            ('tau_high', 'publicTauHighTable', 'tab:public-tau-high',
             'Kendall $\\tau_b$ between the ranking by $r^{p}$ (harmonic discount) and the exact high-power limit '
             'order (lexicographic descending distance vector). $^{f}$: float scores with tolerance.')):
        body = [f'{esc(n)} & ' + ' & '.join('--' if cell_of(n, p, key) is None else f'{cell_of(n, p, key):.3f}'
                                             for p in cols) + ' \\\\' for n in graphs]
        names[nm] = tabular('l' + 'r' * len(cols), header(), body, caption, label, size='footnotesize')
    body = [f'{esc(n)} & ' + ' & '.join(pct(cell_of(n, p, 'ties_merged'), 1) for p in cols) + ' \\\\' for n in graphs]
    names['publicTieTable'] = tabular(
        'l' + 'r' * len(cols), header(), body,
        'Percentage of vertex pairs tied by $r^{p}$ with the harmonic discount (certain ties plus pairs inside '
        'unresolved ambiguous clusters). $^{f}$: float scores with tolerance.', 'tab:public-ties', size='footnotesize')

    def plot(key, nm, label, ylabel, caption):
        series = []
        for i, n in enumerate(graphs):
            seq = sorted((x['p'], x[key]) for x in path
                         if x['graph'] == n and x['discount'] == 'harmonic' and x[key] is not None)
            series.append(addplot(seq, i, esc(n)))
            flt = sorted((x['p'], x[key]) for x in path if x['graph'] == n and x['discount'] == 'harmonic'
                         and x[key] is not None and x['arithmetic'] != 'exact-rational')
            series.append(addplot(flt, i, hollow=True))
        axis = ('\\begin{axis}[' + axis_options('exponent $p$', ylabel,
                                                ',legend pos=outer north east,width=0.74\\linewidth,height=6.2cm,'
                                                'ymax=1.02') + ']\n' + '\n'.join(series) + '\n\\end{axis}')
        names[nm] = figure(axis, caption + ' Hollow circles mark float-tolerance settings (fractional $p$).', label)

    plot('tau_linear', 'publicAndnessPathLinear', 'fig:public-path-linear', r'$\tau_b$ vs.\ linear control',
         'Kendall $\\tau_b$ between the ranking by $r^{p}$ (harmonic discount) and the linear control, by exponent '
         '$p$ and graph.')
    plot('tau_high', 'publicAndnessPathHigh', 'fig:public-path-high', r'$\tau_b$ vs.\ high-power limit',
         'Kendall $\\tau_b$ between the ranking by $r^{p}$ (harmonic discount) and the exact high-power limit order.')
    plot('tau_low', 'publicAndnessPathLow', 'fig:public-path-low', r'$\tau_b$ vs.\ low-power limit',
         'Kendall $\\tau_b$ between the ranking by $r^{p}$ (harmonic discount) and the first-order low-power limit '
         'order.')
    names['publicGraphs'] = str(len(graphs))
    names['publicRankingUnits'] = num(d['checks']['ranking_units'])
    names['publicUnresolvedUnits'] = str(d['checks']['unresolved_units'])
    chk, rt = d['checks'], d['ranking_table']
    names['publicSettings'] = str(chk['settings'])
    p1 = chk['p1_reproduces_linear']
    names['publicPOneRows'] = str(p1['rows'])
    names['publicPOneIdentical'] = str(p1['identical_weak_order'])
    names['publicHarmonicRows'] = str(p1['harmonic_rows'])
    names['publicHarmonicIdentical'] = str(p1['harmonic_centrality_identical'])
    power = [r for r in rt if r['family'] == 'power']
    names['publicPowerRows'] = num(len(power))
    names['publicHighIdentical'] = num(sum(1 for r in power if r['high']['identical']))
    names['publicLowIdentical'] = num(sum(1 for r in power if r['low']['identical']))
    if sum(len(v) if hasattr(v, '__len__') else v for v in chk['finite_p_equal_to_high_power_limit_order'].values()):
        raise ValueError('a finite exponent reproduces the high-power limit order')
    high = [(r['high']['tau_b'], r['graph']) for r in power if r['high']['tau_b'] is not None]
    names['publicTauHighMax'] = f'{max(high)[0]:.5f}'
    small = min(r['p'] for r in power)
    low = [r['low']['tau_b'] for r in power if r['p'] == small and r['low']['tau_b'] is not None]
    names['publicTauLowMin'] = f'{min(low):.4f}'
    names['publicAmbiguousUnits'] = num(sum(1 for r in rt if r['ambiguous_adjacent_pairs']))
    names['publicAmbiguousExactUnits'] = num(sum(1 for r in rt if r['ambiguous_adjacent_pairs']
                                                 and r['arithmetic'] == 'exact-rational'))
    names['publicConstantUnits'] = num(sum(v['count'] for v in chk['tau_b_undefined_constant_ranking'].values()))
    ties = {}
    for r in power:
        if r['discount'] == 'harmonic':
            ties[r['graph']] = max(ties.get(r['graph'], 0), r['ties_merged'])
    worst = max(ties, key=ties.get)
    names['publicTieMax'] = pct(ties[worst], 1)
    names['publicTieOtherMax'] = pct(max(v for k, v in ties.items() if k != worst), 1)
    names['publicConnectedGraphs'] = str(sum(1 for g in d['graphs'].values() if g['all_ordered_pairs_reachable']))
    mx = max(Fraction(r['p_str']) for r in power)
    names['publicMaxExponent'] = str(mx.numerator) if mx.denominator == 1 else frac_tex(str(mx))
    names['publicDirectedGraphs'] = str(sum(1 for g in d['graphs'].values() if g['directed']))
    ego = [x for x in path if x['discount'] == 'harmonic' and x['tau_high'] is not None]
    names['publicLinearHighGraphs'] = str(sum(1 for n in graphs if any(
        x['graph'] == n and x['p'] == 32 and x['tau_high'] > 0.99 for x in ego)))
    return names


# ---------------------------------------------------------------- driver

HEADER = r'''% Generated by experiments/make_s4s5_tables.py from the S4/S5 summary JSON files in research/; do not edit by hand.
% \input this file in the preamble after preamble/drafting: it loads pgfplots. A group whose summary is missing
% defines its macros as \todo placeholders.
\RequirePackage{pgfplots}
\pgfplotsset{compat=1.17}
\providecommand{\todo}[2]{\textbf{[TODO #1: #2]}}
'''


def pending_macro(group_id, name, absent):
    """Placeholder for a macro whose summary is missing.

    The connected-graph rank run has one visible \\todo (the macro \\enum<T>Pending that the paper places once); its
    numbers print as a red question mark and its tables and figures are labelled stubs, so references stay defined.
    Any other missing group keeps one \\todo per macro.
    """
    if group_id.startswith('S4-enumeration-'):
        tag = group_id.rsplit('-', 1)[1]
        if name.startswith('enum') and name.endswith('Pending'):
            return '\\todo{S4-conn-rank}{connected-graph rank run (n up to 9) not summarized yet}'
        for key, label in STUB_LABELS.items():
            if name.startswith(f'enum{key}'):
                env = 'figure' if key == 'ReversalPlot' else 'table'
                return (f'\\begin{{{env}}}[t]\\centering\\small\\caption{{Pending: exhaustive rank results on '
                        f'connected undirected graphs.}}\\label{{{label}-{tag}}}{PENDING_TEXT}\\end{{{env}}}')
        return PENDING_TEXT
    return f'\\todo{{{group_id}}}{{summary missing: {esc(", ".join(absent))}}}'


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--research', type=Path, default=ROOT / 'research')
    ap.add_argument('--out', type=Path, default=ROOT / 'data' / 'generated')
    ap.add_argument('--strict', action='store_true')
    args = ap.parse_args(argv)
    csvdir = args.out / 'data'
    macros, missing, anomalies = {}, [], []

    def fill(group_id, names, builder, *paths):
        data = [load(args.research / p) for p in paths]
        if any(x is None for x in data):
            absent = [p for p, x in zip(paths, data) if x is None]
            missing.append((group_id, absent))
            for nm in names:
                macros[nm] = pending_macro(group_id, nm, absent)
            return
        for x, p in zip(data, paths):
            anomalies.extend(f'{p}: {a}' for a in x.get('anomalies', []))
        macros.update(builder(*data))

    for T, tag, desc in CLASSES:
        fill(f'S4-enumeration-{tag}', rank_macro_names(T) + [f'enum{T}Pending']
             + (['enumWindowTable'] if T == 'Digraphs' else []),
             lambda d, T=T, tag=tag, desc=desc: enum_rank(T, tag, desc, d, csvdir), f's4-{tag}-rank-summary.json')
        if f'enum{T}Pending' not in macros:
            macros[f'enum{T}Pending'] = ''
        fill(f'S4-expressivity-{tag}', expr_macro_names(T),
             lambda d, T=T, tag=tag, desc=desc: enum_expr(T, tag, desc, d, csvdir),
             f's4-{tag}-expressivity-summary.json')
    fill('S4-sweep', SAMPLING_NAMES, lambda d: sampling(d, csvdir), 's4-sampling-summary.json')
    fill('S5-public', PUBLIC_NAMES, lambda d: public(d, csvdir), 's5-public-summary.json')
    fill('S2-pilot', PILOT_NAMES, lambda d: pilot(d, csvdir), 's2-pilot-summary.json')
    fill('S3-orlike', ORLIKE_NAMES, lambda d: orlike(d, csvdir), 's3-orlike-certificates.json')
    macros['sfiveAnomalies'] = str(len(anomalies))
    args.out.mkdir(parents=True, exist_ok=True)
    text = HEADER + '\n'.join(f'\\newcommand{{\\{name}}}{{%\n{macros[name]}%\n}}' for name in sorted(macros)) + '\n'
    (args.out / 's4s5.tex').write_text(text, encoding='utf-8')
    print(f'wrote {args.out / "s4s5.tex"} ({len(macros)} macros) and CSV files in {csvdir}')
    for group, absent in missing:
        print(f'MISSING {group}: {", ".join(absent)} (its macros are \\todo placeholders)', file=sys.stderr)
    for a in anomalies:
        print('ANOMALY', a, file=sys.stderr)
    return 1 if (args.strict and anomalies) else 0


if __name__ == '__main__':
    sys.exit(main())
