"""Helpers shared by the S4/S5 summary scripts (standard library only).

Every summary script reads a *validated, complete* run directory (validation.json passed and progress.json state
== complete) through its plain files only (manifest.json, validation.json, progress.json, artifacts/*.result.json),
never opens state.sqlite and never writes inside the run directory.
"""
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

DIAGS = ('reversal', 'strict_lead_to_tie', 'rank_axiom_failure', 'strict_rank_failure', 'gain_dominance_failure',
         'strict_score_improvement')
FAILURE_DIAGS = DIAGS[:5]
Z95 = 1.959963984540054
DISCOUNT_ORDER = ('exp:1/4', 'exp:1/2', 'exp:3/4', 'harmonic')


def require_complete(run_dir, kind=None):
    """Return {manifest, validation, progress, run_id, ...}; exit unless the run is validated and complete."""
    run = Path(run_dir)
    problems = []
    docs = {}
    for name in ('manifest', 'validation', 'progress'):
        path = run / f'{name}.json'
        if not path.is_file():
            problems.append(f'{name}.json is missing')
            continue
        docs[name] = json.loads(path.read_text())
    if problems:
        sys.exit(f'run {run} is not complete and validated: ' + '; '.join(problems)
                 + ' (a running or unvalidated run is refused; run `validate --write-report` first)')
    state = docs['progress'].get('state')
    if not docs['validation'].get('passed') or state != 'complete':
        sys.exit(f'run {run} is not complete and validated (validation passed={docs["validation"].get("passed")}, '
                 f'progress state={state})')
    adapter = docs['manifest']['adapter']['id']
    if kind is not None and adapter != kind:
        sys.exit(f'run {run} has adapter {adapter!r}, this script summarizes {kind!r}')
    docs['run_dir'] = run
    docs['run_id'] = docs['manifest']['run_id']
    docs['adapter'] = adapter
    return docs


def iter_results(run, expected_total=None):
    """Yield (key, parsed result) for every artifacts/*.result.json in name order; check the committed count."""
    paths = sorted((Path(run) / 'artifacts').glob('*.result.json'))
    if expected_total is not None and len(paths) != expected_total:
        sys.exit(f'{run}: {len(paths)} result files but the validated run planned {expected_total} units')
    for path in paths:
        yield path.name[:-len('.result.json')], json.loads(path.read_text())


def run_info(docs, extra=None):
    manifest, validation, progress = docs['manifest'], docs['validation'], docs['progress']
    created = manifest.get('created')
    heartbeat = progress.get('heartbeat')
    info = {
        'run_id': docs['run_id'], 'adapter': docs['adapter'], 'config_sha256': manifest.get('config_sha256'),
        'results_sha256': validation.get('results_sha256'), 'git_revision': (manifest.get('git') or {}).get('revision'),
        'units': progress.get('total'), 'outcomes': progress.get('outcomes'),
        'validation_notes': (validation.get('adapter_validation') or {}).get('notes'),
        'timing': {'created': created, 'last_heartbeat': heartbeat, 'validated_at': validation.get('validated_at'),
                   'execution_seconds_upper_bound':
                       None if created is None or heartbeat is None else round(heartbeat - created, 1),
                   'note': 'derived from manifest.created and the last heartbeat in progress.json; a run resumed '
                           'after a pause overstates it; per-unit time and RAM are not recorded in result files'},
        'peak_rss': 'not recorded in the run files',
    }
    info.update(extra or {})
    return info


def parse_setting(setting_id):
    """'Q=power:1/10;g=exp:1/4' -> structured fields (no float parsing of exactness; see `exact`)."""
    q, g = setting_id.split(';')
    qid, gid = q[2:], g[2:]
    fam, *args = qid.split(':')
    out = {'setting_id': setting_id, 'quantifier': qid, 'discount': gid, 'family': fam, 'p': None, 'p_str': None,
           'concave': None}
    if fam == 'power':
        p = Fraction(args[0])
        out.update(p=float(p), p_str=args[0], concave=p <= 1, exact_integer_power=p.denominator == 1)
    elif fam == 'ramp':
        out.update(concave=True, ramp=args[0])
    elif fam in ('most', 'step'):
        out.update(concave=False)
    out['strict_discount'] = True  # harmonic and exponential discounts are strictly decreasing
    return out


def quantifier_sort_key(qid):
    fam, *args = qid.split(':')
    order = {'power': 0, 'ramp': 1, 'most': 2, 'step': 3}[fam]
    return (order, Fraction(args[0]) if fam in ('power', 'ramp', 'step') else Fraction(0), qid)


def setting_sort_key(setting_id):
    s = parse_setting(setting_id)
    d = DISCOUNT_ORDER.index(s['discount']) if s['discount'] in DISCOUNT_ORDER else 99
    return (quantifier_sort_key(s['quantifier']), d)


def wilson(k, n, z=Z95):
    if n == 0:
        return (None, None)
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def _log_pmf(i, n, p):
    if p <= 0.0:
        return 0.0 if i == 0 else -math.inf
    if p >= 1.0:
        return 0.0 if i == n else -math.inf
    return (math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) + i * math.log(p)
            + (n - i) * math.log1p(-p))


def _cdf(k, n, p):
    """P(X <= k) for X ~ Binomial(n, p)."""
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    return min(1.0, sum(math.exp(_log_pmf(i, n, p)) for i in range(k + 1)))


def clopper_pearson(k, n, alpha=0.05):
    """Exact two-sided binomial interval by bisection on the binomial CDF."""
    if n == 0:
        return (None, None)

    # lower: P(X >= k | p) = 1 - cdf(k-1) increases in p; upper: P(X <= k | p) decreases in p
    if k == 0:
        lower = 0.0
    else:
        lo, hi = 0.0, 1.0
        for _ in range(80):
            mid = (lo + hi) / 2
            if 1.0 - _cdf(k - 1, n, mid) < alpha / 2:
                lo = mid
            else:
                hi = mid
        lower = (lo + hi) / 2
    if k == n:
        upper = 1.0
    else:
        lo, hi = 0.0, 1.0
        for _ in range(80):
            mid = (lo + hi) / 2
            if _cdf(k, n, mid) > alpha / 2:  # cdf decreases in p
                lo = mid
            else:
                hi = mid
        upper = (lo + hi) / 2
    return (lower, upper)


def round_floats(obj, ndigits):
    if isinstance(obj, float):
        return round(obj, ndigits)
    if isinstance(obj, dict):
        return {k: round_floats(v, ndigits) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [round_floats(v, ndigits) for v in obj]
    return obj


def write_json(obj, out, compact=()):
    """Indented JSON; top-level lists named in `compact` are written one compact item per line."""
    if compact:
        parts = []
        for k in sorted(obj):
            v = obj[k]
            if k in compact and isinstance(v, list):
                body = ',\n'.join('  ' + json.dumps(x, sort_keys=True, separators=(',', ':')) for x in v)
                parts.append(f' {json.dumps(k)}: [\n{body}\n ]')
            else:
                parts.append(f' {json.dumps(k)}: ' + json.dumps(v, indent=1, sort_keys=True).replace('\n', '\n '))
        text = '{\n' + ',\n'.join(parts) + '\n}'
    else:
        text = json.dumps(obj, indent=1, sort_keys=True)
    if out:
        Path(out).parent.mkdir(parents=True, exist_ok=True)
        Path(out).write_text(text + '\n')
    return text


def ratio(a, b):
    return None if not b else a / b


if __name__ == '__main__':
    # `python experiments/summary_common.py check RUN_DIR`: exit 0 if the run is validated and complete, else 3
    if len(sys.argv) == 3 and sys.argv[1] == 'check':
        try:
            require_complete(sys.argv[2])
        except SystemExit as exc:
            print(exc, file=sys.stderr)
            sys.exit(3)
    else:
        sys.exit('usage: summary_common.py check RUN_DIR')
