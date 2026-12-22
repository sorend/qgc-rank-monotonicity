#!/usr/bin/env python3
"""Durable runner CLI: legacy synthetic-v1 and registered adapters.

The research adapter ``pilot`` is admitted only while the director-supplied R.GATE decision and adapter evidence
under research/gate/ validate against the files on disk now (any edit to a bound source, test, dependency or the
environment voids them; they expire); otherwise start, resume, retry-failed and validate --write-report refuse
it.  A run is bound to its decision ID and identity hash.  Scope: serial, unit-boundary checkpoints, no mid-unit
heartbeat.  After a reboot or power loss use ``resume --adopt-stale-owner``; copy quiescent runs with
``backup`` and ``restore``.  Commands and parameters: experiments/README.md."""
import argparse
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from fuzzy_closeness import adapters, backup, runner


MONITOR_ERRORS = (OSError, ValueError, KeyError, TypeError, RuntimeError, runner.sqlite3.Error)


def dump(value):
    # Strict JSON: NaN/Infinity are rejected, never printed.
    return json.dumps(value, sort_keys=True, allow_nan=False)


class JsonArgumentParser(argparse.ArgumentParser):
    """Usage errors are JSON on stderr with exit status 2, like every other CLI error."""

    def error(self, message):
        print(json.dumps({'error': message, 'usage': self.format_usage().strip()}), file=sys.stderr)
        sys.exit(2)


def main():
    parser = JsonArgumentParser(description=__doc__)
    parser.add_argument('--root', default='results', help='run directory root')
    sub = parser.add_subparsers(dest='command', required=True)
    start = sub.add_parser('start')
    start.add_argument('--run-id', required=True)
    start.add_argument('--kind', default='synthetic-v1',
                       choices=['synthetic-v1', *sorted({k[0] for k in adapters.REGISTRY})])
    start.add_argument('--count', type=int, help='synthetic-v1 only')
    start.add_argument('--delay', type=float, default=0, help='synthetic-v1 only')
    start.add_argument('--unknown-total', action='store_true', help='synthetic-v1 only')
    start.add_argument('--config', help='strict JSON scientific config file (adapter kinds)')
    start.add_argument('--unit-delay', type=float, default=0, help='fixture adapters only: seconds per unit')
    start.add_argument('--workers', type=int, default=1, help='only 1 is supported')
    start.add_argument('--parent', help='adapter kinds: run ID of an earlier run this run continues (lineage only)')
    sub.add_parser('list')
    for name, role in (('backup', 'copy the quiescent run to <--to>/<run-id>'),
                       ('restore', 'copy the backup <--from>/<run-id> to <--root>/<run-id>')):
        p = sub.add_parser(name, help=role)
        p.add_argument('--run-id', required=True)
        p.add_argument('--to' if name == 'backup' else '--from', dest='other', required=True,
                       help='backup root directory (created by backup if missing)' if name == 'backup'
                       else 'backup root directory')
    for name in ('status', 'resume', 'pause', 'validate', 'retry-failed'):
        p = sub.add_parser(name)
        p.add_argument('--run-id', required=True)
        if name == 'status':
            p.add_argument('--watch', action='store_true')
            p.add_argument('--interval', type=float, default=1.0, help='seconds between --watch snapshots')
            p.add_argument('--no-repair', action='store_true',
                           help='do not rebuild a missing/stale progress.json or damaged events.jsonl tail')
        if name == 'retry-failed':
            p.add_argument('--unit', action='append', help='unit key to retry (default: every failed unit)')
            p.add_argument('--reason', default='', help='operator note stored in the unit-retry event')
        if name == 'resume':
            p.add_argument('--workers', type=int, default=1, help='only 1 is supported')
            p.add_argument('--adopt-stale-owner', action='store_true',
                           help='adapter runs: take over a run whose recorded owner is dead or from an earlier '
                                'boot of this host (after a reboot or power loss); recorded as an owner-adopted event')
        if name == 'validate':
            p.add_argument('--write-report', action='store_true',
                           help='adapter runs: write validation.json and, if it passes, mark complete')
    args = parser.parse_args()
    if args.command == 'list':
        root = Path(args.root)
        out = []
        for p in sorted(root.iterdir()) if root.exists() else []:
            if p.is_dir() and p.name.startswith(runner.STAGE_PREFIX):
                out.append({'run_id': p.name, 'state': 'abandoned-staging',
                            'note': 'a start was killed before publishing; holds no run, safe to delete'})
            elif p.is_dir():
                try:
                    entry = runner.status(p)
                    dump(entry)
                    out.append(entry)
                except (OSError, ValueError, KeyError, TypeError, RuntimeError, runner.sqlite3.Error) as e:
                    out.append({'run_id': p.name, 'state': 'unreadable', 'error': str(e)})
        print(dump(out))
        return
    path = runner.runpath(args.root, args.run_id)
    if args.command == 'backup':
        target = Path(args.other)
        target.mkdir(parents=True, exist_ok=True)
        backup.backup(path, runner.runpath(target, args.run_id))
        print(dump({'run_id': args.run_id, 'backed_up_to': str(runner.runpath(target, args.run_id))}))
        return
    if args.command == 'restore':
        Path(args.root).mkdir(parents=True, exist_ok=True)
        backup.restore(runner.runpath(args.other, args.run_id), path)
        print(dump({'run_id': args.run_id, 'restored_to': str(path)}))
        return
    if args.command == 'start':
        if args.kind == 'synthetic-v1':
            if args.count is None:
                parser.error('--count is required for --kind synthetic-v1')
            if args.config or args.unit_delay or args.workers != 1 or args.parent:
                parser.error('--config, --unit-delay, --workers and --parent apply only to adapter kinds')
            path = runner.create(args.root, args.run_id, args.count, args.delay, args.unknown_total)
        else:
            if args.count is not None or args.delay or args.unknown_total:
                parser.error('--count, --delay and --unknown-total apply only to --kind synthetic-v1')
            if not args.config:
                parser.error('--config is required for adapter kinds')
            raw = Path(args.config).read_bytes()
            if len(raw) > 1 << 20:
                raise ValueError('config file too large')
            path = runner.create_run(args.root, args.run_id, args.kind, adapters.strict_loads(raw),
                                     workers=args.workers, unit_delay=args.unit_delay, parent=args.parent)
        runner.execute(path)
    elif args.command == 'resume':
        if args.workers != 1:
            raise RuntimeError('worker count > 1 is not supported')
        runner.execute(path, args.adopt_stale_owner)
    elif args.command == 'pause':
        runner.pause(path)
    elif args.command == 'retry-failed':
        retried = runner.retry_failed(path, args.unit, args.reason)
        print(dump({'run_id': args.run_id, 'retried': retried, **runner.status(path)}))
        return
    elif args.command == 'validate' and runner.schema_of(path) == runner.SCHEMA2:
        report = runner.validate(path, args.write_report)
        print(dump(report))
        sys.exit(0 if report['passed'] else 1)
    elif args.command == 'validate':
        if args.write_report:
            raise RuntimeError('--write-report needs an adapter-based run; synthetic-v1 cannot be completed')
        runner.inspect(path, compatible=False)
        print(dump({'run_id': args.run_id, 'integrity': 'ok', 'scientific_validation': 'not applicable',
                    'coverage': 'internally consistent, not necessarily exhausted',
                    'resume_compatibility': 'not checked', 'complete': False}))
        return
    elif args.command == 'status' and args.watch:
        while True:
            try:
                print(dump(runner.status(path) if args.no_repair else runner.refresh_derived(path)), flush=True)
            except MONITOR_ERRORS as exc:  # a busy lock or half-written state must not end the monitor
                print(dump({'run_id': args.run_id, 'monitor_error': str(exc)}), flush=True)
            time.sleep(args.interval)
    elif args.command == 'status':
        print(dump(runner.status(path) if args.no_repair else runner.refresh_derived(path)))
        return
    print(dump(runner.status(path)))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, AttributeError, OverflowError, RecursionError, RuntimeError,
            runner.sqlite3.Error) as exc:
        print(json.dumps({'error': str(exc)}), file=sys.stderr)
        sys.exit(1)
    except KeyboardInterrupt:
        print(json.dumps({'error': 'interrupted'}), file=sys.stderr)
        sys.exit(130)
