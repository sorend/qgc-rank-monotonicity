#!/usr/bin/env python3
"""Read-only verification of research/gate: admit() for the pilot registration, then single-byte mutation sweeps on
copies of the three gate files under ~/.cache/tmp (GATE_DIR is replaced only inside this process, on the copy).

    env -u PYTHONPATH TMPDIR=$HOME/.cache/tmp uv run --locked python research/gate_verify.py
"""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from fuzzy_closeness import adapters, runner  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--kinds', nargs='+', default=['pilot', 'enumeration', 'sampling', 'public-graphs'])
    ap.add_argument('--sweep', default='pilot', help='kind for the single-byte mutation sweep (slow); "none" skips it')
    args = ap.parse_args()
    environment = runner.environment()
    failed = False
    for kind in args.kinds:
        admission = adapters.admit(adapters.resolve(kind), environment)
        print(f'admit {kind}:', json.dumps({'admitted': admission.admitted, 'errors': list(admission.errors),
                                            'record': admission.record}, indent=2))
        failed |= not admission.admitted
    if failed:
        sys.exit(1)
    if args.sweep == 'none':
        return
    registration = adapters.resolve(args.sweep)

    real = adapters.GATE_DIR
    name = '@'.join(registration.key) + '.json'
    evidence = json.loads((real / 'evidence' / name).read_text())
    rel = {'core': Path('core-decision.json'), 'evidence': Path('evidence') / name,
           'artifact': Path('artifacts') / f'{evidence["artifact_id"]}.json'}
    base = Path.home() / '.cache' / 'tmp'
    base.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix='gate-verify-', dir=base))
    summary = {}
    try:
        gate = work / 'gate'
        shutil.copytree(real, gate, ignore=shutil.ignore_patterns('junit'))
        adapters.GATE_DIR = gate
        assert adapters.admit(registration, environment).admitted, 'copy must be admitted before mutation'
        for label, path in rel.items():
            target = gate / path
            original = target.read_bytes()
            refused, accepted = 0, []
            for i in range(len(original)):
                mutated = bytearray(original)
                mutated[i] ^= 0x01
                target.write_bytes(bytes(mutated))
                if adapters.admit(registration, environment).admitted:
                    accepted.append(i)
                else:
                    refused += 1
            target.write_bytes(original)
            summary[label] = {'bytes': len(original), 'refused': refused, 'accepted_after_flip': len(accepted),
                              'accepted_context': sorted({original[max(0, i - 25):i + 5].decode(errors='replace')
                                                          for i in accepted[:3]})}
        assert adapters.admit(registration, environment).admitted
    finally:
        adapters.GATE_DIR = real
        shutil.rmtree(work, ignore_errors=True)
    print('single-byte flip sweep (xor 0x01 at every offset):', json.dumps(summary, indent=2))
    if summary['artifact']['accepted_after_flip']:
        sys.exit('a mutated artifact was admitted')


if __name__ == '__main__':
    main()
