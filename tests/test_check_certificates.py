"""The public certificate checker re-verifies both bundles and reproduces the counts of the paper's Table 1."""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_check_certificates_passes_and_reports_table_one_counts(tmp_path):
    result = subprocess.run([sys.executable, '-B', str(ROOT / 'experiments/check_certificates.py')],
                            cwd=tmp_path, capture_output=True, text=True, check=True)
    assert 'all certificates verified' in result.stdout
    line = next(row for row in result.stdout.splitlines() if row.startswith('Table 1 counts:'))
    counts = json.loads(line.split(':', 1)[1])
    assert counts == {'total': 22, 'strict_lead': 10, 'tie_start': 12, 'power': 14, 'power_target_improves': 14,
                      'most': 8, 'most_target_unchanged': 7}
