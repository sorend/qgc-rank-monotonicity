"""Keep every temporary file under ~/.cache/tmp, never under /tmp."""

import os
import tempfile
from pathlib import Path

_ROOT = Path.home() / ".cache" / "tmp"


def pytest_configure(config):
    _ROOT.mkdir(parents=True, exist_ok=True)
    os.environ["TMPDIR"] = str(_ROOT)
    os.environ["PYTEST_DEBUG_TEMPROOT"] = str(_ROOT)
    tempfile.tempdir = str(_ROOT)
    resolved = Path(tempfile.gettempdir()).resolve()
    if Path("/tmp") in (resolved, *resolved.parents):
        raise RuntimeError(f"temporary directory resolves under /tmp: {resolved}")
