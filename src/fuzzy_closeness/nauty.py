"""Streaming wrapper around the nauty binaries ``geng`` and ``directg`` (Apache-2.0, nauty 2.8.8).

Production code streams their output (graph6 / digraph6) and never depends on pynauty, which is a dev-only
oracle used by the tests.  The binaries are located through the environment variable ``FCG_NAUTY_DIR`` (default
``~/.local/share/fcg-nauty``); their SHA-256 and ``-version`` text are the tool identity recorded in plans and
manifests.  How to rebuild them is documented in ``experiments/README.md`` ("Building nauty").

Shards are deterministic: ``geng n res/mod`` (undirected classes) and ``directg -s res/mod`` (digraphs,
split per underlying graph) partition the class; nauty does not balance the parts for small ``n`` (many parts
can be empty).  Every shard is checked against nauty's own ``>Z`` summary, so a truncated stream cannot pass.
"""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import subprocess
from typing import Iterator

NAUTY_DIR_ENV = 'FCG_NAUTY_DIR'
DEFAULT_NAUTY_DIR = Path.home() / '.local' / 'share' / 'fcg-nauty'
EXPECTED_VERSION = 'Nauty&Traces version 2.8080'
MAX_N = 32  # the shipped binaries are built with WORDSIZE 32

CLASSES = ('digraphs', 'undirected_connected', 'undirected_all')
# Isomorphism classes, OEIS A000273 (loopless digraphs), A001349 (connected graphs), A000088 (all graphs).
KNOWN_COUNTS = {
    'digraphs': {2: 3, 3: 16, 4: 218, 5: 9608, 6: 1540944},
    'undirected_connected': {2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117, 9: 261080},
    'undirected_all': {2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346, 9: 274668},
}
MAX_N_BY_CLASS = {'digraphs': 6, 'undirected_connected': 9, 'undirected_all': 9}


class NautyError(RuntimeError):
    """The nauty tool is missing, mismatched, or produced output that fails a check."""


def nauty_dir() -> Path:
    return Path(os.environ.get(NAUTY_DIR_ENV) or DEFAULT_NAUTY_DIR)


def binary(name: str) -> Path:
    path = nauty_dir() / name
    if not path.is_file() or not os.access(path, os.X_OK):
        raise NautyError(f'nauty binary {name!r} not found or not executable at {path}; set {NAUTY_DIR_ENV} to a '
                         'directory that contains geng and directg, or build them (experiments/README.md, '
                         '"Building nauty")')
    return path


def tool_identity() -> dict:
    """Version text and SHA-256 of both binaries (part of every shard plan and run manifest)."""
    ident = {}
    for name in ('geng', 'directg'):
        path = binary(name)
        ident[f'{name}_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
    try:
        proc = subprocess.run([str(binary('geng')), '-version'], capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError) as exc:
        raise NautyError(f'cannot run geng -version: {exc}') from None
    version = (proc.stdout + proc.stderr).strip().splitlines()
    if not version or not version[0].startswith(EXPECTED_VERSION):
        raise NautyError(f'unexpected nauty version {version[:1]}; expected {EXPECTED_VERSION!r}')
    ident['version'] = version[0]
    return ident


# ---------------------------------------------------------------------------
# graph6 / digraph6 (the formats geng and directg write), strict parsers
# ---------------------------------------------------------------------------

def _size(body: str, start: int) -> tuple[int, int]:
    if start >= len(body):
        raise ValueError('empty graph code')
    n = ord(body[start]) - 63
    if not 0 <= n <= 62:
        raise ValueError('only graph orders 0..62 are supported')
    return n, start + 1


def _bits(body: str, start: int, count: int) -> list[int]:
    chars = body[start:]
    if len(chars) != -(-count // 6):
        raise ValueError('wrong number of data characters')
    out = []
    for c in chars:
        v = ord(c) - 63
        if not 0 <= v <= 63:
            raise ValueError('invalid character in graph code')
        out.extend((v >> s) & 1 for s in range(5, -1, -1))
    if any(out[count:]):
        raise ValueError('nonzero padding bits')
    return out[:count]


def parse_graph6(code: str) -> tuple[int, tuple[tuple[int, int], ...]]:
    """(n, sorted edges (u < v)) of a graph6 string (no header, no newline)."""
    if not isinstance(code, str) or code.startswith(('&', '>', ':')):
        raise ValueError('not a graph6 string')
    n, pos = _size(code, 0)
    bits = _bits(code, pos, n * (n - 1) // 2)
    edges, k = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, tuple(sorted(edges))


def parse_digraph6(code: str) -> tuple[int, tuple[tuple[int, int], ...]]:
    """(n, sorted arcs (u, v) meaning u -> v) of a digraph6 string; loops are rejected."""
    if not isinstance(code, str) or not code.startswith('&'):
        raise ValueError('not a digraph6 string')
    n, pos = _size(code, 1)
    bits = _bits(code, pos, n * n)
    arcs = []
    for i in range(n):
        for j in range(n):
            if bits[i * n + j]:
                if i == j:
                    raise ValueError('digraph6 string contains a loop')
                arcs.append((i, j))
    return n, tuple(arcs)


def _pack(n: int, bits: list[int]) -> str:
    bits = bits + [0] * (-len(bits) % 6)
    return ''.join(chr(63 + int(''.join(map(str, bits[i:i + 6])), 2)) for i in range(0, len(bits), 6))


def encode_graph6(n: int, edges) -> str:
    present = {(min(u, v), max(u, v)) for u, v in edges}
    return chr(63 + n) + _pack(n, [int((i, j) in present) for j in range(1, n) for i in range(j)])


def encode_digraph6(n: int, arcs) -> str:
    present = set(map(tuple, arcs))
    return '&' + chr(63 + n) + _pack(n, [int((i, j) in present) for i in range(n) for j in range(n)])


def parse(cls: str, code: str) -> tuple[int, tuple[tuple[int, int], ...]]:
    return parse_digraph6(code) if cls == 'digraphs' else parse_graph6(code)


# ---------------------------------------------------------------------------
# Shard streaming
# ---------------------------------------------------------------------------

_GENG = re.compile(r'^>Z (\d+) graphs generated', re.M)
_DIRECTG = re.compile(r'^>Z (\d+) graphs read from stdin; (\d+) digraphs written to stdout', re.M)


def check_shard(cls: str, n: int, res: int, mod: int) -> None:
    if cls not in CLASSES:
        raise ValueError(f'unknown graph class {cls!r}')
    if type(n) is not int or not 2 <= n <= MAX_N_BY_CLASS[cls]:
        raise ValueError(f'{cls}: n must be an integer in 2..{MAX_N_BY_CLASS[cls]}')
    if type(res) is not int or type(mod) is not int or mod < 1 or not 0 <= res < mod:
        raise ValueError('shard needs integers 0 <= res < mod')


def commands(cls: str, n: int, res: int, mod: int) -> list[list[str]]:
    check_shard(cls, n, res, mod)
    geng = [str(binary('geng')), *(['-c'] if cls == 'undirected_connected' else []), str(n)]
    if cls != 'digraphs':
        return [geng + ([f'{res}/{mod}'] if mod > 1 else [])]
    return [geng, [str(binary('directg')), *([f'-s{res}/{mod}'] if mod > 1 else [])]]


class ShardStream:
    """Iterate ``(code, n, pairs)`` over one shard; ``generated`` holds nauty's own count after exhaustion.

    ``pairs`` are sorted arcs (digraphs) or sorted edges u < v (undirected classes).  Iteration raises
    ``NautyError`` if a process fails or if the number of parsed graphs differs from nauty's summary line.
    """

    def __init__(self, cls: str, n: int, res: int = 0, mod: int = 1) -> None:
        self.cls, self.n, self.res, self.mod = cls, n, res, mod
        self.argv = commands(cls, n, res, mod)
        self.generated: int | None = None

    def __iter__(self) -> Iterator[tuple[str, int, tuple]]:
        procs, previous = [], None
        env = {'PATH': os.environ.get('PATH', ''), 'LC_ALL': 'C'}
        try:
            for argv in self.argv:
                proc = subprocess.Popen(argv, stdin=previous.stdout if previous else subprocess.DEVNULL,
                                        stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
                if previous is not None:
                    previous.stdout.close()
                procs.append(proc)
                previous = proc
            count = 0
            for raw in procs[-1].stdout:
                code = raw.decode('ascii').rstrip('\n')
                size, pairs = parse(self.cls, code)
                if size != self.n:
                    raise NautyError(f'{code!r} has order {size}, expected {self.n}')
                count += 1
                yield code, size, pairs
            errors = []
            for proc in procs:
                proc.wait()
                errors.append(proc.stderr.read().decode('ascii', 'replace'))
                if proc.returncode != 0:
                    raise NautyError(f'{proc.args[0]} exited with status {proc.returncode}: {errors[-1][:300]}')
            summary = _GENG.search(errors[0])
            if summary is None:
                raise NautyError('geng printed no ">Z" summary line')
            if self.cls == 'digraphs':
                last = _DIRECTG.search(errors[1])
                if last is None or int(last.group(1)) != int(summary.group(1)):
                    raise NautyError('directg summary does not match geng')
                reported = int(last.group(2))
            else:
                reported = int(summary.group(1))
            if reported != count:
                raise NautyError(f'parsed {count} graphs but nauty reports {reported}')
            self.generated = reported
        finally:
            for proc in procs:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
                for stream in (proc.stdout, proc.stderr):
                    if stream is not None:
                        stream.close()
