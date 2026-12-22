"""Exact public-graph analysis for S5.1-S5.4: loading, preprocessing, incoming reach profiles, ranking.

Runner-independent.  Nothing here touches the coordinator; the adapter in ``public_adapter.py``
wraps it.  Conventions are PLAN section 4: incoming distances, ``N = n - 1``, unreachable sources stay
in the denominator with membership zero, tail identity
``sum_{t<D}(g(t)-g(t+1))Q(r(t)) + g(D)Q(r(D))``.  See ``research/s5-public-notes.md`` for the
exactness classes of every output.  Nothing here claims task performance.
"""
from __future__ import annotations

import gzip
import hashlib
import inspect
import io
import json
import math
import os
import resource
import time
import uuid
import zipfile
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Callable

import numpy as np
import scipy.sparse as sp
from scipy import stats
from scipy.sparse import csgraph

from .pilot import canonical_json, default_settings, make_setting, normalize_setting, sha256_hex

PREPROCESSING_VERSION = "fcg-public-prep-1"
GRAPH_FORMAT = "fcg-public-graph-1"
PROFILE_VERSION = "fcg-reach-profile-1"
RANKING_VERSION = "fcg-public-ranking-1"
REL_TOL = 1e-12
TOP_K = (10, 50, 100)
DATA_DIR = Path(__file__).resolve().parents[2] / "experiments" / "data"
MAX_PANEL_NODES = 10_000
MAX_PANEL_ARCS = 500_000

# Where a graph came from.  ``snap`` repeats the numbers printed on the SNAP page for cross-checking.
SNAP = "https://snap.stanford.edu/data/"
SOURCES = {
    "email-Eu-core": {"url": SNAP + "email-Eu-core.txt.gz", "page": SNAP + "email-Eu-core.html", "directed": True,
                      "columns": 2, "separator": None,
                      "snap": {"nodes": 1005, "edges": 25571, "wcc": 986, "scc": 803}},
    "ca-GrQc": {"url": SNAP + "ca-GrQc.txt.gz", "page": SNAP + "ca-GrQc.html", "directed": False,
                "columns": 2, "separator": None, "snap": {"nodes": 5242, "edges": 14496, "wcc": 4158, "scc": 4158}},
    "p2p-Gnutella08": {"url": SNAP + "p2p-Gnutella08.txt.gz", "page": SNAP + "p2p-Gnutella08.html",
                       "directed": True, "columns": 2, "separator": None,
                       "snap": {"nodes": 6301, "edges": 20777, "wcc": 6299, "scc": 2068}},
    "wiki-Vote": {"url": SNAP + "wiki-Vote.txt.gz", "page": SNAP + "wiki-Vote.html", "directed": True,
                  "columns": 2, "separator": None, "snap": {"nodes": 7115, "edges": 103689, "wcc": 7066, "scc": 1300}},
    "soc-sign-bitcoinotc": {"url": SNAP + "soc-sign-bitcoinotc.csv.gz", "page": SNAP + "soc-sign-bitcoinotc.html",
                            "directed": True, "columns": 4, "separator": ",",
                            "snap": {"nodes": 5881, "edges": 35592, "wcc": None, "scc": None}},
    "ego-Facebook": {"url": SNAP + "facebook_combined.txt.gz", "page": SNAP + "ego-Facebook.html",
                     "directed": False, "columns": 2, "separator": None,
                     "snap": {"nodes": 4039, "edges": 88234, "wcc": 4039, "scc": 4039}},
    "roadNet-PA": {"url": SNAP + "roadNet-PA.txt.gz", "page": SNAP + "roadNet-PA.html", "directed": False,
                   "columns": 2, "separator": None,
                   "snap": {"nodes": 1088092, "edges": 1541898, "wcc": 1087562, "scc": 1087562}},
}
# The frozen panel (S5.2).  ``transform`` None keeps the preprocessed graph as is.
PANEL = (
    {"name": "email-Eu-core", "source": "email-Eu-core", "transform": None},
    {"name": "email-Eu-core-scc", "source": "email-Eu-core",
     "transform": {"kind": "largest_component", "connection": "strong"}},
    {"name": "ca-GrQc", "source": "ca-GrQc", "transform": None},
    {"name": "ca-GrQc-lcc", "source": "ca-GrQc", "transform": {"kind": "largest_component", "connection": "weak"}},
    {"name": "p2p-Gnutella08", "source": "p2p-Gnutella08", "transform": None},
    {"name": "p2p-Gnutella08-scc", "source": "p2p-Gnutella08",
     "transform": {"kind": "largest_component", "connection": "strong"}},
    {"name": "wiki-Vote", "source": "wiki-Vote", "transform": None},
    {"name": "soc-sign-bitcoinotc", "source": "soc-sign-bitcoinotc", "transform": None},
    {"name": "ego-Facebook", "source": "ego-Facebook", "transform": None},
    {"name": "roadNet-PA-bfs5000", "source": "roadNet-PA", "transform": {"kind": "bfs_ball", "size": 5000}},
)


def data_dir(path=None) -> Path:
    return Path(DATA_DIR if path is None else path)


# ---------------------------------------------------------------------------
# Deterministic packed arrays (npz-compatible zip, fixed timestamps)
# ---------------------------------------------------------------------------

_ZIP_DATE = (1980, 1, 1, 0, 0, 0)


def pack_arrays(arrays: dict, meta: dict) -> bytes:
    """npz-compatible bytes that depend only on the content (numpy's own ``savez`` stamps the time)."""
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_STORED) as z:
        for name in sorted(arrays):
            info = zipfile.ZipInfo(name + ".npy", _ZIP_DATE)
            info.compress_type, info.create_system, info.external_attr = zipfile.ZIP_STORED, 3, 0o600 << 16
            with z.open(info, "w") as f:
                np.lib.format.write_array(f, np.ascontiguousarray(arrays[name]), allow_pickle=False)
        info = zipfile.ZipInfo("meta.json", _ZIP_DATE)
        info.compress_type, info.create_system, info.external_attr = zipfile.ZIP_STORED, 3, 0o600 << 16
        z.writestr(info, canonical_json(meta))
    return buf.getvalue()


def unpack_arrays(data: bytes) -> tuple[dict, dict]:
    try:
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            arrays = {}
            for name in z.namelist():
                if name.endswith(".npy"):
                    with z.open(name) as f:
                        arrays[name[:-4]] = np.lib.format.read_array(f, allow_pickle=False)
            meta = json.loads(z.read("meta.json"))
    except (zipfile.BadZipFile, KeyError, ValueError, OSError, EOFError) as exc:
        raise ValueError(f"unreadable packed arrays: {exc}") from None
    return arrays, meta


def write_atomic(path: Path, data: bytes) -> None:
    """Temp file + fsync + rename on the same filesystem (a derived cache; never a coordinator artifact)."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name("." + path.name + "." + uuid.uuid4().hex + ".tmp")
    try:
        with open(tmp, "xb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


# ---------------------------------------------------------------------------
# Graph container and canonical bytes
# ---------------------------------------------------------------------------

@dataclass(frozen=True, eq=False)
class PublicGraph:
    """Simple unweighted graph on 0..n-1.  Directed: arcs ``src -> dst``.  Undirected: edges ``src < dst``
    (both directions are used for BFS).  Pairs are strictly sorted and unique; no self-loops."""
    name: str
    directed: bool
    n: int
    src: np.ndarray
    dst: np.ndarray

    @property
    def stored(self) -> int:
        return int(self.src.size)

    @property
    def arcs(self) -> int:
        return self.stored if self.directed else 2 * self.stored

    def to_bytes(self) -> bytes:
        header = canonical_json({"format": GRAPH_FORMAT, "directed": self.directed, "n": self.n,
                                 "m": self.stored}).encode("ascii")
        return header + b"\n" + self.src.astype("<u4").tobytes() + self.dst.astype("<u4").tobytes()

    def sha256(self) -> str:
        return hashlib.sha256(self.to_bytes()).hexdigest()

    def incoming_csr(self) -> sp.csr_matrix:
        """Matrix ``M`` with ``M[v, u] = 1`` for every arc ``u -> v``: BFS from ``v`` follows incoming arcs."""
        if self.directed:
            rows, cols = self.dst, self.src
        else:
            rows, cols = np.concatenate([self.dst, self.src]), np.concatenate([self.src, self.dst])
        matrix = sp.csr_matrix((np.ones(rows.size, dtype=np.float64), (rows, cols)), shape=(self.n, self.n))
        matrix.sort_indices()
        return matrix

    def to_networkx(self):
        import networkx as nx
        graph = nx.DiGraph() if self.directed else nx.Graph()
        graph.add_nodes_from(range(self.n))
        graph.add_edges_from(zip(self.src.tolist(), self.dst.tolist()))
        return graph


def graph_from_bytes(name: str, data: bytes) -> PublicGraph:
    """Strict decoder: refuses anything that is not canonical bytes of this format."""
    head, sep, body = data.partition(b"\n")
    try:
        header = json.loads(head)
    except ValueError:
        raise ValueError("graph header is not JSON") from None
    if (not sep or not isinstance(header, dict) or set(header) != {"format", "directed", "n", "m"}
            or header["format"] != GRAPH_FORMAT or type(header["directed"]) is not bool
            or type(header["n"]) is not int or type(header["m"]) is not int or header["n"] < 2 or header["m"] < 0
            or canonical_json(header).encode("ascii") != head):
        raise ValueError("invalid graph header")
    n, m = header["n"], header["m"]
    if len(body) != 8 * m or n >= 1 << 32:
        raise ValueError("graph body has the wrong length")
    src = np.frombuffer(body, dtype="<u4", count=m).astype(np.uint32)
    dst = np.frombuffer(body, dtype="<u4", count=m, offset=4 * m).astype(np.uint32)
    if m:
        if int(src.max()) >= n or int(dst.max()) >= n or np.any(src == dst):
            raise ValueError("graph has an out-of-range node or a self-loop")
        if not header["directed"] and np.any(src > dst):
            raise ValueError("undirected edges must be stored with src < dst")
        keys = src.astype(np.int64) * n + dst.astype(np.int64)
        if np.any(keys[1:] <= keys[:-1]):
            raise ValueError("pairs must be strictly sorted and unique")
    return PublicGraph(name, header["directed"], n, src, dst)


def graph_from_pairs(name: str, n: int, pairs, directed: bool) -> PublicGraph:
    """Build a canonical graph from explicit pairs (tests, synthetic fixtures): sorted, deduplicated, loopless."""
    arr = np.asarray(list(pairs), dtype=np.int64).reshape(-1, 2)
    if arr.size and (arr.min() < 0 or arr.max() >= n):
        raise ValueError("node out of range")
    arr = arr[arr[:, 0] != arr[:, 1]]
    if not directed:
        arr = np.sort(arr, axis=1)
    keys = np.unique(arr[:, 0] * n + arr[:, 1])
    return PublicGraph(name, directed, n, (keys // n).astype(np.uint32), (keys % n).astype(np.uint32))


# ---------------------------------------------------------------------------
# Loading raw files and deterministic preprocessing
# ---------------------------------------------------------------------------

def parse_edge_list(raw: bytes, columns: int = 2, separator: str | None = None) -> np.ndarray:
    """Integer pairs (first two columns) from a possibly gzip-compressed text edge list; ``#`` lines skipped."""
    if raw[:2] == b"\x1f\x8b":
        raw = gzip.decompress(raw)
    lines = [ln for ln in raw.decode("ascii").splitlines() if ln.strip() and not ln.lstrip().startswith("#")]
    text = " ".join(lines)
    if separator:
        text = text.replace(separator, " ")
    values = np.array(text.split(), dtype=np.float64)  # ratings/timestamps parse too; ids are exact integers
    if values.size % columns:
        raise ValueError("edge list does not have a whole number of rows")
    table = values.reshape(-1, columns)[:, :2]
    if not np.all(table == np.floor(table)) or table.min() < 0 or table.max() >= 2**53:
        raise ValueError("node ids must be nonnegative integers")
    return table.astype(np.int64)


def preprocess_pairs(name: str, pairs: np.ndarray, directed: bool) -> tuple[PublicGraph, dict]:
    """Relabel 0..n-1 by sorted original id; drop self-loops and duplicate (or reverse-listed) pairs.

    A node that appears only in self-loops stays as an isolate.  Returns the graph and the exact counts."""
    pairs = np.asarray(pairs, dtype=np.int64).reshape(-1, 2)
    ids, inverse = np.unique(pairs, return_inverse=True)
    inverse = inverse.reshape(-1, 2)
    n = int(ids.size)
    u, v = inverse[:, 0], inverse[:, 1]
    loops = int(np.sum(u == v))
    u, v = u[u != v], v[u != v]
    if not directed:
        u, v = np.minimum(u, v), np.maximum(u, v)
    keys = np.unique(u * n + v)
    graph = PublicGraph(name, directed, n, (keys // n).astype(np.uint32), (keys % n).astype(np.uint32))
    original = {"rows": int(pairs.shape[0]), "distinct_node_ids": n, "self_loops": loops}
    removed = {"self_loop_rows_removed": loops, "duplicate_rows_removed": int(u.size - keys.size)}
    return graph, {"original": original, "removed": removed}


def components(graph: PublicGraph, connection: str) -> np.ndarray:
    matrix = sp.csr_matrix((np.ones(graph.stored, dtype=np.int8), (graph.src, graph.dst)),
                           shape=(graph.n, graph.n))
    return csgraph.connected_components(matrix, directed=graph.directed or connection == "strong",
                                        connection=connection if graph.directed else "weak")[1]


def graph_stats(graph: PublicGraph) -> dict:
    """Counts of the preprocessed graph (nodes, arcs/edges, degrees, weak and strong components)."""
    out = {"directed": graph.directed, "nodes": graph.n,
           ("arcs" if graph.directed else "edges"): graph.stored, "bfs_arcs": graph.arcs}
    if graph.directed:
        indeg = np.bincount(graph.dst, minlength=graph.n)
        outdeg = np.bincount(graph.src, minlength=graph.n)
        keys = graph.src.astype(np.int64) * graph.n + graph.dst
        rev = np.sort(graph.dst.astype(np.int64) * graph.n + graph.src)
        pos = np.searchsorted(keys, rev)
        recip = int(np.sum((pos < keys.size) & (keys[np.minimum(pos, keys.size - 1)] == rev))) if keys.size else 0
        out.update({"zero_in_degree": int(np.sum(indeg == 0)), "zero_out_degree": int(np.sum(outdeg == 0)),
                    "reciprocal_arc_fraction": recip / graph.stored if graph.stored else 0.0})
    else:
        degree = np.bincount(graph.src, minlength=graph.n) + np.bincount(graph.dst, minlength=graph.n)
        out["isolated_nodes"] = int(np.sum(degree == 0))
    for label, connection in (("weak", "weak"), ("strong", "strong")):
        if label == "strong" and not graph.directed:
            continue
        sizes = np.bincount(components(graph, connection))
        out[f"{label}_components"] = int(sizes.size)
        out[f"{label}_largest"] = int(sizes.max())
        out[f"{label}_singletons"] = int(np.sum(sizes == 1))
    return out


def induced_subgraph(graph: PublicGraph, keep: np.ndarray, name: str) -> PublicGraph:
    """Subgraph on the sorted node set ``keep`` (boolean mask), relabelled by order-preserving rank."""
    new_id = np.cumsum(keep) - 1
    mask = keep[graph.src] & keep[graph.dst]
    return PublicGraph(name, graph.directed, int(keep.sum()), new_id[graph.src[mask]].astype(np.uint32),
                       new_id[graph.dst[mask]].astype(np.uint32))


def largest_component(graph: PublicGraph, connection: str, name: str) -> PublicGraph:
    """Largest weak/strong component; ties go to the component containing the smallest node label."""
    labels = components(graph, connection)
    sizes = np.bincount(labels)
    _, first = np.unique(labels, return_index=True)
    best = np.flatnonzero(sizes == sizes.max())
    chosen = best[np.argmin(first[best])]
    return induced_subgraph(graph, labels == chosen, name)


def bfs_ball(graph: PublicGraph, size: int, name: str) -> PublicGraph:
    """First ``size`` nodes of a BFS (sorted neighbours) from the smallest node of the largest weak
    component, with their induced subgraph; connected by construction."""
    labels = components(graph, "weak")
    sizes = np.bincount(labels)
    _, first = np.unique(labels, return_index=True)
    best = np.flatnonzero(sizes == sizes.max())
    root = int(first[best[np.argmin(first[best])]])
    matrix = sp.csr_matrix((np.ones(graph.stored, dtype=np.int8), (graph.src, graph.dst)), shape=(graph.n, graph.n))
    matrix.sort_indices()
    order = csgraph.breadth_first_order(matrix, root, directed=graph.directed, return_predecessors=False)
    keep = np.zeros(graph.n, dtype=bool)
    keep[order[:size]] = True
    return induced_subgraph(graph, keep, name)


def apply_transform(graph: PublicGraph, transform: dict | None, name: str) -> PublicGraph:
    if transform is None:
        return PublicGraph(name, graph.directed, graph.n, graph.src, graph.dst)
    if transform["kind"] == "largest_component":
        return largest_component(graph, transform["connection"], name)
    if transform["kind"] == "bfs_ball":
        return bfs_ball(graph, transform["size"], name)
    raise ValueError(f"unknown transform {transform!r}")


# ---------------------------------------------------------------------------
# Exact incoming reach profiles: batched BFS, parts, identity, cache
# ---------------------------------------------------------------------------

def _dtype(n: int):
    return np.uint16 if n < 1 << 16 else np.uint32


def _pad(counts: np.ndarray, width: int) -> np.ndarray:
    """Pad cumulative rows to ``width`` with their last value (zero rows stay zero)."""
    if counts.shape[1] == width:
        return counts
    if counts.shape[1] == 0:
        return np.zeros((counts.shape[0], width), dtype=counts.dtype)
    return np.pad(counts, ((0, 0), (0, width - counts.shape[1])), mode="edge")


def _chunk_counts(dist: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Cumulative incoming counts R_v(1..W) and eccentricity for a (rows x n) block of BFS distances."""
    finite = np.where(np.isfinite(dist), dist, 0).astype(np.int64)  # sources at 0 and unreachable both drop out
    ecc = finite.max(axis=1) if finite.size else np.zeros(0, dtype=np.int64)
    width = int(ecc.max()) if ecc.size else 0
    counts = np.zeros((finite.shape[0], width), dtype=np.int64)
    for i in range(finite.shape[0]):
        hist = np.bincount(finite[i], minlength=width + 1)
        hist[0] = 0
        counts[i] = np.cumsum(hist)[1:]
    return counts, ecc


def incoming_batch(matrix: sp.csr_matrix, n: int, start: int, stop: int, chunk: int | None = None,
                   tick: Callable[[], None] | None = None) -> tuple[np.ndarray, np.ndarray]:
    """Reach counts ``counts[i, t-1] = R_v(t)`` and ``ecc[i]`` for scored nodes ``v = start..stop-1``.

    Streaming: BFS (unit-weight Dijkstra from SciPy) runs on chunks of scored nodes so the dense distance
    block stays under about 64 MB.  Rows are padded with their last value (cumulative counts) to the
    widest row; a row's meaningful part is ``counts[i, :ecc[i]]``."""
    chunk = chunk or max(1, min(stop - start, 8_000_000 // max(n, 1)))
    blocks, eccs = [], []
    for lo in range(start, stop, chunk):
        hi = min(lo + chunk, stop)
        dist = csgraph.shortest_path(matrix, method="D", directed=True, unweighted=True,
                                     indices=np.arange(lo, hi))
        counts, ecc = _chunk_counts(dist)
        blocks.append(counts)
        eccs.append(ecc)
        if tick:
            tick()
    width = max((b.shape[1] for b in blocks), default=0)
    counts = np.concatenate([_pad(b, width) for b in blocks]) if blocks else np.zeros((0, 0), dtype=np.int64)
    return counts.astype(_dtype(n)), np.concatenate(eccs).astype(np.int64) if eccs else np.zeros(0, dtype=np.int64)


def batch_digest(counts: np.ndarray, ecc: np.ndarray) -> str:
    """Width-independent digest of the meaningful rows (eccentricity, then ``counts[:ecc]``)."""
    h = hashlib.sha256()
    for row, e in zip(counts, ecc):
        h.update(int(e).to_bytes(4, "little"))
        h.update(row[: int(e)].astype("<u4").tobytes())
    return h.hexdigest()


def profile_id(graph_sha: str, n: int, batch: int, digests: list) -> str:
    return sha256_hex(canonical_json({"v": PROFILE_VERSION, "graph": graph_sha, "n": n, "batch": batch,
                                      "digests": list(digests)}))


def _code_version() -> str:
    source = "".join(inspect.getsource(f) for f in (pack_arrays, _chunk_counts, incoming_batch, batch_digest,
                                                      profile_id))
    return "fcg-public-bfs-1:" + hashlib.sha256(source.encode()).hexdigest()[:16]


CODE_VERSION = _code_version()


def part_bytes(graph_sha: str, n: int, start: int, stop: int, counts, ecc, digest: str | None = None) -> bytes:
    meta = {"kind": "part", "graph": graph_sha, "n": n, "start": start, "stop": stop, "profile": PROFILE_VERSION,
            "digest": batch_digest(counts, ecc) if digest is None else digest}
    return pack_arrays({"counts": counts, "ecc": ecc.astype(np.int32)}, meta)


def read_part(data: bytes, graph_sha: str, n: int, start: int, stop: int) -> tuple[np.ndarray, np.ndarray, str]:
    """Validated part: identity fields, shape, digest recomputed from the arrays."""
    arrays, meta = unpack_arrays(data)
    counts, ecc = arrays.get("counts"), arrays.get("ecc")
    expect = {"kind": "part", "graph": graph_sha, "n": n, "start": start, "stop": stop, "profile": PROFILE_VERSION}
    if (counts is None or ecc is None or {k: meta.get(k) for k in expect} != expect or counts.ndim != 2
            or counts.shape[0] != stop - start or ecc.shape != (stop - start,)
            or counts.dtype != _dtype(n) or (ecc.size and (ecc.min() < 0 or ecc.max() > counts.shape[1]))):
        raise ValueError("part does not match its identity or shape")
    ecc = ecc.astype(np.int64)
    if meta.get("digest") != batch_digest(counts, ecc):
        raise ValueError("part digest mismatch")
    return counts, ecc, meta["digest"]


def cache_key(graph_sha: str, batch: int) -> str:
    return sha256_hex(canonical_json({"graph": graph_sha, "prep": PREPROCESSING_VERSION, "profile": PROFILE_VERSION,
                                      "code": CODE_VERSION, "batch": batch}))


def batch_ranges(n: int, batch: int) -> list[tuple[int, int]]:
    return [(lo, min(lo + batch, n)) for lo in range(0, n, batch)]


@dataclass(frozen=True, eq=False)
class Profile:
    n: int
    counts: np.ndarray  # n x W, cumulative R_v(1..W), padded with the last value
    ecc: np.ndarray     # n, largest finite incoming distance D_v (0: no source reaches v)
    digests: tuple
    profile_id: str

    @property
    def width(self) -> int:
        return int(self.counts.shape[1])


def assemble_profile(graph_sha: str, n: int, batch: int, parts: list) -> Profile:
    """Stitch ``(counts, ecc, digest)`` parts in node order into one profile (pads to the widest part)."""
    width = max((c.shape[1] for c, _, _ in parts), default=0)
    counts = np.concatenate([_pad(c, width) for c, _, _ in parts]) if parts else np.zeros((0, 0), dtype=_dtype(n))
    ecc = np.concatenate([e for _, e, _ in parts])
    digests = tuple(d for _, _, d in parts)
    if counts.shape[0] != n:
        raise ValueError("parts do not cover every node")
    return Profile(n, counts.astype(_dtype(n)), ecc, digests, profile_id(graph_sha, n, batch, list(digests)))


def _read_file(path: Path):
    try:
        return path.read_bytes()
    except OSError:
        return None


def load_cached_profile(graph_sha: str, n: int, batch: int, directory=None) -> Profile | None:
    """Full-profile cache entry, or None when absent or invalid (never trusted without re-verification)."""
    key = cache_key(graph_sha, batch)
    data = _read_file(data_dir(directory) / "cache" / "profile" / f"{key}.npz")
    if data is None:
        return None
    try:
        arrays, meta = unpack_arrays(data)
        counts, ecc = arrays["counts"], arrays["ecc"].astype(np.int64)
        expect = {"kind": "profile", "key": key, "graph": graph_sha, "n": n, "batch": batch}
        if ({k: meta.get(k) for k in expect} != expect or counts.shape[0] != n or ecc.shape != (n,)
                or counts.dtype != _dtype(n) or (n and (ecc.min() < 0 or ecc.max() > counts.shape[1]))):
            return None
        digests = tuple(batch_digest(counts[lo:hi], ecc[lo:hi]) for lo, hi in batch_ranges(n, batch))
        pid = profile_id(graph_sha, n, batch, list(digests))
        if meta.get("profile_id") != pid or meta.get("digests") != list(digests):
            return None
        return Profile(n, counts, ecc, digests, pid)
    except (ValueError, KeyError):
        return None


def store_cached_profile(graph_sha: str, profile: Profile, batch: int, directory=None) -> None:
    key = cache_key(graph_sha, batch)
    meta = {"kind": "profile", "key": key, "graph": graph_sha, "n": profile.n, "batch": batch,
            "profile_id": profile.profile_id, "digests": list(profile.digests)}
    write_atomic(data_dir(directory) / "cache" / "profile" / f"{key}.npz",
                 pack_arrays({"counts": profile.counts, "ecc": profile.ecc.astype(np.int32)}, meta))


def part_cache_path(graph_sha: str, batch: int, start: int, directory=None) -> Path:
    return data_dir(directory) / "cache" / "part" / f"{cache_key(graph_sha, batch)}-{start}.npz"


def compute_part(graph: PublicGraph, graph_sha: str, start: int, stop: int, matrix=None,
                 tick: Callable[[], None] | None = None) -> tuple[np.ndarray, np.ndarray, str]:
    matrix = graph.incoming_csr() if matrix is None else matrix
    counts, ecc = incoming_batch(matrix, graph.n, start, stop, tick=tick)
    return counts, ecc, batch_digest(counts, ecc)


def compute_profile(graph: PublicGraph, batch: int, *, use_cache: bool = True, directory=None,
                    tick: Callable[[], None] | None = None) -> Profile:
    """Profile of every node: full cache, else validated part caches, else BFS (writing both caches)."""
    graph_sha = graph.sha256()
    if use_cache:
        cached = load_cached_profile(graph_sha, graph.n, batch, directory)
        if cached is not None:
            return cached
    matrix, parts = None, []
    for lo, hi in batch_ranges(graph.n, batch):
        part = None
        if use_cache:
            data = _read_file(part_cache_path(graph_sha, batch, lo, directory))
            if data is not None:
                try:
                    part = read_part(data, graph_sha, graph.n, lo, hi)
                except ValueError:
                    part = None
        if part is None:
            matrix = graph.incoming_csr() if matrix is None else matrix
            part = compute_part(graph, graph_sha, lo, hi, matrix, tick)
            if use_cache:
                write_atomic(part_cache_path(graph_sha, batch, lo, directory),
                             part_bytes(graph_sha, graph.n, lo, hi, part[0], part[1]))
        parts.append(part)
        if tick:
            tick()
    profile = assemble_profile(graph_sha, graph.n, batch, parts)
    if use_cache:
        store_cached_profile(graph_sha, profile, batch, directory)
    return profile


# ---------------------------------------------------------------------------
# Quantifier grids and discount coefficients
# ---------------------------------------------------------------------------

def is_exact(setting: dict) -> bool:
    q = setting["quantifier"]
    return q["family"] != "power" or Fraction(q["p"]).denominator == 1


def exact_grid(q: dict, N: int) -> list[Fraction]:
    """Q(k/N) for k = 0..N as exact rationals (integer powers, most, ramp, step)."""
    fam = q["family"]
    rs = [Fraction(k, N) for k in range(N + 1)]
    if fam == "power":
        p = Fraction(q["p"])
        if p.denominator != 1:
            raise ValueError("fractional power has no exact grid")
        return [r ** int(p) for r in rs]
    if fam == "most":
        lo, hi = Fraction(q["lo"]), Fraction(q["hi"])
        return [min(Fraction(1), max(Fraction(0), (r - lo) / (hi - lo))) for r in rs]
    t = Fraction(q["threshold"])
    if fam == "ramp":
        return [min(r / t, Fraction(1)) for r in rs]
    return [Fraction(1) if r >= t else Fraction(0) for r in rs]


def float_grid(q: dict, N: int, exact: list | None = None) -> np.ndarray:
    if exact is not None:
        return np.array([float(x) for x in exact], dtype=np.float64)
    return (np.arange(N + 1, dtype=np.float64) / N) ** float(Fraction(q["p"]))


def discount_values(g: dict, W: int, exact: bool):
    """g(1..W+1) (index t-1) as Fractions or floats."""
    if g["family"] == "harmonic":
        return [Fraction(1, t) if exact else 1.0 / t for t in range(1, W + 2)]
    d = Fraction(g["delta"])
    return [d ** t if exact else float(d) ** t for t in range(1, W + 2)]


def coefficients(g: dict, W: int, exact: bool) -> list:
    """Tail-identity coefficients ``[g(t)-g(t+1) for t<W] + [g(W)]`` for T = W."""
    if W == 0:
        return []
    v = discount_values(g, W, exact)
    return [v[t - 1] - v[t] for t in range(1, W)] + [v[W - 1]]


# ---------------------------------------------------------------------------
# Ranking: classes, tolerance clusters, exact resolution
# ---------------------------------------------------------------------------

@dataclass(frozen=True, eq=False)
class Classes:
    """Nodes with identical (padded) reach rows share a score exactly."""
    n: int
    counts: np.ndarray   # c x W
    ecc: np.ndarray      # c
    sizes: np.ndarray    # c
    inverse: np.ndarray  # n -> class

    @property
    def c(self) -> int:
        return int(self.sizes.size)


def classes_of(profile: Profile) -> Classes:
    n, width = profile.n, profile.width
    if width == 0:
        return Classes(n, np.zeros((1, 0), dtype=profile.counts.dtype), np.zeros(1, dtype=np.int64),
                       np.array([n]), np.zeros(n, dtype=np.int64))
    unique, first, inverse, sizes = np.unique(profile.counts, axis=0, return_index=True, return_inverse=True,
                                              return_counts=True)
    return Classes(n, unique, profile.ecc[first], sizes.astype(np.int64), inverse.reshape(-1))


@dataclass
class _Group:
    classes: list
    value: object  # float, or Fraction when resolved exactly (top member of a merged cluster)
    merged: bool   # unresolved ambiguous cluster merged into one tie group
    bottom: object = None  # lowest member score of a merged cluster (the margin below the group)


def _pairs(m: int) -> int:
    return m * (m - 1) // 2


def rank_classes(scores: np.ndarray, sizes: np.ndarray, exact_fn: Callable[[int], Fraction] | None = None,
                 rel_tol: float = REL_TOL, scale: float | None = None) -> dict:
    """Weak order of classes by descending score with explicit ambiguity accounting.

    Adjacent classes (in float order) whose gap is at most ``rel_tol`` times the larger magnitude (or
    ``scale``) are *ambiguous* and form a cluster.  With ``exact_fn`` the members of every cluster are
    ordered by exact Fractions (equal Fractions tie); without it the cluster is merged into one tie
    group and counted as ambiguous, never silently ordered.  Float gaps above tolerance are ordered by
    float (rounding error is about 1e-15 relative, far below ``rel_tol``)."""
    c = int(scores.size)
    order = np.argsort(-scores, kind="stable")
    s = scores[order]
    if c > 1:
        ref = np.maximum(np.abs(s[:-1]), np.abs(s[1:])) if scale is None else scale
        amb = (s[:-1] - s[1:]) <= rel_tol * ref
    else:
        amb = np.zeros(0, dtype=bool)
    groups: list[_Group] = []
    clusters = resolved = unresolved = in_clusters = 0
    i = 0
    while i < c:
        j = i
        while j < c - 1 and amb[j]:
            j += 1
        members = [int(k) for k in order[i:j + 1]]
        if j == i:
            groups.append(_Group(members, float(s[i]), False))
        else:
            clusters += 1
            in_clusters += len(members)
            if exact_fn is not None:
                values = sorted(((exact_fn(k), k) for k in members), key=lambda vk: vk[0], reverse=True)
                for value, k in values:
                    if groups and groups[-1].value == value and isinstance(groups[-1].value, Fraction):
                        groups[-1].classes.append(k)
                    else:
                        groups.append(_Group([k], value, False))
                resolved += j - i
            else:
                groups.append(_Group(members, float(s[i]), True, float(s[j])))
                unresolved += j - i
        i = j + 1
    certain = ambiguous_pairs = 0
    min_gap, gaps_counted = None, 0
    for g in groups:
        total = int(sum(sizes[k] for k in g.classes))
        within = int(sum(_pairs(int(sizes[k])) for k in g.classes))
        if g.merged:
            certain += within
            ambiguous_pairs += _pairs(total) - within
        else:
            certain += _pairs(total)
    for a, b in zip(groups, groups[1:]):
        va, vb = (a.bottom if a.merged else a.value), b.value
        if isinstance(va, Fraction) and isinstance(vb, Fraction):
            gap = float((va - vb) / va) if va > 0 else None
        else:
            fa, fb = float(va), float(vb)
            gap = (fa - fb) / fa if fa > 0 else None
        if gap is not None:
            gaps_counted += 1
            min_gap = gap if min_gap is None else min(min_gap, gap)
    level_of_class = np.zeros(c, dtype=np.int64)
    for rank, g in enumerate(groups):
        for k in g.classes:
            level_of_class[k] = len(groups) - 1 - rank
    return {"level_of_class": level_of_class, "groups": len(groups), "certain_tied_pairs": certain,
            "ambiguous_pairs": ambiguous_pairs, "min_rel_gap": min_gap, "gaps_counted": gaps_counted,
            "ambiguous_adjacent_pairs": int(amb.sum()), "ambiguous_clusters": clusters,
            "ambiguous_classes": in_clusters, "ambiguous_resolved_exactly": resolved,
            "ambiguous_unresolved": unresolved}


def kendall_tau_b(a: np.ndarray, b: np.ndarray) -> float | None:
    """scipy's tau-b (exact tie handling on the integer weak orders); None when a ranking is constant."""
    if a.size < 2 or np.all(a == a[0]) or np.all(b == b[0]):
        return None
    if np.array_equal(a, b):
        return 1.0  # identical weak orders: tau-b is exactly 1 (the float formula can return 1 - 2e-16)
    value = stats.kendalltau(a, b, variant="b").statistic
    return None if value is None or not math.isfinite(float(value)) else float(value)


def top_k_overlap(a: np.ndarray, b: np.ndarray, k: int) -> dict:
    """Overlap of the top-k node sets of two weak orders (level, then node id: the tie-break is arbitrary)."""
    k = min(k, a.size)
    ids = np.arange(a.size)
    ta = set(np.lexsort((ids, -a))[:k].tolist())
    tb = set(np.lexsort((ids, -b))[:k].tolist())
    cut = lambda x: bool(k < x.size and np.sort(x)[::-1][k - 1] == np.sort(x)[::-1][k])
    return {"overlap": len(ta & tb) / k, "tied_at_cut_a": cut(a), "tied_at_cut_b": cut(b)}


def compare_orders(a: np.ndarray, b: np.ndarray, top_k=TOP_K) -> dict:
    return {"tau_b": kendall_tau_b(a, b), "identical_weak_order": bool(np.array_equal(a, b)),
            "top_k": {str(k): top_k_overlap(a, b, k) for k in top_k}}


def levels_from_exact(values: list) -> np.ndarray:
    """Dense levels (higher value, higher level) of exact comparable values; no tolerance involved."""
    ordered = sorted(set(values))
    index = {v: i for i, v in enumerate(ordered)}
    return np.array([index[v] for v in values], dtype=np.int64)


# ---------------------------------------------------------------------------
# Per-graph analysis context: controls, limits, settings
# ---------------------------------------------------------------------------

def exact_integer_tables(q: dict, g: dict, N: int, W: int) -> dict:
    """Integer tables for exact class scores: Q(k/N) = Qn[k]/Dq and g(t) = Gn[t-1]/Dg (t = 1..W+1), so the
    tail-identity score of a class with eccentricity T is
    ``(sum_{t<T}(Gn[t-1]-Gn[t]) Qn[k_t] + Gn[T-1] Qn[k_T]) / (Dq Dg)`` with all-integer arithmetic."""
    qx = exact_grid(q, N)
    Dq = math.lcm(*(x.denominator for x in qx))
    Qn = [int(x * Dq) for x in qx]
    if g["family"] == "harmonic":
        Dg = math.lcm(*range(1, W + 2))
        Gn = [Dg // t for t in range(1, W + 2)]
    else:
        d = Fraction(g["delta"])
        Dg = d.denominator ** (W + 1)
        Gn = [d.numerator ** t * d.denominator ** (W + 1 - t) for t in range(1, W + 2)]
    return {"Qn": Qn, "Dq": Dq, "Gn": Gn, "Dg": Dg, "qx": qx}


def exact_class_score(row: np.ndarray, T: int, tables: dict) -> Fraction:
    """Exact tail identity of one class with its own D_v = T (PLAN section 4)."""
    if T == 0:
        return Fraction(0)
    Qn, Gn = tables["Qn"], tables["Gn"]
    total = 0
    for t in range(1, T):
        q = Qn[int(row[t - 1])]
        if q:
            total += (Gn[t - 1] - Gn[t]) * q
    total += Gn[T - 1] * Qn[int(row[T - 1])]
    return Fraction(total, tables["Dq"] * tables["Dg"])


class GraphContext:
    """Everything that is shared between the settings of one graph (profile classes, controls, limits)."""

    def __init__(self, name: str, graph_sha: str, profile: Profile, top_k=TOP_K, rel_tol: float = REL_TOL):
        if profile.n < 2:
            raise ValueError("need n >= 2")
        self.name, self.graph_sha, self.profile, self.top_k, self.rel_tol = name, graph_sha, profile, top_k, rel_tol
        self.n, self.N = profile.n, profile.n - 1
        self.classes = classes_of(profile)
        self._discount_cache: dict = {}
        self._cache: dict = {}

    # -- exact distance histogram helpers (independent of Q) ---------------------------------------
    def _hist(self) -> np.ndarray:
        """h_c(t) = number of sources at distance exactly t, per class (c x W), exact integers."""
        counts = self.classes.counts.astype(np.int64)
        return np.diff(counts, axis=1, prepend=0) if counts.shape[1] else counts

    def harmonic_centrality_levels(self) -> np.ndarray:
        """sum_u 1/d(u,v) / N as exact integers scaled by lcm(1..W): exact weak order, no tolerance."""
        if "harmonic" not in self._cache:
            h = self._hist()
            L = math.lcm(*range(1, h.shape[1] + 1)) if h.shape[1] else 1
            vals = [sum(int(h[i, t]) * (L // (t + 1)) for t in np.flatnonzero(h[i]).tolist()) for i in range(self.classes.c)]
            self._cache["harmonic"] = levels_from_exact(vals)[self.classes.inverse]
        return self._cache["harmonic"]

    def closeness_levels(self) -> np.ndarray:
        """Wasserman-Faust closeness (R/N)(R/sum d), 0 when R = 0: exact Fractions."""
        if "closeness" not in self._cache:
            h = self._hist()
            W = h.shape[1]
            R = self.classes.counts[:, -1].astype(np.int64) if W else np.zeros(self.classes.c, dtype=np.int64)
            S = (h * np.arange(1, W + 1)).sum(axis=1) if W else np.zeros(self.classes.c, dtype=np.int64)
            vals = [Fraction(int(r) * int(r), self.N * int(s)) if r else Fraction(0) for r, s in zip(R, S)]
            self._cache["closeness"] = levels_from_exact(vals)[self.classes.inverse]
        return self._cache["closeness"]

    def linear_control(self, g: dict) -> tuple[np.ndarray, np.ndarray]:
        """Q(r)=r with discount g from exact-distance counts, (1/N) sum_t h(t) g(t), in exact integer
        arithmetic: the independent formula behind the power p=1 reach form.  Returns (levels, float scores)."""
        key = ("linear", canonical_json(g))
        if key not in self._cache:
            h = self._hist()
            W = h.shape[1]
            if g["family"] == "harmonic":
                den = math.lcm(*range(1, W + 1)) if W else 1
                weight = [den // t for t in range(1, W + 1)]
            else:
                d = Fraction(g["delta"])
                den = d.denominator ** W
                weight = [d.numerator ** t * d.denominator ** (W - t) for t in range(1, W + 1)]
            vals = [sum(int(h[i, t]) * weight[t] for t in np.flatnonzero(h[i]).tolist()) for i in range(self.classes.c)]
            levels = levels_from_exact(vals)
            floats = np.array([v / (den * self.N) for v in vals], dtype=np.float64)
            self._cache[key] = (levels[self.classes.inverse], floats[self.classes.inverse])
        return self._cache[key]

    # -- limits --------------------------------------------------------------------------------
    def high_power_limit_levels(self) -> np.ndarray:
        """p -> infinity ordering: lexicographic minimisation of the descending incoming-distance vector
        (unreachable = largest), per research/s3-power-limit-proofs.md; exact integer keys.  Valid for
        every strictly decreasing positive discount (harmonic, exponential)."""
        if "limit_high" not in self._cache:
            h = self._hist()
            far = self.n + 1
            keys = []
            for i in range(self.classes.c):
                key, R = [], int(self.classes.counts[i, -1]) if h.shape[1] else 0
                if self.N - R > 0:
                    key += [far, self.N - R]
                for t in range(h.shape[1] - 1, -1, -1):
                    if h[i, t]:
                        key += [t + 1, int(h[i, t])]
                keys.append(tuple(key))
            ranked = levels_from_exact(keys)  # a smaller key is better: reverse so that a higher level is better
            self._cache["limit_high"] = (ranked.max() - ranked)[self.classes.inverse]
        return self._cache["limit_high"]

    def low_power_limit_levels(self, g: dict) -> tuple[np.ndarray, dict]:
        """p -> 0 first-order ordering: reach>0 nodes by B_v = sum_t b_t log r_v(t) (all share A_v = g(1)),
        reach=0 nodes last.  Float with tolerance; ambiguous clusters are merged and reported."""
        key = ("limit_low", canonical_json(g))
        if key not in self._cache:
            W = self.classes.counts.shape[1]
            coef = np.array(coefficients(g, W, False))
            counts = self.classes.counts.astype(np.float64)
            positive = counts[:, 0] > 0 if W else np.zeros(self.classes.c, dtype=bool)
            with np.errstate(divide="ignore"):
                logs = np.log(np.where(counts > 0, counts, 1.0) / self.N)
            B = (logs * coef).sum(axis=1) if W else np.zeros(self.classes.c)
            scale = float(np.abs(B[positive]).max()) if positive.any() else 1.0
            B = np.where(positive, B, B[positive].min() - 1.0 - scale if positive.any() else 0.0)
            r = rank_classes(B, self.classes.sizes, None, self.rel_tol, scale=max(scale, 1e-300))
            self._cache[key] = (r["level_of_class"][self.classes.inverse], r)
        return self._cache[key]

    # -- a setting -------------------------------------------------------------------------------
    def setting_scores(self, setting: dict) -> tuple[np.ndarray, Callable | None]:
        """Float class scores and (for exact-rational settings) the exact per-class resolver."""
        setting = normalize_setting(setting)
        q, g = setting["quantifier"], setting["discount"]
        W, N = self.classes.counts.shape[1], self.N
        exact = is_exact(setting)
        tables = exact_integer_tables(q, g, N, W) if exact else None
        qf = float_grid(q, N, tables["qx"] if exact else None)
        coef = np.array(coefficients(g, W, False), dtype=np.float64)
        counts = self.classes.counts
        scores = np.zeros(self.classes.c, dtype=np.float64)
        for t in range(W):
            scores += coef[t] * qf[counts[:, t]]
        if not exact:
            return scores, None
        ecc = self.classes.ecc

        def resolve(k: int) -> Fraction:
            return exact_class_score(counts[k], int(ecc[k]), tables)
        return scores, resolve

    def evaluate(self, setting: dict) -> tuple[dict, dict]:
        """Result dict (JSON-strict) and arrays (node levels, node float scores) for one setting."""
        setting = normalize_setting(setting)
        scores, resolve = self.setting_scores(setting)
        r = rank_classes(scores, self.classes.sizes, resolve, self.rel_tol)
        levels = r["level_of_class"][self.classes.inverse]
        total = _pairs(self.n)
        q, g = setting["quantifier"], setting["discount"]
        linear, _ = self.linear_control(g)
        compare = {"linear_same_discount": compare_orders(levels, linear, self.top_k),
                   "harmonic_centrality": compare_orders(levels, self.harmonic_centrality_levels(), self.top_k),
                   "closeness_wf": compare_orders(levels, self.closeness_levels(), self.top_k)}
        if q["family"] == "power":
            compare["high_power_limit"] = compare_orders(levels, self.high_power_limit_levels(), self.top_k)
            low, low_rank = self.low_power_limit_levels(g)
            compare["low_power_limit"] = compare_orders(levels, low, self.top_k)
            compare["low_power_limit"]["limit_ambiguous_pairs"] = low_rank["ambiguous_pairs"]
        result = {
            "ranking_version": RANKING_VERSION, "graph": self.name, "graph_sha256": self.graph_sha,
            "profile_id": self.profile.profile_id, "setting_id": setting["id"], "n": self.n,
            "arithmetic": "exact-rational" if resolve is not None else "float-tolerance",
            "rel_tol": self.rel_tol, "classes": self.classes.c, "groups": r["groups"],
            "ties": {"certain_pair_fraction": r["certain_tied_pairs"] / total,
                     "ambiguous_pair_fraction": r["ambiguous_pairs"] / total,
                     "merged_pair_fraction": (r["certain_tied_pairs"] + r["ambiguous_pairs"]) / total},
            "margins": {"min_rel_gap": r["min_rel_gap"], "gaps_counted": r["gaps_counted"],
                        "ambiguous_adjacent_pairs": r["ambiguous_adjacent_pairs"],
                        "ambiguous_clusters": r["ambiguous_clusters"], "ambiguous_classes": r["ambiguous_classes"],
                        "ambiguous_resolved_exactly": r["ambiguous_resolved_exactly"],
                        "ambiguous_unresolved": r["ambiguous_unresolved"]},
            "compare": compare,
        }
        node_scores = scores[self.classes.inverse]
        return result, {"levels": levels.astype(np.uint32), "scores": node_scores}


# ---------------------------------------------------------------------------
# Settings of the S5.4 analysis
# ---------------------------------------------------------------------------

POWER_PATH = ("1/1000", "1/100", "1/10", "1/4", "1/2", "1", "3/2", "2", "4", "8", "16", "32")
PATH_DISCOUNTS = ({"family": "harmonic"}, {"family": "exponential", "delta": "1/2"})


def analysis_settings() -> list[dict]:
    """The 48-setting pilot grid plus the andness power path (harmonic and exponential 1/2 discounts)."""
    settings = {s["id"]: s for s in default_settings()}
    for p in POWER_PATH:
        for g in PATH_DISCOUNTS:
            s = make_setting({"family": "power", "p": p}, g)
            settings.setdefault(s["id"], s)
    return list(settings.values())


# ---------------------------------------------------------------------------
# Independent checks (library BFS through NetworkX; shares no code with the SciPy path)
# ---------------------------------------------------------------------------

def oracle_counts(nx_graph, node: int) -> tuple[int, tuple[int, ...]]:
    """(D_v, (R_v(1), ..., R_v(D_v))) from the library's own incoming BFS (``scores``)."""
    from .scores import _incoming_distances
    distances = [d for d in _incoming_distances(nx_graph, node).values() if d > 0]
    if not distances:
        return 0, ()
    hist = np.bincount(distances)
    return int(max(distances)), tuple(int(x) for x in np.cumsum(hist)[1:])


def sample_nodes(n: int, k: int, seed: str) -> list[int]:
    """Deterministic sample of ``min(k, n)`` nodes from a string seed (no global RNG)."""
    ranked = sorted(range(n), key=lambda v: hashlib.sha256(f"{seed}:{v}".encode()).digest())
    return sorted(ranked[: min(k, n)])


def oracle_check(nx_graph, counts: np.ndarray, ecc: np.ndarray, nodes: list, first: int = 0) -> list[str]:
    """Compare stored rows (``counts[node - first]``) with the NetworkX-based oracle; returns error strings."""
    errors = []
    for v in nodes:
        D, ref = oracle_counts(nx_graph, v)
        row = counts[v - first]
        if int(ecc[v - first]) != D or tuple(int(x) for x in row[:D]) != ref \
                or (D < row.size and np.any(row[D:] != (ref[-1] if ref else 0))):
            errors.append(f"node {v}: stored reach row differs from the independent BFS")
    return errors


def sanity_checks(graph: PublicGraph, profile: Profile, k: int = 300, seed: str = "s5",
                  forward: bool = False) -> dict:
    """Oracle on sampled nodes, reachable-pair totals, and (optionally) a forward-BFS total (other orientation)."""
    nodes = sample_nodes(graph.n, k, f"{seed}:{graph.name}")
    nxg = graph.to_networkx()
    errors = oracle_check(nxg, profile.counts, profile.ecc, nodes)
    pairs = int(sum(int(profile.counts[v, e - 1]) for v, e in enumerate(profile.ecc.tolist()) if e))
    out = {"sampled_nodes": len(nodes), "oracle_errors": errors[:5], "oracle_error_count": len(errors),
           "reachable_pairs": pairs, "max_ecc": int(profile.ecc.max()) if profile.n else 0}
    if not graph.directed:
        sizes = np.bincount(components(graph, "weak"))
        out["reachable_pairs_independent"] = int((sizes * (sizes - 1)).sum())
        out["reachable_pairs_match"] = out["reachable_pairs_independent"] == pairs
    elif forward:
        fwd = incoming_forward_total(graph)
        out["reachable_pairs_independent"], out["reachable_pairs_match"] = fwd, fwd == pairs
    if graph.n <= 1500:
        from .scores import incoming_profile
        bad = 0
        for v in sample_nodes(graph.n, 25, f"{seed}:lib:{graph.name}"):
            lib = incoming_profile(nxg, v).counts
            row = [int(x) for x in profile.counts[v]] + [int(profile.counts[v][-1]) if profile.width else 0] * (
                graph.n - 1 - profile.width)
            bad += tuple(row) != lib
        out["library_incoming_profile_mismatches"] = bad
    return out


def incoming_forward_total(graph: PublicGraph, batch: int = 512) -> int:
    """Total reachable ordered pairs counted by BFS on the *forward* orientation (outgoing reach)."""
    matrix = graph.incoming_csr().T.tocsr()
    total = 0
    for lo, hi in batch_ranges(graph.n, batch):
        counts, ecc = incoming_batch(matrix, graph.n, lo, hi)
        total += int(sum(int(counts[i, e - 1]) for i, e in enumerate(ecc.tolist()) if e))
    return total


# ---------------------------------------------------------------------------
# Resource measurement and a command line for dry runs
# ---------------------------------------------------------------------------

def peak_rss_mb() -> float:
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0


def analyze_graph(graph: PublicGraph, *, batch: int = 512, settings=None, use_cache: bool = False,
                  directory=None, check: bool = False) -> dict:
    """Profile + every setting; returns timings, resource use and compact per-setting summaries."""
    t0 = time.perf_counter()
    profile = compute_profile(graph, batch, use_cache=use_cache, directory=directory)
    t_bfs = time.perf_counter() - t0
    t1 = time.perf_counter()
    context = GraphContext(graph.name, graph.sha256(), profile)
    out = {}
    for s in (analysis_settings() if settings is None else settings):
        result, _ = context.evaluate(s)
        out[result["setting_id"]] = result
    report = {"graph": graph.name, "n": graph.n, "bfs_arcs": graph.arcs, "profile_width": profile.width,
              "profile_id": profile.profile_id, "bfs_seconds": t_bfs, "ranking_seconds": time.perf_counter() - t1,
              "peak_rss_mb": peak_rss_mb(), "results": out}
    if check:
        report["sanity"] = sanity_checks(graph, profile, forward=True)
    return report


def main(argv=None) -> int:
    import argparse
    parser = argparse.ArgumentParser(description="Dry run of the exact public-graph analysis on one graph file.")
    parser.add_argument("name", help="panel entry name (reads <data>/graphs/<name>.fcgg)")
    parser.add_argument("--data", default=None)
    parser.add_argument("--batch", type=int, default=512)
    parser.add_argument("--grid-only", action="store_true", help="skip the andness path extras")
    parser.add_argument("--summary", action="store_true", help="print timings and sanity checks only")
    parser.add_argument("--check", action="store_true", help="oracle sample, reachable-pair totals (forward BFS)")
    args = parser.parse_args(argv)
    path = data_dir(args.data) / "graphs" / f"{args.name}.fcgg"
    graph = graph_from_bytes(args.name, path.read_bytes())
    settings = default_settings() if args.grid_only else None
    report = analyze_graph(graph, batch=args.batch, settings=settings, use_cache=False, check=args.check)
    if args.summary:
        report = {k: v for k, v in report.items() if k != "results"}
    print(json.dumps(report, sort_keys=True, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
