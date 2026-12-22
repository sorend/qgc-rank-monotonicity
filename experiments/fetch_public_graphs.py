#!/usr/bin/env python3
"""S5.1/S5.2: download, verify and preprocess the public-graph panel (SNAP).

Raw files go to ``experiments/data/raw/``, preprocessed canonical graphs to ``experiments/data/graphs/``
(both git-ignored through ``experiments/data/.gitignore``).  The committed manifest
``research/s5-public-manifest.json`` records original and preprocessed counts and SHA-256 checksums.
Once a checksum is in the manifest, a download or a preprocessed graph that differs is refused; nothing is
silently overwritten.  Downloads use ``curl`` (one attempt, no hidden retries).  See
``experiments/README.md`` for the parameters.
"""
import argparse
import datetime
import hashlib
import json
import os
import subprocess
import sys
import uuid
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from fuzzy_closeness import public_graphs as pg  # noqa: E402

MANIFEST = ROOT / "research" / "s5-public-manifest.json"
CONFIG = ROOT / "experiments" / "configs" / "public.json"
MANIFEST_VERSION = "fcg-public-manifest-1"
USER_AGENT = "Mozilla/5.0 (X11; Linux x86_64) fuzzy-closeness-research/0.1"
CHECKED = "2026-11-08"

TERMS = {
    "snap_page_license_statement": "none: the dataset page states no licence or terms of use",
    "access": "anonymous HTTPS download, no registration",
    "general_snap_statement": "https://snap.stanford.edu/data/ asks users to cite the dataset sources and SNAP "
                              "(Leskovec and Krevl, SNAP Datasets, 2014); no licence text is published there",
    "redistribution": "unspecified: raw and preprocessed files are not committed, only counts and checksums",
    "checked": CHECKED,
}
CITATIONS = {
    "email-Eu-core": ["Yin, Benson, Leskovec, Gleich. Local Higher-order Graph Clustering. KDD 2017",
                      "Leskovec, Kleinberg, Faloutsos. Graph Evolution: Densification and Shrinking Diameters. "
                      "ACM TKDD 1(1), 2007"],
    "ca-GrQc": ["Leskovec, Kleinberg, Faloutsos. ACM TKDD 1(1), 2007"],
    "p2p-Gnutella08": ["Leskovec, Kleinberg, Faloutsos. ACM TKDD 1(1), 2007",
                       "Ripeanu, Foster, Iamnitchi. Mapping the Gnutella Network. IEEE Internet Computing, 2002"],
    "wiki-Vote": ["Leskovec, Huttenlocher, Kleinberg. Signed Networks in Social Media. CHI 2010",
                  "Leskovec, Huttenlocher, Kleinberg. Predicting Positive and Negative Links in Online Social "
                  "Networks. WWW 2010"],
    "soc-sign-bitcoinotc": ["Kumar, Spezzano, Subrahmanian, Faloutsos. Edge Weight Prediction in Weighted Signed "
                            "Networks. ICDM 2016 (the page asks to cite it)"],
    "ego-Facebook": ["McAuley, Leskovec. Learning to Discover Social Circles in Ego Networks. NIPS 2012"],
    "roadNet-PA": ["Leskovec, Lang, Dasgupta, Mahoney. Community Structure in Large Networks. "
                   "Internet Mathematics 6(1), 2009"],
}
ROLES = {
    "email-Eu-core": "required; directed, dense-ish (25k arcs), one giant WCC with 19 stragglers, SCC 803 of 1005",
    "email-Eu-core-scc": "sensitivity: strongly connected variant (the regime of the high-power limit theorem)",
    "ca-GrQc": "required; undirected, many components (unreachable sources dominate), sparse",
    "ca-GrQc-lcc": "sensitivity: largest connected component only (4,158 nodes), labelled variant",
    "p2p-Gnutella08": "required; directed, sparse, one WCC but SCC covers only a third of the nodes",
    "p2p-Gnutella08-scc": "sensitivity: strongly connected variant of the Gnutella snapshot",
    "wiki-Vote": "directed vote network, heavy-tailed in-degree (large leaves with zero in-degree), 103k arcs",
    "soc-sign-bitcoinotc": "directed trust network (signs and ratings discarded, repeated ratings merged), many "
                           "zero-in-degree raters",
    "ego-Facebook": "undirected, connected, dense (88k edges), small diameter: a no-unreachable-source baseline",
    "roadNet-PA-bfs5000": "undirected sparse planar-like graph with a large diameter: a derived 5,000-node BFS "
                          "ball of the Pennsylvania road network (not the full network)",
}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def atomic(path: Path, data: bytes) -> None:
    pg.write_atomic(path, data)


def load_manifest() -> dict:
    if MANIFEST.exists():
        return json.loads(MANIFEST.read_text())
    return {"manifest_version": MANIFEST_VERSION, "preprocessing_version": pg.PREPROCESSING_VERSION,
            "terms": TERMS, "sources": {}, "panel": {}}


def save_manifest(manifest: dict) -> None:
    atomic(MANIFEST, (json.dumps(manifest, indent=1, sort_keys=True, allow_nan=False) + "\n").encode())


def curl(url: str, target: Path) -> dict:
    """One curl download (follow redirects, fail on HTTP errors); returns the HEAD response headers."""
    head = subprocess.run(["curl", "-sSIL", "-A", USER_AGENT, url], capture_output=True, text=True, check=True).stdout
    headers = {}
    for line in head.splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            headers[k.strip().lower()] = v.strip()
    tmp = target.with_name("." + target.name + "." + uuid.uuid4().hex + ".tmp")
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        subprocess.run(["curl", "-sS", "-L", "--fail", "-A", USER_AGENT, "-o", str(tmp), url], check=True)
        os.replace(tmp, target)
    finally:
        tmp.unlink(missing_ok=True)
    return {k: headers[k] for k in ("last-modified", "content-length", "etag") if k in headers}


class Refusal(Exception):
    pass


def ensure_raw(name: str, spec: dict, manifest: dict, data: Path, verify_only: bool, refresh: bool) -> bytes:
    path = data / "raw" / spec["url"].rsplit("/", 1)[1]
    entry = manifest["sources"].get(name)
    if refresh or not path.exists():
        if verify_only:
            raise Refusal(f"{name}: raw file {path} is missing (verify-only does not download)")
        if path.exists():
            path.rename(path.with_name(path.name + ".previous"))
        headers = curl(spec["url"], path)
    else:
        headers = None
    raw = path.read_bytes()
    digest = sha(raw)
    if entry is None and verify_only:
        raise Refusal(f"{name}: no manifest entry to verify against")
    if entry is not None and entry["raw_sha256"] != digest:
        raise Refusal(f"{name}: raw checksum {digest} differs from the manifest {entry['raw_sha256']}; "
                      f"refusing (the file is kept at {path}; remove the manifest entry deliberately to re-freeze)")
    if entry is None:
        pairs = pg.parse_edge_list(raw, spec["columns"], spec["separator"])
        manifest["sources"][name] = {
            "url": spec["url"], "page": spec["page"], "file": path.name, "raw_sha256": digest, "raw_bytes": len(raw),
            "retrieved_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "http": headers or {}, "directed": spec["directed"], "terms": TERMS, "citations": CITATIONS[name],
            "snap_reported": spec["snap"], "first_seen_unverified": True,
            "edge_list_rows": int(pairs.shape[0])}
    return raw


def build(entry: dict, raws: dict) -> tuple:
    spec = pg.SOURCES[entry["source"]]
    pairs = pg.parse_edge_list(raws[entry["source"]], spec["columns"], spec["separator"])
    base, counts = pg.preprocess_pairs(entry["source"], pairs, spec["directed"])
    graph = pg.apply_transform(base, entry["transform"], entry["name"])
    return base, counts, graph


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--data", default=str(pg.DATA_DIR), help="data directory (default experiments/data)")
    parser.add_argument("--only", nargs="+", metavar="NAME", help="panel entries to process (default: all)")
    parser.add_argument("--verify-only", action="store_true", help="no network: verify existing raw files, "
                        "rebuild graphs and compare every checksum with the manifest")
    parser.add_argument("--refresh", action="store_true", help="download again (the old file is kept as .previous)")
    parser.add_argument("--emit-config", action="store_true", help="write experiments/configs/public.json "
                        "from the manifest (all panel entries)")
    args = parser.parse_args(argv)
    data = Path(args.data)
    (data / "raw").mkdir(parents=True, exist_ok=True)
    (data / "graphs").mkdir(parents=True, exist_ok=True)
    gitignore = data / ".gitignore"
    if not gitignore.exists():
        gitignore.write_text("*\n!.gitignore\n")

    manifest = load_manifest()
    names = {e["name"] for e in pg.PANEL}
    selected = [e for e in pg.PANEL if args.only is None or e["name"] in args.only]
    if args.only and set(args.only) - names:
        print(f"unknown panel entries: {sorted(set(args.only) - names)}", file=sys.stderr)
        return 2
    raws, bases = {}, {}
    try:
        for entry in selected:
            src = entry["source"]
            if src not in raws:
                raws[src] = ensure_raw(src, pg.SOURCES[src], manifest, data, args.verify_only, args.refresh)
        for entry in selected:
            name, src = entry["name"], entry["source"]
            base, counts, graph = build(entry, raws)
            if src not in bases:
                bases[src] = (base, counts)
                src_entry = manifest["sources"][src]
                src_entry["original"] = counts["original"]
                src_entry["removed"] = counts["removed"]
                src_entry["preprocessed"] = pg.graph_stats(base)
                src_entry["preprocessed_graph_sha256"] = base.sha256()
                src_entry["preprocessing_version"] = pg.PREPROCESSING_VERSION
            if graph.n > pg.MAX_PANEL_NODES or graph.arcs > pg.MAX_PANEL_ARCS:
                raise Refusal(f"{name}: {graph.n} nodes / {graph.arcs} arcs exceed the panel cap "
                              f"({pg.MAX_PANEL_NODES} / {pg.MAX_PANEL_ARCS})")
            body = graph.to_bytes()
            digest = sha(body)
            previous = manifest["panel"].get(name)
            if previous is not None and previous["graph_sha256"] != digest:
                raise Refusal(f"{name}: preprocessed graph checksum {digest} differs from the manifest "
                              f"{previous['graph_sha256']}; refusing to continue")
            if previous is None:
                manifest["panel"][name] = {
                    "source": src, "transform": entry["transform"], "role": ROLES[name],
                    "graph_sha256": digest, "graph_bytes": len(body), "stats": pg.graph_stats(graph)}
            elif previous.get("transform") != entry["transform"] or previous["source"] != src:
                raise Refusal(f"{name}: the panel definition differs from the manifest")
            path = data / "graphs" / f"{name}.fcgg"
            if path.exists() and sha(path.read_bytes()) != digest:
                raise Refusal(f"{name}: existing {path} differs from the freshly preprocessed graph")
            if not path.exists():
                atomic(path, body)
            stats = manifest["panel"][name]["stats"]
            print(f"{name}: n={graph.n} {'arcs' if graph.directed else 'edges'}={graph.stored} "
                  f"sha256={digest[:16]}... components(weak)={stats['weak_components']}")
    except Refusal as exc:
        print(f"REFUSED: {exc}", file=sys.stderr)
        return 1
    except subprocess.CalledProcessError as exc:
        print(f"download failed ({exc}); nothing was written to the manifest", file=sys.stderr)
        return 1
    manifest["preprocessing_version"] = pg.PREPROCESSING_VERSION
    if not args.verify_only:
        save_manifest(manifest)
    if args.emit_config:
        if set(manifest["panel"]) != names:
            print("manifest does not cover the full panel; run without --only first", file=sys.stderr)
            return 1
        config = {"graphs": [{"name": e["name"], "sha256": manifest["panel"][e["name"]]["graph_sha256"],
                              "n": manifest["panel"][e["name"]]["stats"]["nodes"],
                              "directed": manifest["panel"][e["name"]]["stats"]["directed"]} for e in pg.PANEL],
                  "bfs_batch": 512,
                  "settings": pg.analysis_settings(),
                  "validation": {"seed": 20261108, "full_graph_max_n": 1500, "sample_batches": 2,
                                 "sample_nodes": 100, "sample_settings": 3}}
        atomic(CONFIG, (json.dumps(config, indent=1, sort_keys=True, allow_nan=False) + "\n").encode())
        print(f"wrote {CONFIG}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
