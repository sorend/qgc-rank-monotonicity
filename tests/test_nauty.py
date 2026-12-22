"""nauty wrapper tests: parsers, known class counts, deterministic shards, tool identity.

These need the nauty binaries (``FCG_NAUTY_DIR`` or ``~/.local/share/fcg-nauty``, see experiments/README.md);
they fail, never skip, when the tool is missing.  pynauty is a dev-only oracle: canonical certificates decide
whether two generated graphs are isomorphic.
"""
import hashlib
import os
from pathlib import Path
import random
import stat

import networkx as nx
import pynauty
import pytest

from fuzzy_closeness import nauty


def certificate(cls, n, pairs):
    directed = cls == 'digraphs'
    adjacency = {v: [] for v in range(n)}
    for u, v in pairs:
        adjacency[u].append(v)
    if not directed:
        for u, v in pairs:
            adjacency[v].append(u)
    return pynauty.certificate(pynauty.Graph(n, directed=directed, adjacency_dict=adjacency))


def collect(cls, n, res=0, mod=1):
    stream = nauty.ShardStream(cls, n, res, mod)
    return list(stream), stream


# --- parsers -----------------------------------------------------------------------------------------

def test_graph6_parser_matches_networkx_and_round_trips():
    rng = random.Random(1)
    for n in (0, 1, 2, 3, 5, 6, 7, 9, 12):
        for _ in range(20):
            g = nx.gnp_random_graph(n, rng.random(), seed=rng.randrange(10 ** 6))
            code = nx.to_graph6_bytes(g, header=False).decode().strip()
            size, edges = nauty.parse_graph6(code)
            assert size == n and set(edges) == {tuple(sorted(e)) for e in g.edges()} and list(edges) == sorted(edges)
            assert nauty.encode_graph6(n, edges) == code


def test_digraph6_hand_checked_examples():
    # '&BG_': n = 3, 9 row-major bits 001 000 100 -> arcs 0->2 and 2->0 (a reciprocal pair plus an isolate)
    assert nauty.parse_digraph6('&BG_') == (3, ((0, 2), (2, 0)))
    # '&AO': n = 2, bits 0100 + padding 00 = 010000 = 16 -> the single arc 0->1
    assert nauty.parse_digraph6('&AO') == (2, ((0, 1),))
    assert nauty.parse_digraph6('&A?') == (2, ())
    # both arcs of n = 2: bits 0110 00 = 24 -> 'W'
    assert nauty.parse_digraph6('&AW') == (2, ((0, 1), (1, 0)))
    assert nauty.encode_digraph6(3, [(0, 2), (2, 0)]) == '&BG_'


def test_digraph6_round_trips_random_digraphs():
    rng = random.Random(2)
    for n in (1, 2, 4, 5, 7, 11):
        for _ in range(25):
            arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.4]
            code = nauty.encode_digraph6(n, arcs)
            assert nauty.parse_digraph6(code) == (n, tuple(arcs))


@pytest.mark.parametrize('code', ['', '&', '&B', '&BG', '&BG_x', '&B\x20_', '&C~??'])
def test_digraph6_rejects_malformed_codes(code):
    with pytest.raises(ValueError):
        nauty.parse_digraph6(code)


def test_digraph6_rejects_loops_and_padding_bits():
    with pytest.raises(ValueError, match='loop'):
        nauty.parse_digraph6('&A_')  # bit (0,0) set
    with pytest.raises(ValueError, match='padding'):
        nauty.parse_digraph6('&A@')  # the last padding bit set
    with pytest.raises(ValueError):
        nauty.parse_digraph6('Bw')  # graph6, not digraph6


@pytest.mark.parametrize('code', ['', 'B', 'Bww', 'B\x20', '&Bw', ':Bw'])
def test_graph6_rejects_malformed_codes(code):
    with pytest.raises(ValueError):
        nauty.parse_graph6(code)


# --- known counts --------------------------------------------------------------------------------------

@pytest.mark.parametrize('cls, ns', [('digraphs', range(2, 6)), ('undirected_connected', range(2, 9)),
                                     ('undirected_all', range(2, 9))])
def test_class_sizes_match_the_known_counts(cls, ns):
    for n in ns:
        graphs, stream = collect(cls, n)
        assert len(graphs) == stream.generated == nauty.KNOWN_COUNTS[cls][n], (cls, n)


def test_n9_counts_match_the_known_counts():
    for cls in ('undirected_connected', 'undirected_all'):
        stream = nauty.ShardStream(cls, 9)
        assert sum(1 for _ in stream) == stream.generated == nauty.KNOWN_COUNTS[cls][9]


def test_known_count_tables_are_the_published_sequences():
    assert [nauty.KNOWN_COUNTS['digraphs'][n] for n in range(2, 7)] == [3, 16, 218, 9608, 1540944]
    assert [nauty.KNOWN_COUNTS['undirected_connected'][n] for n in range(2, 10)] == [
        1, 2, 6, 21, 112, 853, 11117, 261080]
    assert [nauty.KNOWN_COUNTS['undirected_all'][n] for n in range(2, 10)] == [
        2, 4, 11, 34, 156, 1044, 12346, 274668]


# --- the classes are what they claim -------------------------------------------------------------------

def test_two_node_digraphs_include_the_reciprocal_pair():
    graphs, _ = collect('digraphs', 2)
    assert sorted(pairs for _, _, pairs in graphs) == [(), ((0, 1),), ((0, 1), (1, 0))]


def test_digraphs_are_loopless_pairwise_non_isomorphic_and_certificates_are_unique():
    for n in (3, 4, 5):
        graphs, _ = collect('digraphs', n)
        assert all(u != v for _, _, pairs in graphs for u, v in pairs)
        certs = {certificate('digraphs', n, pairs) for _, _, pairs in graphs}
        assert len(certs) == len(graphs) == nauty.KNOWN_COUNTS['digraphs'][n]


@pytest.mark.parametrize('cls, n', [('undirected_connected', 7), ('undirected_all', 6)])
def test_undirected_classes_have_unique_certificates(cls, n):
    graphs, _ = collect(cls, n)
    assert len({certificate(cls, n, pairs) for _, _, pairs in graphs}) == len(graphs)
    assert all(u < v for _, _, pairs in graphs for u, v in pairs)


def test_connected_class_is_connected_and_all_class_contains_disconnected_graphs():
    connected, _ = collect('undirected_connected', 6)
    assert all(nx.is_connected(nx.Graph(list(p)) if p else nx.empty_graph(6)) and
               nx.Graph(list(p)).number_of_nodes() == 6 for _, _, p in connected)
    everything, _ = collect('undirected_all', 5)
    flags = [nx.is_connected(nx.Graph(list(pairs)) if len({v for e in pairs for v in e}) == 5 else nx.empty_graph(5))
             for _, _, pairs in everything]
    assert not all(flags) and any(flags)
    assert any(not pairs for _, _, pairs in everything)  # the edgeless graph


# --- shards ----------------------------------------------------------------------------------------------

@pytest.mark.parametrize('cls, n, mod', [('digraphs', 4, 3), ('digraphs', 5, 7), ('undirected_connected', 7, 5),
                                         ('undirected_all', 6, 4), ('undirected_connected', 8, 6)])
def test_shard_union_equals_the_full_enumeration_without_duplicates(cls, n, mod):
    full, _ = collect(cls, n)
    codes = []
    for res in range(mod):
        shard, stream = collect(cls, n, res, mod)
        assert stream.generated == len(shard)
        codes += [c for c, _, _ in shard]
    assert len(codes) == len(set(codes)) == len(full)
    assert set(codes) == {c for c, _, _ in full}
    # the same isomorphism classes, decided by pynauty rather than by code equality
    certs = {certificate(cls, n, pairs) for _, _, pairs in full}
    shard_certs = [certificate(cls, n, nauty.parse(cls, c)[1]) for c in codes]
    assert len(shard_certs) == len(set(shard_certs)) and set(shard_certs) == certs


def test_shards_are_deterministic_and_nonempty_overall():
    a, _ = collect('digraphs', 5, 2, 4)
    b, _ = collect('digraphs', 5, 2, 4)
    assert a == b
    sizes = [len(collect('digraphs', 5, r, 4)[0]) for r in range(4)]
    assert sum(sizes) == 9608 and all(sizes)


def test_empty_shards_are_legal_and_accounted():
    graphs, stream = collect('undirected_connected', 3, 5, 6)
    assert graphs == [] or stream.generated == len(graphs)
    assert stream.generated == len(graphs)


@pytest.mark.parametrize('args', [('nope', 4, 0, 1), ('digraphs', 1, 0, 1), ('digraphs', 7, 0, 1),
                                  ('undirected_connected', 10, 0, 1), ('digraphs', 4, 2, 2), ('digraphs', 4, -1, 2),
                                  ('digraphs', 4, 0, 0), ('digraphs', True, 0, 1)])
def test_invalid_shard_arguments_are_refused(args):
    with pytest.raises(ValueError):
        nauty.ShardStream(*args)


# --- tool identity and failure handling --------------------------------------------------------------------

def test_tool_identity_hashes_the_binaries_and_reports_the_version():
    ident = nauty.tool_identity()
    for name in ('geng', 'directg'):
        assert ident[f'{name}_sha256'] == hashlib.sha256(nauty.binary(name).read_bytes()).hexdigest()
    assert ident['version'].startswith(nauty.EXPECTED_VERSION)


def test_missing_binaries_fail_with_a_clear_message(tmp_path, monkeypatch):
    monkeypatch.setenv(nauty.NAUTY_DIR_ENV, str(tmp_path / 'absent'))
    with pytest.raises(nauty.NautyError, match='FCG_NAUTY_DIR'):
        nauty.tool_identity()
    with pytest.raises(nauty.NautyError, match='Building nauty'):
        list(nauty.ShardStream('digraphs', 3))


def fake_tool(directory, name, script):
    path = Path(directory) / name
    path.write_text('#!/bin/sh\n' + script)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)


def test_a_binary_with_another_version_is_refused(tmp_path, monkeypatch):
    fake_tool(tmp_path, 'geng', 'echo "Nauty&Traces version 2.9999 (32 bits)"\n')
    fake_tool(tmp_path, 'directg', 'true\n')
    monkeypatch.setenv(nauty.NAUTY_DIR_ENV, str(tmp_path))
    with pytest.raises(nauty.NautyError, match='unexpected nauty version'):
        nauty.tool_identity()


@pytest.mark.parametrize('script, needle', [
    ('echo Bw\necho ">Z 2 graphs generated in 0.00 sec" >&2\n', 'parsed 1 graphs but nauty reports 2'),
    ('echo Bw\n', 'no ">Z"'),
    ('echo Bw\necho ">Z 1 graphs generated" >&2\nexit 3\n', 'status 3'),
    ('echo "C?"\necho ">Z 1 graphs generated" >&2\n', 'order'),
])
def test_a_truncated_failing_or_inconsistent_stream_is_never_accepted(tmp_path, monkeypatch, script, needle):
    fake_tool(tmp_path, 'geng', script)
    fake_tool(tmp_path, 'directg', 'true\n')
    monkeypatch.setenv(nauty.NAUTY_DIR_ENV, str(tmp_path))
    with pytest.raises(nauty.NautyError, match=needle):
        list(nauty.ShardStream('undirected_all', 3))


def test_directg_summary_must_match_geng(tmp_path, monkeypatch):
    fake_tool(tmp_path, 'geng', 'echo Bw\necho ">Z 1 graphs generated" >&2\n')
    fake_tool(tmp_path, 'directg', 'cat >/dev/null\necho "&BG_"\n'
                                   'echo ">Z 5 graphs read from stdin; 1 digraphs written to stdout" >&2\n')
    monkeypatch.setenv(nauty.NAUTY_DIR_ENV, str(tmp_path))
    with pytest.raises(nauty.NautyError, match='does not match geng'):
        list(nauty.ShardStream('digraphs', 3))


def test_abandoning_a_stream_leaves_no_child_process():
    stream = iter(nauty.ShardStream('undirected_connected', 9))
    next(stream)
    stream.close()
    me = os.getpid()
    for entry in Path('/proc').iterdir():
        if entry.name.isdigit():
            try:
                fields = (entry / 'stat').read_text().rsplit(')', 1)[1].split()
            except OSError:
                continue
            assert not (int(fields[1]) == me and 'geng' in (entry / 'cmdline').read_text()), 'leftover geng child'
