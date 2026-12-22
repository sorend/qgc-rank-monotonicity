# Experiments

Commands are run from the repository root. Python 3.14 and [uv](https://docs.astral.sh/uv/)
are required; `uv sync --locked` installs the pinned environment from `uv.lock`. The
commands below use the prefix

```sh
PY="env -u PYTHONPATH uv run --locked python"
```

## Scripts

| Script | Purpose |
|---|---|
| `check_certificates.py` | Re-checks every exact certificate (`research/s3-reversal-certificates.json`, `research/s3-orlike-certificates.json`) and prints the counts of the paper's Table 1. It is fast, writes nothing and needs no run directory. |
| `runner.py` | The checkpointed run harness: `start`, `list`, `status`, `pause`, `resume`, `validate`, `retry-failed`, `backup`, `restore`. Every response is JSON. |
| `configs/*.json` | The frozen configurations of the nine runs (see the table below). |
| `fetch_public_graphs.py` | Downloads the SNAP panel, verifies it against the SHA-256 checksums in `research/s5-public-manifest.json` and writes canonical graphs to `experiments/data/graphs/`. |
| `summarize_pilot.py`, `summarize_enumeration.py`, `summarize_sampling.py`, `summarize_public.py` | Summarize one complete, validated run into a JSON file in `research/`. They refuse a run that has not passed validation. |
| `summarize_all.sh` | Runs the summarizers for the eight S4/S5 runs, then `make_s4s5_tables.py`. |
| `make_s4s5_tables.py` | Writes `data/generated/data/*.csv` (the tables behind every table and figure) and `data/generated/s4s5.tex` (every reported number as a LaTeX macro) from the summaries. `--strict` exits 1 if a summary reports an anomaly, such as a failure inside the theorem regime. |
| `certify_reversals.py` | Selects the smallest stored reversal witnesses of a validated pilot run and certifies them with self-contained `Fraction` arithmetic (it shares no code with the library). |
| `certify_orlike.py` | Builds and certifies the midpoint separation witnesses, including rational enclosures for the square-root witness. |
| `summary_common.py` | Shared helpers for the summarizers; `summary_common.py check RUN_DIR` tests whether a run is complete and validated. |

## The nine runs

| Run ID | Kind | Config | Paper |
|---|---|---|---|
| `pilot-20261107` | `pilot` | `pilot.json` | §2 (search for reversal witnesses), §7.2 (pilot coverage) |
| `enum-digraphs-rank-20261108` | `enumeration` | `enum-digraphs.json` | §7.1–7.2 (loopless digraphs, n ≤ 5) |
| `enum-conn-rank-20261108` | `enumeration` | `enum-connected-rank.json` | §7.1, §7.3 (connected undirected graphs, n ≤ 9) |
| `enum-all-rank-20261108` | `enumeration` | `enum-undirected-all-rank.json` | §7.1, §7.3 (all undirected graphs, n ≤ 8) |
| `enum-digraphs-expr-20261108` | `enumeration` | `enum-digraphs-expressivity.json` | §7.4 |
| `enum-conn-expr-20261108` | `enumeration` | `enum-connected-expressivity.json` | §7.4 |
| `enum-all-expr-20261108` | `enumeration` | `enum-undirected-all-expressivity.json` | §7.4 |
| `sampling-20261108` | `sampling` | `sampling.json` | §7.3 |
| `public-20261108` | `public-graphs` | `public.json` | §7.5 |

The configuration, environment and admission record of each run, together with its
validation report, are in `data/provenance/<run-id>/`.

## Reproducing the computations

1. **Build nauty** (required by `enumeration` and by the tests). The enumeration uses nauty
   2.8.8 `geng` and `directg` (Apache-2.0); the binaries are looked up in `$FCG_NAUTY_DIR`
   (default `~/.local/share/fcg-nauty`). A different `geng -version` is refused.

   ```sh
   mkdir -p ~/.cache/tmp/nauty-build && cd ~/.cache/tmp/nauty-build
   curl -sSL -o pynauty.tar.gz https://files.pythonhosted.org/packages/a3/23/0f7ac6e39e60c8a7ae385cc8da372d7d1608c087f8d5fa9d99e6bb130466/pynauty-2.8.8.1.tar.gz
   echo "454d3b0e605d649d13478afb090daef4a152f15c4a337a391fe69fded7e683f2  pynauty.tar.gz" | sha256sum -c -
   tar xzf pynauty.tar.gz && cd pynauty-2.8.8.1/src/nauty2_8_8
   ./configure -q && make geng directg
   mkdir -p ~/.local/share/fcg-nauty && cp geng directg COPYRIGHT ~/.local/share/fcg-nauty/
   ```

   Sanity check: `geng -c 6 -q | wc -l` prints 112, and `geng -q 5 | directg -q | wc -l`
   prints 9608.

2. **Run the tests and build the admission gate.** The research kinds (`pilot`,
   `enumeration`, `sampling`, `public-graphs`) start only if `research/gate/` holds evidence
   that the full test suite passed for exactly the code on disk. The gate binds the hashes of
   the runtime files, the test files, `pyproject.toml`, `uv.lock` and the environment, and it
   expires after 14 days. Build it from one green run:

   ```sh
   env -u PYTHONPATH TMPDIR=$HOME/.cache/tmp uv run --locked pytest -q -rs \
       --junitxml=$HOME/.cache/tmp/gate-junit.xml > $HOME/.cache/tmp/gate-pytest.log
   env -u PYTHONPATH TMPDIR=$HOME/.cache/tmp uv run --locked python research/gate_build.py \
       --junit $HOME/.cache/tmp/gate-junit.xml --pytest-log $HOME/.cache/tmp/gate-pytest.log
   ```

   `research/gate_verify.py` checks an existing gate. Fixture kinds (`pilot-fixture`,
   `enumeration-fixture`, `sampling-fixture`, `counter-fixture`) need no gate.

3. **Fetch the public graphs** (only for `public-20261108`):
   `$PY experiments/fetch_public_graphs.py`. SNAP publishes no redistribution licence, so the
   graphs are not included; the manifest's checksums make a changed download fail.

4. **Run, validate and summarize**, for example:

   ```sh
   $PY experiments/runner.py --root results start --run-id enum-digraphs-rank --kind enumeration \
       --config experiments/configs/enum-digraphs.json
   $PY experiments/runner.py --root results validate --run-id enum-digraphs-rank --write-report
   $PY experiments/summarize_enumeration.py results/enum-digraphs-rank --out research/s4-digraphs-rank-summary.json
   ```

   Long runs can be paused (`pause`) and resumed (`resume`); a killed run replays at most
   the unit in flight. `validate --write-report` re-evaluates every committed unit
   independently and marks the run `complete` only if everything agrees.
   `summarize_all.sh` expects the original run IDs (set `RESULTS=` to the run root);
   `summarize_pilot.py` and `certify_reversals.py` take the pilot run directory.

5. **Regenerate the tables and numbers**: `$PY experiments/make_s4s5_tables.py --strict`.
   With the included summaries this reproduces `data/generated/` byte for byte.

Run times on one laptop CPU (serial): the enumerations take minutes to a few hours each.
The pilot (189,168 units) and the sampling run are the longest. Raw run directories are
large (the pilot alone is 1.8 GB) and are not part of this repository.

## Scope of the harness

Execution is serial; checkpoints are written at unit boundaries; `--workers` > 1 is refused.
Fractional powers are evaluated in floating point with tolerance 1e-9, and comparisons the
tolerance cannot resolve are reported as `unresolved`, never as failures. Exact settings
(integer powers, "most", ramp, step) use rational arithmetic.
