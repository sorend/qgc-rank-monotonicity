#!/usr/bin/env bash
# Run every S4/S5 summarizer on the runs that are complete and validated, then regenerate the tables and numbers.
#
#   experiments/summarize_all.sh            # skip runs that are not complete yet (clear message), run the rest
#   RESULTS=/other/results STRICT=1 experiments/summarize_all.sh
#
# A run is used only if validation.json passed and progress.json state == complete (summary_common.py check); a
# running or unvalidated run is skipped, never summarized. Re-run the script after a skipped run has finished and
# been validated (`runner.py validate --write-report`); no argument changes. Summaries go to research/, the
# generated tables and LaTeX number macros to data/generated/ (macros for a missing summary are \todo placeholders).
# STRICT=1 makes the table generator exit 1 if any summary reports an anomaly.
set -u
cd "$(dirname "$0")/.."
export TMPDIR="${TMPDIR:-$HOME/.cache/tmp}"
RESULTS="${RESULTS:-results}"
PY=(env -u PYTHONPATH uv run --locked python)

failed=0
skipped=()
done_=()

summarize() {  # summarize <script> <run-id> <output summary>
    local script=$1 run=$2 out=$3
    if ! "${PY[@]}" experiments/summary_common.py check "$RESULTS/$run" 2>/dev/null; then
        local why
        why=$("${PY[@]}" experiments/summary_common.py check "$RESULTS/$run" 2>&1 | tail -1)
        echo "SKIPPED $run: not complete and validated yet ($why)" >&2
        skipped+=("$run")
        return
    fi
    if "${PY[@]}" "experiments/$script" "$RESULTS/$run" --out "research/$out"; then
        done_+=("$run")
    else
        echo "FAILED $run: experiments/$script exited non-zero" >&2
        failed=1
    fi
}

summarize summarize_enumeration.py enum-digraphs-rank-20261108 s4-digraphs-rank-summary.json
summarize summarize_enumeration.py enum-digraphs-expr-20261108 s4-digraphs-expressivity-summary.json
summarize summarize_enumeration.py enum-conn-rank-20261108 s4-conn-rank-summary.json
summarize summarize_enumeration.py enum-conn-expr-20261108 s4-conn-expressivity-summary.json
summarize summarize_enumeration.py enum-all-rank-20261108 s4-all-rank-summary.json
summarize summarize_enumeration.py enum-all-expr-20261108 s4-all-expressivity-summary.json
summarize summarize_sampling.py sampling-20261108 s4-sampling-summary.json
summarize summarize_public.py public-20261108 s5-public-summary.json

strict=()
[ "${STRICT:-0}" = "1" ] && strict=(--strict)
"${PY[@]}" experiments/make_s4s5_tables.py "${strict[@]}" || failed=1

echo "summarized: ${done_[*]:-none}" >&2
echo "skipped (not complete yet): ${skipped[*]:-none}" >&2
exit $failed
