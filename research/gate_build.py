#!/usr/bin/env python3
"""Build the R.GATE decision and adapter evidence for the research kinds (serial mode).

Kinds: ``pilot``, ``enumeration``, ``sampling``, ``public-graphs`` (``--kinds``, default all four).  The identity binds every
runtime and test file, so a change to any of them voids the evidence of EVERY kind: always rebuild all kinds
together from one full green run (one invocation).  One shared ``core-decision.json`` covers the union of the
kinds' capabilities; each kind gets its own ``evidence/<kind>@<version>@<contract>.json`` and its own
``artifacts/<kind>-serial-junit-<sha12>.json`` (the junit file is shared and copied once).

Run from the repository root, after a full pytest run that wrote a junit file:

    env -u PYTHONPATH TMPDIR=$HOME/.cache/tmp uv run --locked pytest -q -rs \
        --junitxml=$HOME/.cache/tmp/gate-junit.xml > $HOME/.cache/tmp/gate-pytest.log
    env -u PYTHONPATH TMPDIR=$HOME/.cache/tmp uv run --locked python research/gate_build.py \
        --junit $HOME/.cache/tmp/gate-junit.xml --pytest-log $HOME/.cache/tmp/gate-pytest.log \
        [--kinds pilot enumeration sampling]

Nothing is hand-typed into an identity: it is computed by ``adapters.gate_identity`` from the files on disk and
the environment dict returned by ``runner.environment()`` (the function the coordinator itself passes to
``adapters.admit``).  A case is marked ``pass`` only if every test mapped to it below exists in the junit file
and passed; otherwise it is ``partial`` and admission refuses.  The script never weakens a result.

This file lives in research/ (not hashed into the identity); it must not touch src/, tests/ or experiments/.
"""
import argparse
import hashlib
import json
import os
from datetime import datetime, timedelta, timezone
from pathlib import Path
import platform
import shutil
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from fuzzy_closeness import adapter_gate, adapters, runner  # noqa: E402

KINDS, MODE = ('pilot', 'enumeration', 'sampling', 'public-graphs'), 'serial'
VALID_DAYS = 14
GATE = adapters.GATE_DIR
AUTHORITY = ('user-instruction 2026-11-07 (director decision): user directed the pilot be run instead of further '
             'gating; known gaps listed in research/r-adapter-runner-audit.md and the evidence tested_limits')
PYTEST_COMMAND = ('env -u PYTHONPATH TMPDIR=$HOME/.cache/tmp uv run --locked pytest -q -rs '
                  '--junitxml=$HOME/.cache/tmp/gate-junit.xml')

# Case -> tests, as module::function (all parametrizations of the function must pass).
# Source: the mapping table of research/r-runtime-notes.md ("Recovery evidence") extended with the tests of the
# hardening round that the notes list under the same case.
A, R, H, G, B = ('test_adapters', 'test_runner_adapters', 'test_runner_hardening', 'test_adapter_gate',
                 'test_backup')
MAPPING = {
    'admission': [
        f'{A}::test_registry_is_keyed_and_rejects_duplicates_and_incomplete_descriptors',
        f'{A}::test_unknown_adapter_ids_versions_and_contracts_are_refused',
        f'{A}::test_strict_json_rejects_duplicates_constants_and_overflow',
        f'{A}::test_fabricated_gate_admits_toy_research_adapter_plumbing_only',
        f'{A}::test_every_inconsistent_gate_input_refuses_start_and_resume',
        f'{A}::test_malformed_or_ambiguous_gate_files_refuse',
        f'{A}::test_duplicate_key_artifact_with_matching_checksum_is_refused',
        f'{A}::test_symlinked_or_missing_gate_inputs_refuse',
        f'{A}::test_evidence_for_another_adapter_or_version_cannot_authorize',
        f'{A}::test_fixture_evidence_cannot_authorize_the_research_pilot',
        f'{A}::test_stale_identity_after_any_bound_input_changes',
        f'{A}::test_missing_gate_refuses_research_adapter',
        f'{A}::test_admission_has_no_override_parameter_or_environment_switch',
        f'{A}::test_admission_record_binds_gate_file_bytes_and_identity_per_session',
        f'{A}::test_resume_is_refused_when_the_decision_changed_without_a_new_run',
        f'{A}::test_decision_revoked_during_a_session_stops_the_next_commit',
        f'{A}::test_admission_is_rechecked_before_the_report_is_written_and_before_completion',
        f'{A}::test_recheck_is_cheap_and_fixture_runs_carry_no_gate_fields',
        f'{R}::test_cli_start_validate_write_report_list_and_research_refusal',
        f'{R}::test_worker_count_above_one_is_refused_everywhere',
        f'{G}::test_consistent_fixture_is_not_authorization',
        f'{A}::test_a_renewed_gate_with_the_same_decision_and_identity_does_not_strand_a_run',
        f'{A}::test_renewing_the_gate_during_a_session_does_not_fail_it_but_a_real_change_does',
        f'{A}::test_complete_run_validates_against_its_recorded_admission_not_a_current_gate',
    ],
    'baseline-restart': [
        f'{R}::test_sigkill_after_committed_units_resume_equals_uninterrupted',
        f'{R}::test_pause_and_resume_at_unit_boundary_equals_uninterrupted',
        f'{R}::test_real_process_pause_then_signal_pause_resume',
        f'{H}::test_sigkill_replays_at_most_one_unit_and_the_report_measures_it',
        f'{H}::test_repeated_kills_replay_one_unit_per_kill',
    ],
    'publication-commit': [
        f'{R}::test_kill_during_graph_publication_never_evaluates_without_durable_graph',
        f'{R}::test_kill_during_result_commit_loses_and_duplicates_nothing',
        f'{R}::test_complete_transition_only_after_report_is_durable',
        f'{R}::test_conflicting_orphan_artifact_is_never_overwritten',
        f'{R}::test_leftover_temp_files_are_swept_and_never_treated_as_results',
        f'{H}::test_kill_during_start_never_poisons_the_run_id',
        f'{H}::test_kill_after_publication_leaves_a_complete_resumable_run',
        f'{H}::test_write_failures_leave_the_run_cleanly_failed_resumable_and_never_complete',
    ],
    'dynamic-producer': [
        f'{R}::test_dynamic_producer_crash_neither_skips_nor_duplicates_inputs',
        f'{R}::test_unknown_total_stays_null_until_exhaustion_is_durably_recorded',
        f'{R}::test_producer_error_does_not_advance_cursor_or_rng',
        f'{R}::test_invalid_batches_fail_the_run_without_committing',
        f'{R}::test_fixture_hard_caps_enforced_at_start_and_by_coordinator',
        f'{R}::test_batches_commit_cursor_and_rng_atomically_with_units',
        f'{H}::test_garbage_cursor_or_rng_never_validates_completes_or_tracebacks',
        f'{H}::test_resume_with_corrupt_cursor_or_rng_is_a_controlled_error_that_changes_nothing',
        f'{H}::test_well_formed_but_wrong_cursor_is_refused_before_any_work',
        f'{H}::test_counter_fixture_rng_position_is_checked_against_the_committed_units',
        f'{H}::test_producer_exception_on_state_it_cannot_read_becomes_a_producer_error',
        f'{A}::test_pilot_validate_checks_cursor_rng_and_streams_nothing_into_memory',
        f'{H}::test_counter_fixture_calls_equal_the_number_of_produce_events',
    ],
    # Serial only: there is no changed-worker or retry-order equivalence test because workers are unsupported;
    # the mapped tests are RNG round-trip, order-independent seeds, a changed seed being refused, workers > 1 refused.
    'rng-concurrency': [
        f'{A}::test_rng_state_round_trips_through_json_and_continues_the_stream',
        f'{A}::test_random_samples_derive_seeds_from_master_seed_and_spec_not_order',
        f'{R}::test_worker_count_above_one_is_refused_everywhere',
        f'{R}::test_coherently_forged_config_or_identity_rejected_on_resume',
    ],
    'input-identity-schema': [
        f'{R}::test_corrupted_missing_or_swapped_graph_rejected_without_state_change',
        f'{R}::test_corrupt_result_artifact_and_row_rejected',
        f'{R}::test_coherently_forged_config_or_identity_rejected_on_resume',
        f'{R}::test_changed_source_or_adapter_hash_rejected',
        f'{R}::test_resume_rejects_manifest_edits_without_rehashing',
        f'{A}::test_evidence_identity_binds_every_runtime_module_and_every_test_module',
        f'{A}::test_changing_any_test_or_runtime_file_changes_the_identity',
        f'{A}::test_pilot_validate_detects_tampered_records',
        f'{H}::test_provenance_fields_are_shape_checked_even_when_the_database_hash_is_rebound',
        f'{H}::test_coherently_rewritten_result_hash_and_artifact_is_caught_by_reevaluation',
    ],
    'lifecycle-monitoring': [
        f'{R}::test_failed_and_unresolved_outcomes_stay_visible_and_never_negative',
        f'{R}::test_unresolved_alone_is_counted_and_allowed_by_policy',
        f'{R}::test_incomplete_runs_cannot_be_finalized',
        f'{R}::test_sigkill_after_committed_units_resume_equals_uninterrupted',  # heartbeat advances while a unit runs
        f'{R}::test_invalid_unit_outcome_becomes_failed_not_success',
        f'{R}::test_interrupted_adapter_unit_is_replayed_not_committed',
        f'{H}::test_events_jsonl_mirrors_sqlite_during_and_after_a_run',
        f'{H}::test_damaged_events_jsonl_tail_is_rebuilt_from_sqlite',
        f'{H}::test_middle_corruption_needs_the_full_verification_a_resume_performs',
        f'{H}::test_resume_repairs_the_events_file_before_continuing',
        f'{H}::test_events_export_failure_is_best_effort_and_repaired_later',
        f'{H}::test_events_jsonl_must_be_a_regular_file',
        f'{H}::test_status_rebuilds_a_missing_or_stale_progress_json_from_sqlite',
        f'{H}::test_monitor_restart_during_active_work_and_after_a_kill',
        f'{H}::test_monitor_survives_transient_errors_and_keeps_watching',
        f'{H}::test_progress_publication_failure_does_not_stop_or_corrupt_a_run',
        f'{H}::test_retry_failed_preserves_history_and_failed_units_block_until_resolved',
        f'{H}::test_stale_pause_request_does_not_pause_a_fresh_resume',
        f'{H}::test_request_written_for_this_session_still_pauses',
        f'{H}::test_request_from_an_earlier_session_of_the_same_process_is_stale_by_sequence',
        f'{H}::test_monitors_do_not_write_events_jsonl_while_the_run_lock_is_held',
        f'{H}::test_concurrent_monitors_never_leave_a_duplicate_event_line',
        f'{H}::test_write_report_verifies_the_whole_events_file_and_repairs_it',
        f'{H}::test_infrastructure_error_in_a_unit_is_replayed_without_a_scientific_failure',
        f'{H}::test_consecutive_abandonments_are_bounded_and_leave_the_run_resumable',
        f'{H}::test_a_fifo_in_the_run_directory_never_hangs_a_command',
        f'{H}::test_a_fifo_pause_request_is_ignored_and_removed_at_session_start',
    ],
    'ownership-io': [
        f'{R}::test_duplicate_live_writer_rejected',
        f'{R}::test_foreign_or_live_previous_owner_refused_after_kill',
        f'{R}::test_start_never_overwrites_an_existing_run',
        f'{R}::test_complete_transition_only_after_report_is_durable',
        f'{H}::test_write_failures_leave_the_run_cleanly_failed_resumable_and_never_complete',
        f'{H}::test_validation_json_write_failure_never_completes',
        f'{H}::test_failure_during_start_removes_only_its_own_stage_and_frees_the_id',
        f'{H}::test_writer_commit_waits_for_a_reader_that_outlasts_the_busy_timeout',
        f'{H}::test_paged_reads_hold_no_read_lock_between_pages_and_fail_closed_on_a_live_writer',
        f'{H}::test_read_only_validate_of_a_running_run_never_kills_the_coordinator',
        f'{H}::test_stale_owner_from_another_boot_is_adopted_only_by_the_explicit_locked_logged_flag',
        f'{H}::test_adoption_refuses_a_live_or_foreign_host_owner_and_records_a_dead_one',
    ],
    'validation-restoration': [
        f'{R}::test_complete_requires_independent_report_and_checks_everything',
        f'{R}::test_forged_or_altered_completion_rejected',
        f'{R}::test_counters_and_unit_records_are_cross_checked',
        f'{R}::test_events_and_attempt_history_corruption_rejected',
        f'{H}::test_coherently_rewritten_result_hash_and_artifact_is_caught_by_reevaluation',
        f'{H}::test_validation_reevaluates_every_unit_but_resume_does_not',
        f'{H}::test_recompute_reads_the_persisted_graph_not_a_regenerated_one',
        f'{H}::test_complete_run_recomputes_a_digest_of_its_results_at_every_inspect',
        f'{H}::test_a_report_without_the_digest_from_an_older_run_is_still_accepted',
        f'{H}::test_cli_backup_and_restore_round_trip_a_quiescent_run',
        f'{A}::test_real_pilot_registration_runs_through_the_coordinator_pauses_and_validates',
        f'{B}::*',  # schema-2 backup/restore: every test of tests/test_backup.py
    ],
}


# Tests that exercise the pilot registration specifically; the other kinds replace them with their own.
PILOT_SPECIFIC = {
    'test_fixture_evidence_cannot_authorize_the_research_pilot', 'test_pilot_validate_checks_cursor_rng_and_streams_nothing_into_memory',
    'test_random_samples_derive_seeds_from_master_seed_and_spec_not_order', 'test_pilot_validate_detects_tampered_records',
    'test_coherently_rewritten_result_hash_and_artifact_is_caught_by_reevaluation',
    'test_validation_reevaluates_every_unit_but_resume_does_not', 'test_recompute_reads_the_persisted_graph_not_a_regenerated_one',
    'test_real_pilot_registration_runs_through_the_coordinator_pauses_and_validates',
}
GENERIC = {case: [e for e in entries if e.split('::')[1] not in PILOT_SPECIFIC] for case, entries in MAPPING.items()}

EA, EN, NA, SA, SN = ('test_enumeration_adapter', 'test_enumeration', 'test_nauty', 'test_sampling_adapter',
                      'test_sampling')
ENUMERATION_OWN = {
    'admission': [f'{EA}::test_registrations_and_fixture_caps',
                  f'{EA}::test_real_enumeration_registration_runs_pauses_kills_and_validates'],
    'baseline-restart': [f'{EA}::test_sigkill_after_committed_units_resume_equals_uninterrupted',
                         f'{EA}::test_pause_and_resume_at_unit_boundary_equals_uninterrupted',
                         f'{EA}::test_a_real_cli_process_killed_mid_run_resumes_to_the_uninterrupted_result',
                         f'{EA}::test_real_enumeration_registration_runs_pauses_kills_and_validates'],
    'publication-commit': [f'{EA}::test_kill_during_result_publication_or_commit_loses_and_duplicates_nothing'],
    'dynamic-producer': [f'{EA}::test_dynamic_producer_crash_neither_skips_nor_duplicates_shards',
                         f'{EA}::test_plan_is_frozen_deterministic_and_records_the_tool',
                         f'{NA}::test_class_sizes_match_the_known_counts', f'{NA}::test_n9_counts_match_the_known_counts',
                         f'{NA}::test_shard_union_equals_the_full_enumeration_without_duplicates',
                         f'{NA}::test_a_truncated_failing_or_inconsistent_stream_is_never_accepted',
                         f'{NA}::test_empty_shards_are_legal_and_accounted'],
    # no RNG and no workers: determinism of the shard plan and of nauty's output, and refusal of workers > 1.
    'rng-concurrency': [f'{EA}::test_plan_is_frozen_deterministic_and_records_the_tool',
                        f'{NA}::test_shards_are_deterministic_and_nonempty_overall',
                        f'{EN}::test_unit_keys_are_deterministic_distinct_and_bind_the_tool',
                        f'{EN}::test_results_are_json_strict_and_deterministic'],
    'input-identity-schema': [f'{EA}::test_a_changed_nauty_binary_refuses_resume_and_a_missing_one_fails_clearly',
                              f'{EA}::test_input_hashes_are_compared_at_resume_independently_of_the_plan',
                              f'{EA}::test_a_coherently_rewritten_tally_passes_integrity_but_not_recomputation',
                              f'{EA}::test_a_coherently_rewritten_expressivity_class_count_is_caught',
                              f'{EA}::test_a_forged_witness_certificate_is_rejected_by_the_independent_verifier',
                              f'{EA}::test_a_coherently_wrong_graph_count_breaks_the_known_class_size',
                              f'{NA}::test_tool_identity_hashes_the_binaries_and_reports_the_version',
                              f'{NA}::test_missing_binaries_fail_with_a_clear_message',
                              f'{NA}::test_a_binary_with_another_version_is_refused'],
    'lifecycle-monitoring': [f'{EA}::test_a_theorem_violation_fails_the_unit_and_the_run_loudly',
                             f'{EA}::test_a_violated_linear_control_fails_the_unit',
                             f'{EA}::test_unresolved_units_are_counted_allowed_and_never_a_negative_finding',
                             f'{EA}::test_a_missing_shard_never_lets_the_run_complete'],
    'ownership-io': [f'{EA}::test_kill_during_result_publication_or_commit_loses_and_duplicates_nothing'],
    'validation-restoration': [f'{EA}::test_fixture_runs_complete_validate_and_count_every_graph',
                               f'{EA}::test_recomputation_regenerates_the_shard_with_nauty',
                               f'{EA}::test_a_coherently_rewritten_tally_passes_integrity_but_not_recomputation',
                               f'{EA}::test_the_linear_control_run_has_no_separations_through_the_coordinator',
                               f'{EA}::test_a_real_concave_run_records_zero_theorem_violations',
                               f'{EN}::test_rank_shard_tallies_equal_the_brute_force_oracle',
                               f'{EN}::test_hand_checked_systems_are_classified_with_exact_certificates',
                               f'{EN}::test_a_real_seven_node_witness_is_hand_checkable',
                               f'{EN}::test_the_linear_control_has_zero_separations_in_both_classes'],
}
SAMPLING_OWN = {
    'admission': [f'{SA}::test_fixture_caps_and_research_admission',
                  f'{SA}::test_real_sampling_registration_runs_pauses_kills_and_validates'],
    'baseline-restart': [f'{SA}::test_sigkill_after_committed_units_resume_equals_uninterrupted',
                         f'{SA}::test_pause_and_resume_at_unit_boundary_equals_uninterrupted',
                         f'{SA}::test_a_real_cli_process_killed_mid_run_resumes_to_the_uninterrupted_result',
                         f'{SA}::test_real_sampling_registration_runs_pauses_kills_and_validates'],
    'publication-commit': [f'{SA}::test_kill_during_batch_publication_never_evaluates_without_a_durable_batch',
                           f'{SA}::test_kill_during_result_commit_loses_and_duplicates_nothing',
                           f'{SA}::test_every_graph_is_persisted_with_its_seed_and_parameters_before_any_evaluation'],
    'dynamic-producer': [f'{SA}::test_producer_crash_neither_skips_nor_duplicates_batches',
                         f'{SA}::test_plan_is_frozen_deterministic_and_units_are_order_independent'],
    'rng-concurrency': [f'{SA}::test_plan_is_frozen_deterministic_and_units_are_order_independent',
                        f'{SN}::test_generation_is_a_pure_function_of_spec_and_master_seed',
                        f'{SN}::test_generation_does_not_depend_on_the_order_samples_are_drawn',
                        f'{SN}::test_orientation_is_reproducible_and_seed_dependent_and_mixed_fraction_is_respected',
                        f'{SN}::test_batch_bytes_are_canonical_validated_and_tamper_evident'],
    'input-identity-schema': [f'{SA}::test_a_corrupt_missing_or_swapped_batch_is_refused_without_state_change',
                              f'{SA}::test_a_coherently_rewritten_result_is_caught_by_recomputation',
                              f'{SA}::test_a_coherently_substituted_batch_is_caught_because_it_is_regenerated_from_its_specs'],
    'lifecycle-monitoring': [f'{SA}::test_a_theorem_violation_fails_the_unit_and_the_run_loudly',
                             f'{SA}::test_unresolved_units_are_counted_and_allowed'],
    'ownership-io': [f'{SA}::test_kill_during_result_commit_loses_and_duplicates_nothing'],
    'validation-restoration': [f'{SA}::test_fixture_run_completes_validates_and_keeps_per_graph_results',
                               f'{SA}::test_a_coherently_rewritten_result_is_caught_by_recomputation',
                               f'{SN}::test_undirected_samples_use_edge_addition_with_both_endpoints_and_match_the_oracle',
                               f'{SN}::test_directed_samples_use_the_pilot_evaluator_verbatim',
                               f'{SN}::test_concave_theorem_regime_holds_on_every_directed_sample'],
}


PA = 'test_public_adapter'
PUBLIC_OWN = {
    'admission': [f'{PA}::test_research_registration_through_the_coordinator_with_a_fabricated_gate',
                  f'{PA}::test_fixture_caps_are_hard'],
    'baseline-restart': [f'{PA}::test_pause_and_resume_equal_the_uninterrupted_run_even_without_caches',
                         f'{PA}::test_sigkill_style_exit_inside_a_unit_replays_only_that_unit'],
    'publication-commit': [f'{PA}::test_kill_during_graph_publication_never_runs_a_unit_without_its_durable_graph'],
    'dynamic-producer': [f'{PA}::test_producer_is_deterministic_staged_and_attaches_the_verified_graph',
                         f'{PA}::test_producer_refuses_a_changed_or_missing_graph_file',
                         f'{PA}::test_a_changed_graph_file_for_a_later_stage_stops_the_run_and_restoring_it_resumes'],
    'rng-concurrency': [f'{PA}::test_describe_freezes_the_plan_and_is_idempotent'],
    'input-identity-schema': [f'{PA}::test_tampered_committed_artifact_or_input_is_detected_by_the_coordinator_and_validate',
                              f'{PA}::test_cache_key_rejects_a_changed_graph_in_a_full_run',
                              f'{PA}::test_a_forged_but_self_consistent_cache_is_caught_by_the_profile_identity'],
    'lifecycle-monitoring': [f'{PA}::test_unresolved_ambiguity_is_a_visible_outcome_not_a_failure_or_a_silent_order',
                             f'{PA}::test_stop_request_interrupts_a_running_bfs_unit_and_heartbeats'],
    'ownership-io': [f'{PA}::test_kill_during_graph_publication_never_runs_a_unit_without_its_durable_graph'],
    'validation-restoration': [f'{PA}::test_validate_and_recompute_catch_forged_records',
                               f'{PA}::test_fixture_run_completes_and_validates_with_independent_recomputation',
                               f'{PA}::test_sampled_recompute_for_large_graphs'],
}


def merged(own):
    return {case: GENERIC[case] + own.get(case, []) for case in GENERIC}


MAPPINGS = {'pilot': MAPPING, 'enumeration': merged(ENUMERATION_OWN), 'sampling': merged(SAMPLING_OWN),
            'public-graphs': merged(PUBLIC_OWN)}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def dump(value) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def read_junit(path: Path):
    root = ET.parse(path).getroot()
    suites = list(root.iter('testsuite'))
    totals = {k: sum(int(s.get(k, 0)) for s in suites) for k in ('tests', 'failures', 'errors', 'skipped')}
    tests = {}
    for case in root.iter('testcase'):
        module = case.get('classname', '').split('.')[-1]
        function = case.get('name', '').split('[')[0]
        bad = [child.tag for child in case if child.tag in ('failure', 'error', 'skipped')]
        tests.setdefault((module, function), []).append(not bad)
    return totals, tests


def evaluate_cases(tests, mapping):
    results = []
    for case in sorted(adapter_gate.CASES):
        entries, problems, count = mapping.get(case, []), [], 0
        if not entries:
            problems.append('no tests mapped')
        for entry in entries:
            module, function = entry.split('::')
            if function == '*':
                outcomes = [ok for (m, _), runs in tests.items() if m == module for ok in runs]
            else:
                outcomes = tests.get((module, function), [])
            count += len(outcomes)
            if not outcomes:
                problems.append(f'{entry}: not in junit')
            elif not all(outcomes):
                problems.append(f'{entry}: failed/skipped')
        results.append({'case': case, 'mode': MODE, 'status': 'pass' if not problems else 'partial',
                        'tests': entries, 'test_runs': count, 'problems': problems})
    return results


KIND_LIMITS = {
    'public-graphs': (
        'KIND public-graphs (S5): units are BFS batches of scored nodes or one (graph, setting) ranking; the coordinator '
        'tests drive the capped public-fixture on tiny synthetic graphs and, under a fabricated gate, the real '
        'registration; no network access in tests, and the real panel (SNAP files, checksummed in a manifest) is '
        'exercised outside the evidence suite. Deep validation of graphs above 1,500 nodes is sampled (nodes and '
        'batches), full recompute only for small graphs; fractional-power settings are float with an explicit '
        'ambiguity tolerance and report unresolved units instead of ordering near-ties. Raw data checksums are '
        'first-seen (no upstream checksums). '),
    'enumeration': (
        'KIND enumeration (S4.3/S4.4): units are nauty shards under one setting; the coordinator tests drive the '
        'capped enumeration-fixture and, at small configs under a fabricated gate (digraphs n<=5 with 25 units), the '
        'real enumeration registration; no S4 production run was part of the evidence suite, so shard runtime at the '
        'shipped configs (n=9 connected graphs, 261,080 graphs) is measured outside the tests only. Shard coverage is '
        'validated against nauty\'s own summaries and the known OEIS class sizes; recompute regenerates every shard '
        'with the same nauty binaries (their SHA-256 is bound in the manifest, not the source of nauty). Witnesses '
        'are re-verified by code independent of the evaluator (networkx BFS, direct Fraction OWA, exact Farkas check), '
        'the evaluator itself reuses pilot scorers and certificates.discover. Expressivity covers exact-rational '
        'settings only, midpoint witnesses are not implemented. '),
    'sampling': (
        'KIND sampling (S4.5): units are batches of seeded NetworkX samples under one setting; the coordinator tests '
        'drive the capped sampling-fixture and, at a small config (20 units) under a fabricated gate, the real '
        'sampling registration; no production-size sampling run was part of the evidence suite. Graph generation '
        'depends on the locked NetworkX version (bound through uv.lock and the environment hash); validation '
        'regenerates every batch from its specs. Directed samples reuse the pilot evaluator unchanged. '),
}


def tested_limits(totals, kind='pilot'):
    return (KIND_LIMITS.get(kind, '') + 
        'Serial mode only, unit-boundary checkpoints only: exactly one worker (--workers N>1 refused), no workers, no '
        'mid-unit hook or continuation, a kill replays at most the unit in flight, a blocking run_unit cannot '
        'heartbeat or be paused. The real research "pilot" registration is driven through the coordinator by one test at a small config '
        '(153 units, atlas n<=6, under a fabricated gate); every other coordinator test uses the capped "pilot-fixture" '
        'or toy/counter registrations. The full 189,168-unit grid was executed once outside the test suite '
        '(results/pilot-20261107: about 77 min execution, about 7 min validation, RSS about 141 MB at one sample, '
        'no interruption) and a multi-hour interrupted session was never run. '
        'No real ENOSPC, '
        'fsync-failure or power-loss test (injected, monkeypatched errors and child-process os._exit/SIGKILL only). '
        'No changed-worker or retry-order equivalence test because workers are unsupported (rng-concurrency '
        'covers RNG round-trip, order-independent seeds and refusal of workers>1 only). Admission is tamper '
        'evidence, not authentication: someone who controls the code and the evidence can forge both, and '
        'recheck_admission cannot detect a gate file replaced by identical bytes. Evidence identity binds file bytes '
        'of the sources, tests, pyproject.toml/uv.lock and the runtime environment dict, not dynamically linked '
        'libraries. Partial section-8 bullets: 6 (a real adapter unit cannot heartbeat, so heartbeat equals checkpoint '
        'at unit boundaries), 9 (injected write errors only), 11 (no handoff artifact test), 12 (documentation '
        'partial); no worker-count or retry-order test. The suite was run with research/gate present (earlier '
        'evidence builds were run with it absent). Nothing in the suite depends on gate presence. '
        'validation.recompute reuses the pilot evaluator and so '
        'detects tampering and nondeterminism, not a bug in pilot.py/scores.py. '
        f'Evidence suite: {totals["tests"]} tests, {totals["failures"]} failures, {totals["errors"]} errors, '
        f'{totals["skipped"]} skipped.')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--junit', required=True)
    ap.add_argument('--pytest-log', required=True)
    ap.add_argument('--kinds', nargs='+', default=list(KINDS), help='research kinds to build together')
    args = ap.parse_args()
    junit_path, log_path = Path(args.junit), Path(args.pytest_log)
    junit_raw = junit_path.read_bytes()
    totals, tests = read_junit(junit_path)
    log_tail = log_path.read_text().strip().splitlines()[-1]
    if totals['failures'] or totals['errors'] or totals['skipped'] or totals['tests'] != sum(map(len, tests.values())):
        sys.exit(f'junit not clean: {totals}')
    if f'{totals["tests"]} passed' not in log_tail or any(w in log_tail for w in ('skipped', 'xfailed', 'failed',
                                                                                   'error', 'xpassed')):
        sys.exit(f'pytest summary not clean: {log_tail!r}')
    started = datetime.fromisoformat(ET.fromstring(junit_raw).find('testsuite').get('timestamp')).timestamp()
    watched = list(adapters.RUNTIME_FILES) + list(adapters.TEST_FILES) + list(adapters.DEPENDENCY_FILES) \
        + [f for r in adapters.REGISTRY.values() for f in r.source_files]
    newer = sorted({f for f in watched if (ROOT / f).stat().st_mtime > started})
    if newer:
        sys.exit(f'files modified after the test run started, evidence would be unsound: {newer}')

    kinds = args.kinds
    research = sorted({k[0] for k, r in adapters.REGISTRY.items() if r.admission == 'research'})
    unknown = [k for k in kinds if k not in MAPPINGS or k not in research]
    if unknown:
        sys.exit(f'not a research kind with a test mapping: {unknown}')
    missing = [k for k in research if k not in kinds]
    if missing:
        print(f'WARNING: registered research kinds without evidence in this build: {missing} (their runs stay '
              'refused; rebuild all kinds together after a code freeze)')
    environment = runner.environment()
    now = datetime.now(timezone.utc).replace(microsecond=0)
    expires = (now + timedelta(days=VALID_DAYS)).isoformat()
    junit_sha = sha(junit_raw)
    GATE.joinpath('artifacts').mkdir(parents=True, exist_ok=True)
    GATE.joinpath('evidence').mkdir(parents=True, exist_ok=True)
    GATE.joinpath('junit').mkdir(parents=True, exist_ok=True)
    env_text_for = lambda identity: (  # noqa: E731
        f'python {sys.version.split()[0]} ({sys.executable}); sqlite {environment["sqlite"]}; '
        f'{platform.platform()}; distributions: '
        + ', '.join(f'{n}=={v}' for n, v in environment['distributions'])
        + f'; computed by fuzzy_closeness.runner.environment() under uv run --locked; '
          f'environment_sha256={identity["environment_sha256"]}')
    all_caps, identities, all_bad = set(), {}, False
    build_command = ('env -u PYTHONPATH TMPDIR=$HOME/.cache/tmp uv run --locked python research/gate_build.py '
                     '--junit $HOME/.cache/tmp/gate-junit.xml --pytest-log $HOME/.cache/tmp/gate-pytest.log '
                     f'--kinds {" ".join(kinds)}')
    for kind in kinds:
        registration = adapters.resolve(kind)
        identity = adapters.gate_identity(registration, environment)
        capabilities = sorted(set(registration.capabilities) | set(adapters.RUNTIME_CAPABILITIES))
        all_caps |= set(capabilities)
        identities[kind] = identity
        results = evaluate_cases(tests, MAPPINGS[kind])
        ident12 = sha(adapters.canonical(identity).encode())[:12]
        evidence_id = f'{kind}-{registration.adapter_version}-serial-{ident12}'
        artifact_id = f'{kind}-serial-junit-{junit_sha[:12]}'
        artifact = {'schema_version': 1, 'evidence_id': evidence_id, 'identity': identity, 'results': results,
                    'junit_sha256': junit_sha, 'junit_totals': totals, 'pytest_summary': log_tail,
                    'generated_at': now.isoformat()}
        artifact_raw = dump(artifact)
        shutil.copyfile(junit_path, GATE / 'junit' / f'{artifact_id}.xml')
        shutil.copyfile(log_path, GATE / 'junit' / f'{artifact_id}.log')
        (GATE / 'artifacts' / f'{artifact_id}.json').write_bytes(artifact_raw)
        evidence = {
            'schema_version': 1, 'status': 'pass', 'revoked': False, 'kind': 'adapter-recovery',
            'expires_at': expires, 'identity': identity, 'evidence_id': evidence_id,
            'test_source': (f'Full pytest suite of this repository run on {now.isoformat()} for research kind {kind!r}: '
                            f'{totals["tests"]} tests, 0 failures, 0 errors, 0 skipped/xfailed ({log_tail}). '
                            f'junit saved as research/gate/junit/{artifact_id}.xml (sha256 {junit_sha}), pytest log '
                            f'alongside. results[] were computed by research/gate_build.py from the junit using the '
                            f'case-to-test mapping MAPPINGS[{kind!r}] (the generic runtime tests plus the kind\'s own); '
                            f'a case is pass only if every mapped test exists and passed.'),
            'environment': env_text_for(identity), 'tested_limits': tested_limits(totals, kind),
            'commands': [PYTEST_COMMAND, build_command],
            'modes': [MODE], 'capabilities': capabilities,
            'artifact_id': artifact_id, 'artifact_sha256': sha(artifact_raw),
        }
        (GATE / 'evidence' / ('@'.join(registration.key) + '.json')).write_bytes(dump(evidence))
        bad = [r for r in results if r['status'] != 'pass']
        all_bad |= bool(bad)
        print(f'== {kind}')
        for r in results:
            print(f'{r["case"]:24s} {r["status"]:8s} tests={len(r["tests"])} runs={r["test_runs"]} {r["problems"]}')
        if bad:
            print(f'NOT ADMISSIBLE ({kind}): cases not passing:', [r['case'] for r in bad])

    runtimes = {i['runtime_sha256'] for i in identities.values()}
    policies = {i['policy_sha256'] for i in identities.values()}
    if len(runtimes) != 1 or len(policies) != 1:
        sys.exit('kinds disagree on the runtime or policy identity')
    runtime, policy = runtimes.pop(), policies.pop()
    ident12 = sha(adapters.canonical({'runtime': runtime, 'policy': policy, 'kinds': sorted(kinds)}).encode())[:12]
    core = {'schema_version': 1, 'decision': 'pass', 'revoked': False,
            'decision_id': f'core-director-serial-{now.date().isoformat()}-{ident12}', 'authority': AUTHORITY,
            'expires_at': expires, 'runtime_sha256': runtime, 'policy_sha256': policy, 'modes': [MODE],
            'capabilities': sorted(all_caps)}
    (GATE / 'core-decision.json').write_bytes(dump(core))
    if all_bad:
        sys.exit(1)
    print('wrote', GATE, 'for', kinds)


if __name__ == '__main__':
    main()
