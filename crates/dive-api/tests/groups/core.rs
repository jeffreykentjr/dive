//! Core engine behavior.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../support/agreed.rs"]
mod agreed;
#[path = "../configured_next_state.rs"]
mod configured_next_state;

#[path = "../support/core_final.rs"]
mod core_final;

#[path = "../support/refused.rs"]
mod refused;

#[path = "../support/tlc_runs.rs"]
mod tlc_runs;

#[path = "../support/unreduced.rs"]
mod unreduced;

#[path = "../core_big_interval.rs"]
mod core_big_interval;
#[path = "../core_binding_failures.rs"]
mod core_binding_failures;
#[path = "../core_budgets.rs"]
mod core_budgets;
#[path = "../core_call_reads.rs"]
mod core_call_reads;
#[path = "../core_candidates.rs"]
mod core_candidates;
#[path = "../core_checkpoint.rs"]
mod core_checkpoint;
#[path = "../core_collection_search.rs"]
mod core_collection_search;
#[path = "../core_compat.rs"]
mod core_compat;
#[path = "../core_composite_cardinality.rs"]
mod core_composite_cardinality;
#[path = "../core_composition.rs"]
mod core_composition;
#[path = "../core_config_instance.rs"]
mod core_config_instance;
#[path = "../core_config_resolution.rs"]
mod core_config_resolution;
#[path = "../core_constructed_demand.rs"]
mod core_constructed_demand;
#[path = "../core_construction_history.rs"]
mod core_construction_history;
#[path = "../core_default.rs"]
mod core_default;
#[path = "../core_deferred_introspection.rs"]
mod core_deferred_introspection;
#[path = "../core_dfid.rs"]
mod core_dfid;
#[path = "../core_disk_seen.rs"]
mod core_disk_seen;
#[path = "../core_effects_once.rs"]
mod core_effects_once;
#[path = "../core_effects_verdict.rs"]
mod core_effects_verdict;
#[path = "../core_empty_axes.rs"]
mod core_empty_axes;
#[path = "../core_enabled_in_init.rs"]
mod core_enabled_in_init;
#[path = "../core_enabled_instance.rs"]
mod core_enabled_instance;
#[path = "../core_enabled_questions.rs"]
mod core_enabled_questions;
#[path = "../core_enabled_step.rs"]
mod core_enabled_step;
#[path = "../core_engine.rs"]
mod core_engine;
#[path = "../core_except_model_key.rs"]
mod core_except_model_key;
#[path = "../core_except_record_tuple_key.rs"]
mod core_except_record_tuple_key;
#[path = "../core_except_recursive_function.rs"]
mod core_except_recursive_function;
#[path = "../core_forced_formal.rs"]
mod core_forced_formal;
#[path = "../core_framed_choices.rs"]
mod core_framed_choices;
#[path = "../core_free_primes.rs"]
mod core_free_primes;
#[path = "../core_frontier.rs"]
mod core_frontier;
#[path = "../core_function_state_invariant.rs"]
mod core_function_state_invariant;
#[path = "../core_golden.rs"]
mod core_golden;
#[path = "../core_graphs.rs"]
mod core_graphs;
#[path = "../core_init_workers.rs"]
mod core_init_workers;
#[path = "../core_initial_depth.rs"]
mod core_initial_depth;
#[path = "../core_instance_scopes.rs"]
mod core_instance_scopes;
#[path = "../core_invariant_replay_trace.rs"]
mod core_invariant_replay_trace;
#[path = "../core_isfinite.rs"]
mod core_isfinite;
#[path = "../core_json.rs"]
mod core_json;
#[path = "../core_kinds.rs"]
mod core_kinds;
#[path = "../core_label_guards.rs"]
mod core_label_guards;
#[path = "../core_len_empty.rs"]
mod core_len_empty;
#[path = "../core_let_recursive.rs"]
mod core_let_recursive;
#[path = "../core_let_roles.rs"]
mod core_let_roles;
#[path = "../core_lexical_except_at.rs"]
mod core_lexical_except_at;
#[path = "../core_literal_history.rs"]
mod core_literal_history;
#[path = "../core_liveness.rs"]
mod core_liveness;
#[path = "../core_nested_queries.rs"]
mod core_nested_queries;
#[path = "../core_nested_step_property.rs"]
mod core_nested_step_property;
#[path = "../core_no_next.rs"]
mod core_no_next;
#[path = "../core_normalization.rs"]
mod core_normalization;
#[path = "../core_parallel.rs"]
mod core_parallel;
#[path = "../core_powerset_choice.rs"]
mod core_powerset_choice;
#[path = "../core_prefix_function.rs"]
mod core_prefix_function;
#[path = "../core_primed_arguments.rs"]
mod core_primed_arguments;
#[path = "../core_primed_memo.rs"]
mod core_primed_memo;
#[path = "../core_primed_selectseq.rs"]
mod core_primed_selectseq;
#[path = "../core_property_argument.rs"]
mod core_property_argument;
#[path = "../core_random.rs"]
mod core_random;
#[path = "../core_receiver_consumers.rs"]
mod core_receiver_consumers;
#[path = "../core_record_types.rs"]
mod core_record_types;
#[path = "../core_recursive_actions.rs"]
mod core_recursive_actions;
#[path = "../core_recursive_functions.rs"]
mod core_recursive_functions;
#[path = "../core_registers.rs"]
mod core_registers;
#[path = "../core_retention.rs"]
mod core_retention;
#[path = "../core_rules.rs"]
mod core_rules;
#[path = "../core_sample.rs"]
mod core_sample;
#[path = "../core_sample_level.rs"]
mod core_sample_level;
#[path = "../core_selected_function.rs"]
mod core_selected_function;
#[path = "../core_self_substitution.rs"]
mod core_self_substitution;
#[path = "../core_sequence_replace.rs"]
mod core_sequence_replace;
#[path = "../core_shared_variable_deadlock.rs"]
mod core_shared_variable_deadlock;
#[path = "../core_simulate.rs"]
mod core_simulate;
#[path = "../core_split_operators.rs"]
mod core_split_operators;
#[path = "../core_standard_set.rs"]
mod core_standard_set;
#[path = "../core_standard_target.rs"]
mod core_standard_target;
#[path = "../core_startup_constants.rs"]
mod core_startup_constants;
#[path = "../core_startup_stop.rs"]
mod core_startup_stop;
#[path = "../core_step_subscript.rs"]
mod core_step_subscript;
#[path = "../core_storage.rs"]
mod core_storage;
#[path = "../core_subset_filter.rs"]
mod core_subset_filter;
#[path = "../core_substitution.rs"]
mod core_substitution;
#[path = "../core_symmetry_random_temporal.rs"]
mod core_symmetry_random_temporal;
#[path = "../core_temporal_resources.rs"]
mod core_temporal_resources;
#[path = "../core_trace_ablation.rs"]
mod core_trace_ablation;
#[path = "../core_traces.rs"]
mod core_traces;
#[path = "../core_typed_model_sets.rs"]
mod core_typed_model_sets;
#[path = "../core_unbounded.rs"]
mod core_unbounded;
#[path = "../core_union_identity.rs"]
mod core_union_identity;
#[path = "../core_view_liveness.rs"]
mod core_view_liveness;
#[path = "../core_view_shift.rs"]
mod core_view_shift;
#[path = "../core_wide_forall.rs"]
mod core_wide_forall;
#[path = "../infinite_difference.rs"]
mod infinite_difference;
#[path = "../let_constant_action.rs"]
mod let_constant_action;
#[path = "../replaced_guard.rs"]
mod replaced_guard;
#[path = "../scoped_value_target.rs"]
mod scoped_value_target;
#[path = "../standard_instances.rs"]
mod standard_instances;
#[path = "../standard_operator_copies.rs"]
mod standard_operator_copies;
#[path = "../startup_large_set.rs"]
mod startup_large_set;
