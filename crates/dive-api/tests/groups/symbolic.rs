//! The symbolic engine through the public API.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../support/alone.rs"]
mod alone;

#[path = "../compiled_reached_layout.rs"]
mod compiled_reached_layout;
#[path = "../compiled_temporal.rs"]
mod compiled_temporal;
#[path = "../instance_replacement.rs"]
mod instance_replacement;
#[path = "../selected_variable.rs"]
mod selected_variable;
#[path = "../self_replacement.rs"]
mod self_replacement;
#[path = "../symbolic_action_agreement.rs"]
mod symbolic_action_agreement;
#[path = "../symbolic_action_constraint.rs"]
mod symbolic_action_constraint;
#[path = "../symbolic_action_position.rs"]
mod symbolic_action_position;
#[path = "../symbolic_action_property.rs"]
mod symbolic_action_property;
#[path = "../symbolic_action_quantifiers.rs"]
mod symbolic_action_quantifiers;
#[path = "../symbolic_action_selection.rs"]
mod symbolic_action_selection;
#[path = "../symbolic_alias.rs"]
mod symbolic_alias;
#[path = "../symbolic_assume.rs"]
mod symbolic_assume;
#[path = "../symbolic_assumptions.rs"]
mod symbolic_assumptions;
#[path = "../symbolic_bigint.rs"]
mod symbolic_bigint;
#[path = "../symbolic_boolean_cells.rs"]
mod symbolic_boolean_cells;
#[path = "../symbolic_boolean_guard.rs"]
mod symbolic_boolean_guard;
#[path = "../symbolic_boolean_select.rs"]
mod symbolic_boolean_select;
#[path = "../symbolic_budget.rs"]
mod symbolic_budget;
#[path = "../symbolic_case_values.rs"]
mod symbolic_case_values;
#[path = "../symbolic_cfg_functions.rs"]
mod symbolic_cfg_functions;
#[path = "../symbolic_cfg_tuples.rs"]
mod symbolic_cfg_tuples;
#[path = "../symbolic_check.rs"]
mod symbolic_check;
#[path = "../symbolic_choose.rs"]
mod symbolic_choose;
#[path = "../symbolic_choose_compound.rs"]
mod symbolic_choose_compound;
#[path = "../symbolic_choose_dead.rs"]
mod symbolic_choose_dead;
#[path = "../symbolic_choose_guard.rs"]
mod symbolic_choose_guard;
#[path = "../symbolic_closures.rs"]
mod symbolic_closures;
#[path = "../symbolic_compiled_nodes.rs"]
mod symbolic_compiled_nodes;
#[path = "../symbolic_const_init.rs"]
mod symbolic_const_init;
#[path = "../symbolic_constants.rs"]
mod symbolic_constants;
#[path = "../symbolic_core_answers.rs"]
mod symbolic_core_answers;
#[path = "../symbolic_dependent_layout.rs"]
mod symbolic_dependent_layout;
#[path = "../symbolic_domain.rs"]
mod symbolic_domain;
#[path = "../symbolic_empty_products.rs"]
mod symbolic_empty_products;
#[path = "../symbolic_enabled_arguments.rs"]
mod symbolic_enabled_arguments;
#[path = "../symbolic_enabled_constants.rs"]
mod symbolic_enabled_constants;
#[path = "../symbolic_enabled_init.rs"]
mod symbolic_enabled_init;
#[path = "../symbolic_enabled_prime.rs"]
mod symbolic_enabled_prime;
#[path = "../symbolic_escape_terms.rs"]
mod symbolic_escape_terms;
#[path = "../symbolic_exact_integers.rs"]
mod symbolic_exact_integers;
#[path = "../symbolic_except.rs"]
mod symbolic_except;
#[path = "../symbolic_except_clauses.rs"]
mod symbolic_except_clauses;
#[path = "../symbolic_except_domain.rs"]
mod symbolic_except_domain;
#[path = "../symbolic_except_empty_function.rs"]
mod symbolic_except_empty_function;
#[path = "../symbolic_except_index.rs"]
mod symbolic_except_index;
#[path = "../symbolic_except_key_kind.rs"]
mod symbolic_except_key_kind;
#[path = "../symbolic_except_key_shapes.rs"]
mod symbolic_except_key_shapes;
#[path = "../symbolic_except_model_key.rs"]
mod symbolic_except_model_key;
#[path = "../symbolic_except_record_tuple_key.rs"]
mod symbolic_except_record_tuple_key;
#[path = "../symbolic_extra_init.rs"]
mod symbolic_extra_init;
#[path = "../symbolic_finite_open_factor.rs"]
mod symbolic_finite_open_factor;
#[path = "../symbolic_finite_set.rs"]
mod symbolic_finite_set;
#[path = "../symbolic_fixed_set.rs"]
mod symbolic_fixed_set;
#[path = "../symbolic_flash_actions.rs"]
mod symbolic_flash_actions;
#[path = "../symbolic_folds.rs"]
mod symbolic_folds;
#[path = "../symbolic_formats.rs"]
mod symbolic_formats;
#[path = "../symbolic_fragment.rs"]
mod symbolic_fragment;
#[path = "../symbolic_front_end.rs"]
mod symbolic_front_end;
#[path = "../symbolic_function_choices.rs"]
mod symbolic_function_choices;
#[path = "../symbolic_function_guard.rs"]
mod symbolic_function_guard;
#[path = "../symbolic_function_sets.rs"]
mod symbolic_function_sets;
#[path = "../symbolic_given_keys.rs"]
mod symbolic_given_keys;
#[path = "../symbolic_golden/mod.rs"]
mod symbolic_golden;
#[path = "../symbolic_graphs.rs"]
mod symbolic_graphs;
#[path = "../symbolic_guarded_assignment.rs"]
mod symbolic_guarded_assignment;
#[path = "../symbolic_implies_equiv.rs"]
mod symbolic_implies_equiv;
#[path = "../symbolic_inferred_fallback.rs"]
mod symbolic_inferred_fallback;
#[path = "../symbolic_inferred_symmetry.rs"]
mod symbolic_inferred_symmetry;
#[path = "../symbolic_init_choice.rs"]
mod symbolic_init_choice;
#[path = "../symbolic_init_conjunction.rs"]
mod symbolic_init_conjunction;
#[path = "../symbolic_init_functions.rs"]
mod symbolic_init_functions;
#[path = "../symbolic_init_only_bounds.rs"]
mod symbolic_init_only_bounds;
#[path = "../symbolic_init_predicate.rs"]
mod symbolic_init_predicate;
#[path = "../symbolic_input.rs"]
mod symbolic_input;
#[path = "../symbolic_instance_behavior.rs"]
mod symbolic_instance_behavior;
#[path = "../symbolic_instance_roles.rs"]
mod symbolic_instance_roles;
#[path = "../symbolic_instance_specialization.rs"]
mod symbolic_instance_specialization;
#[path = "../symbolic_integer_guards.rs"]
mod symbolic_integer_guards;
#[path = "../symbolic_invariant_conjuncts.rs"]
mod symbolic_invariant_conjuncts;
#[path = "../symbolic_java_override.rs"]
mod symbolic_java_override;
#[path = "../symbolic_kvs.rs"]
mod symbolic_kvs;
#[path = "../symbolic_layout_escape.rs"]
mod symbolic_layout_escape;
#[path = "../symbolic_layout_invariant.rs"]
mod symbolic_layout_invariant;
#[path = "../symbolic_lazy_arguments.rs"]
mod symbolic_lazy_arguments;
#[path = "../symbolic_let_field.rs"]
mod symbolic_let_field;
#[path = "../symbolic_let_instances.rs"]
mod symbolic_let_instances;
#[path = "../symbolic_let_level.rs"]
mod symbolic_let_level;
#[path = "../symbolic_let_operators.rs"]
mod symbolic_let_operators;
#[path = "../symbolic_lower.rs"]
mod symbolic_lower;
#[path = "../symbolic_multiple_binders.rs"]
mod symbolic_multiple_binders;
#[path = "../symbolic_nat_function_space.rs"]
mod symbolic_nat_function_space;
#[path = "../symbolic_nat_subsets.rs"]
mod symbolic_nat_subsets;
#[path = "../symbolic_nested_instances.rs"]
mod symbolic_nested_instances;
#[path = "../symbolic_nested_specification.rs"]
mod symbolic_nested_specification;
#[path = "../symbolic_next_sets.rs"]
mod symbolic_next_sets;
#[path = "../symbolic_occupancy.rs"]
mod symbolic_occupancy;
#[path = "../symbolic_open_assignment.rs"]
mod symbolic_open_assignment;
#[path = "../symbolic_operator_arguments.rs"]
mod symbolic_operator_arguments;
#[path = "../symbolic_parameter_init.rs"]
mod symbolic_parameter_init;
#[path = "../symbolic_parameter_primes.rs"]
mod symbolic_parameter_primes;
#[path = "../symbolic_partial.rs"]
mod symbolic_partial;
#[path = "../symbolic_partition_filter.rs"]
mod symbolic_partition_filter;
#[path = "../symbolic_path_layout.rs"]
mod symbolic_path_layout;
#[path = "../symbolic_path_sequences.rs"]
mod symbolic_path_sequences;
#[path = "../symbolic_path_temporal.rs"]
mod symbolic_path_temporal;
#[path = "../symbolic_power.rs"]
mod symbolic_power;
#[path = "../symbolic_predicates.rs"]
mod symbolic_predicates;
#[path = "../symbolic_prefix_tuples.rs"]
mod symbolic_prefix_tuples;
#[path = "../symbolic_prime.rs"]
mod symbolic_prime;
#[path = "../symbolic_primed_membership.rs"]
mod symbolic_primed_membership;
#[path = "../symbolic_primed_tests.rs"]
mod symbolic_primed_tests;
#[path = "../symbolic_proof_edits.rs"]
mod symbolic_proof_edits;
#[path = "../symbolic_proof_oracles.rs"]
mod symbolic_proof_oracles;
#[path = "../symbolic_property_others.rs"]
mod symbolic_property_others;
#[path = "../symbolic_property_replay.rs"]
mod symbolic_property_replay;
#[path = "../symbolic_property_walked_exists.rs"]
mod symbolic_property_walked_exists;
#[path = "../symbolic_quantified_guard.rs"]
mod symbolic_quantified_guard;
#[path = "../symbolic_quantifier_decided.rs"]
mod symbolic_quantifier_decided;
#[path = "../symbolic_quantifier_order.rs"]
mod symbolic_quantifier_order;
#[path = "../symbolic_random/main.rs"]
mod symbolic_random;
#[path = "../symbolic_reachable_escape.rs"]
mod symbolic_reachable_escape;
#[path = "../symbolic_reachable_partial.rs"]
mod symbolic_reachable_partial;
#[path = "../symbolic_read_index.rs"]
mod symbolic_read_index;
#[path = "../symbolic_record_apply.rs"]
mod symbolic_record_apply;
#[path = "../symbolic_record_functions.rs"]
mod symbolic_record_functions;
#[path = "../symbolic_record_init.rs"]
mod symbolic_record_init;
#[path = "../symbolic_record_store.rs"]
mod symbolic_record_store;
#[path = "../symbolic_record_tuple.rs"]
mod symbolic_record_tuple;
#[path = "../symbolic_recursion.rs"]
mod symbolic_recursion;
#[path = "../symbolic_recursive_action.rs"]
mod symbolic_recursive_action;
#[path = "../symbolic_recursive_action_temporal.rs"]
mod symbolic_recursive_action_temporal;
#[path = "../symbolic_recursive_functions.rs"]
mod symbolic_recursive_functions;
#[path = "../symbolic_refinement.rs"]
mod symbolic_refinement;
#[path = "../symbolic_rejection_diagnostics.rs"]
mod symbolic_rejection_diagnostics;
#[path = "../symbolic_repeated_assignment.rs"]
mod symbolic_repeated_assignment;
#[path = "../symbolic_replay_no_value.rs"]
mod symbolic_replay_no_value;
#[path = "../symbolic_select_seq.rs"]
mod symbolic_select_seq;
#[path = "../symbolic_selectors.rs"]
mod symbolic_selectors;
#[path = "../symbolic_seq_membership.rs"]
mod symbolic_seq_membership;
#[path = "../symbolic_sequence_domain.rs"]
mod symbolic_sequence_domain;
#[path = "../symbolic_sequence_slices.rs"]
mod symbolic_sequence_slices;
#[path = "../symbolic_sequences.rs"]
mod symbolic_sequences;
#[path = "../symbolic_set_map.rs"]
mod symbolic_set_map;
#[path = "../symbolic_set_shape.rs"]
mod symbolic_set_shape;
#[path = "../symbolic_set_to_seq.rs"]
mod symbolic_set_to_seq;
#[path = "../symbolic_sets_of_sets.rs"]
mod symbolic_sets_of_sets;
#[path = "../symbolic_simulate_constraint.rs"]
mod symbolic_simulate_constraint;
#[path = "../symbolic_single_union.rs"]
mod symbolic_single_union;
#[path = "../symbolic_smt.rs"]
mod symbolic_smt;
#[path = "../symbolic_standard_sets.rs"]
mod symbolic_standard_sets;
#[path = "../symbolic_startup.rs"]
mod symbolic_startup;
#[path = "../symbolic_state_guards.rs"]
mod symbolic_state_guards;
#[path = "../symbolic_state_index.rs"]
mod symbolic_state_index;
#[path = "../symbolic_state_property.rs"]
mod symbolic_state_property;
#[path = "../symbolic_std_guards.rs"]
mod symbolic_std_guards;
#[path = "../symbolic_step_box_action.rs"]
mod symbolic_step_box_action;
#[path = "../symbolic_step_guard.rs"]
mod symbolic_step_guard;
#[path = "../symbolic_subset_binders.rs"]
mod symbolic_subset_binders;
#[path = "../symbolic_substitution.rs"]
mod symbolic_substitution;
#[path = "../symbolic_symmetric_steps.rs"]
mod symbolic_symmetric_steps;
#[path = "../symbolic_temporal.rs"]
mod symbolic_temporal;
#[path = "../symbolic_tlc_module.rs"]
mod symbolic_tlc_module;
#[path = "../symbolic_tuple_equality.rs"]
mod symbolic_tuple_equality;
#[path = "../symbolic_tuples.rs"]
mod symbolic_tuples;
#[path = "../symbolic_union_binders.rs"]
mod symbolic_union_binders;
#[path = "../symbolic_violation_depth.rs"]
mod symbolic_violation_depth;
#[path = "../symbolic_whole_layout.rs"]
mod symbolic_whole_layout;
#[path = "../symbolic_wide_integers.rs"]
mod symbolic_wide_integers;
#[path = "../symbolic_wide_layout.rs"]
mod symbolic_wide_layout;
#[path = "../symbolic_zero_based.rs"]
mod symbolic_zero_based;
