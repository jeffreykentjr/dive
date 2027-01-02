//! Liveness, temporal properties and fairness.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../support/core_final.rs"]
mod core_final;

#[path = "../support/refused.rs"]
mod refused;

#[path = "../action_arguments.rs"]
mod action_arguments;
#[path = "../cold_fair.rs"]
mod cold_fair;
#[path = "../enabled_false_prefix.rs"]
mod enabled_false_prefix;
#[path = "../enabled_values.rs"]
mod enabled_values;
#[path = "../fairness_primary.rs"]
mod fairness_primary;
#[path = "../initial_temporal_error.rs"]
mod initial_temporal_error;
#[path = "../invariant_beside_undefined_step.rs"]
mod invariant_beside_undefined_step;
#[path = "../liveness_analyze.rs"]
mod liveness_analyze;
#[path = "../liveness_attribution.rs"]
mod liveness_attribution;
#[path = "../liveness_budget.rs"]
mod liveness_budget;
#[path = "../liveness_concat_capture_types.rs"]
mod liveness_concat_capture_types;
#[path = "../liveness_final_context.rs"]
mod liveness_final_context;
#[path = "../liveness_instance_constant_violations.rs"]
mod liveness_instance_constant_violations;
#[path = "../liveness_instance_constants.rs"]
mod liveness_instance_constants;
#[path = "../liveness_native_results.rs"]
mod liveness_native_results;
#[path = "../liveness_nested_enabled.rs"]
mod liveness_nested_enabled;
#[path = "../liveness_original_action_targets.rs"]
mod liveness_original_action_targets;
#[path = "../liveness_output.rs"]
mod liveness_output;
#[path = "../liveness_periodic.rs"]
mod liveness_periodic;
#[path = "../liveness_recursive_functions.rs"]
mod liveness_recursive_functions;
#[path = "../liveness_selectseq_captures.rs"]
mod liveness_selectseq_captures;
#[path = "../liveness_solutions.rs"]
mod liveness_solutions;
#[path = "../nested_enabled.rs"]
mod nested_enabled;
#[path = "../operator_arguments_everywhere.rs"]
mod operator_arguments_everywhere;
#[path = "../product_vertex_limits.rs"]
mod product_vertex_limits;
#[path = "../quantified_properties.rs"]
mod quantified_properties;
#[path = "../recursive_fairness.rs"]
mod recursive_fairness;
#[path = "../recursive_temporal.rs"]
mod recursive_temporal;
#[path = "../shared_check_names.rs"]
mod shared_check_names;
#[path = "../state_atom_evidence.rs"]
mod state_atom_evidence;
#[path = "../step_property_beside_temporal.rs"]
mod step_property_beside_temporal;
#[path = "../symmetry_liveness.rs"]
mod symmetry_liveness;
#[path = "../temporal.rs"]
mod temporal;
#[path = "../temporal_evidence.rs"]
mod temporal_evidence;
#[path = "../temporal_fault_order.rs"]
mod temporal_fault_order;
#[path = "../temporal_finite_prefix.rs"]
mod temporal_finite_prefix;
#[path = "../temporal_forwarding.rs"]
mod temporal_forwarding;
#[path = "../temporal_next_certification.rs"]
mod temporal_next_certification;
#[path = "../temporal_operators.rs"]
mod temporal_operators;
#[path = "../temporal_refusal_reasons.rs"]
mod temporal_refusal_reasons;
#[path = "../temporal_row_demand.rs"]
mod temporal_row_demand;
#[path = "../temporal_startup.rs"]
mod temporal_startup;
#[path = "../temporal_startup_before_assume.rs"]
mod temporal_startup_before_assume;
#[path = "../temporal_startup_shapes.rs"]
mod temporal_startup_shapes;
