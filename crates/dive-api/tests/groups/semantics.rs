//! Evaluation, configuration and reporting behavior.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../support/agreed.rs"]
mod agreed;

#[path = "../support/alone.rs"]
mod alone;

#[path = "../support/core_final.rs"]
mod core_final;

#[path = "../support/memory_observations.rs"]
mod memory_observations;

#[path = "../support/refused.rs"]
mod refused;

#[path = "../assumption_property.rs"]
mod assumption_property;
#[path = "../bits_scope.rs"]
mod bits_scope;
#[path = "../bounded_path.rs"]
mod bounded_path;
#[path = "../budget.rs"]
mod budget;
#[path = "../callback_enabled.rs"]
mod callback_enabled;
#[path = "../candidate_diagnostic_mismatch.rs"]
mod candidate_diagnostic_mismatch;
#[path = "../check_error_claim.rs"]
mod check_error_claim;
#[path = "../config_name_order.rs"]
mod config_name_order;
#[path = "../config_wide_json.rs"]
mod config_wide_json;
#[path = "../configured_random.rs"]
mod configured_random;
#[path = "../configured_temporal_operators.rs"]
mod configured_temporal_operators;
#[path = "../constraint_error_endings.rs"]
mod constraint_error_endings;
#[path = "../constructor_covers.rs"]
mod constructor_covers;
#[path = "../deep_infix_chain.rs"]
mod deep_infix_chain;
#[path = "../deferred_domains.rs"]
mod deferred_domains;
#[path = "../deferred_filter_scalar.rs"]
mod deferred_filter_scalar;
#[path = "../depth_at_stop.rs"]
mod depth_at_stop;
#[path = "../empty_subset_base.rs"]
mod empty_subset_base;
#[path = "../enumeration_cap.rs"]
mod enumeration_cap;
#[path = "../eq3_cases.rs"]
mod eq3_cases;
#[path = "../error_class_across_workers.rs"]
mod error_class_across_workers;
#[path = "../error_positions.rs"]
mod error_positions;
#[path = "../error_texts.rs"]
mod error_texts;
#[path = "../exact_integer_report.rs"]
mod exact_integer_report;
#[path = "../exit_conventions.rs"]
mod exit_conventions;
#[path = "../final_empty_properties.rs"]
mod final_empty_properties;
#[path = "../final_safety_roles.rs"]
mod final_safety_roles;
#[path = "../finiteness_factor_order.rs"]
mod finiteness_factor_order;
#[path = "../graph_demand.rs"]
mod graph_demand;
#[path = "../graph_label_policy.rs"]
mod graph_label_policy;
#[path = "../graph_product_demand.rs"]
mod graph_product_demand;
#[path = "../host_inputs.rs"]
mod host_inputs;
#[path = "../instance_naturals.rs"]
mod instance_naturals;
#[path = "../invariant_certification.rs"]
mod invariant_certification;
#[path = "../invariant_error_claim.rs"]
mod invariant_error_claim;
#[path = "../java_time.rs"]
mod java_time;
#[path = "../support/layout.rs"]
mod layout;
#[path = "../lazy_domains.rs"]
mod lazy_domains;
#[path = "../level_constraint_check.rs"]
mod level_constraint_check;
#[path = "../name_cdot.rs"]
mod name_cdot;
#[path = "../named_induction.rs"]
mod named_induction;
#[path = "../native_sequence_operators.rs"]
mod native_sequence_operators;
#[path = "../native_temporal_operators.rs"]
mod native_temporal_operators;
#[path = "../next_error_claim.rs"]
mod next_error_claim;
#[path = "../next_partial_parameter.rs"]
mod next_partial_parameter;
#[path = "../op_literal.rs"]
mod op_literal;
#[path = "../ordered_error_families.rs"]
mod ordered_error_families;
#[path = "../ordinary_cdot.rs"]
mod ordinary_cdot;
#[path = "../ordinary_final.rs"]
mod ordinary_final;
#[path = "../primed_covers.rs"]
mod primed_covers;
#[path = "../product_operations.rs"]
mod product_operations;
#[path = "../product_receivers.rs"]
mod product_receivers;
#[path = "../receiver_comparison_provenance.rs"]
mod receiver_comparison_provenance;
#[path = "../recursive_configured.rs"]
mod recursive_configured;
#[path = "../reference_finiteness_demand.rs"]
mod reference_finiteness_demand;
#[path = "../replay_argument_keys.rs"]
mod replay_argument_keys;
#[path = "../report_schema.rs"]
mod report_schema;
#[path = "../seen_invariant_property.rs"]
mod seen_invariant_property;
#[path = "../semantic_argument_help.rs"]
mod semantic_argument_help;
#[path = "../set_conversion_demand.rs"]
mod set_conversion_demand;
#[path = "../std_definition_override.rs"]
mod std_definition_override;
#[path = "../svg_point.rs"]
mod svg_point;
#[path = "../symmetry_budget.rs"]
mod symmetry_budget;
#[path = "../symmetry_default.rs"]
mod symmetry_default;
#[path = "../symmetry_orbit_census.rs"]
mod symmetry_orbit_census;
#[path = "../symmetry_startup.rs"]
mod symmetry_startup;
#[path = "../temporal_error_claim.rs"]
mod temporal_error_claim;
#[path = "../temporal_instance_error.rs"]
mod temporal_instance_error;
#[path = "../temporal_state_strings.rs"]
mod temporal_state_strings;
#[path = "../temporal_violation_beside_error.rs"]
mod temporal_violation_beside_error;
#[path = "../temporal_violation_whatever_part.rs"]
mod temporal_violation_whatever_part;
#[path = "../tlc_coverage.rs"]
mod tlc_coverage;
#[path = "../tlcget_config.rs"]
mod tlcget_config;
#[path = "../value_method_provenance.rs"]
mod value_method_provenance;
