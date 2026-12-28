//! Counterexample traces and their validation.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../support/agreed.rs"]
mod agreed;

#[path = "../support/refused.rs"]
mod refused;

#[path = "../support/tlc_runs.rs"]
mod tlc_runs;

#[path = "../candidate_error_traces.rs"]
mod candidate_error_traces;
#[path = "../counterexample_replay.rs"]
mod counterexample_replay;
#[path = "../debugger.rs"]
mod debugger;
#[path = "../invariant_error_traces.rs"]
mod invariant_error_traces;
#[path = "../next_error_traces.rs"]
mod next_error_traces;
#[path = "../ordered_next_words.rs"]
mod ordered_next_words;
#[path = "../original_action_targets.rs"]
mod original_action_targets;
#[path = "../partial_terminal_words.rs"]
mod partial_terminal_words;
#[path = "../repair_word.rs"]
mod repair_word;
#[path = "../symmetry_trace.rs"]
mod symmetry_trace;
#[path = "../trace_composition.rs"]
mod trace_composition;
#[path = "../trace_control_modes.rs"]
mod trace_control_modes;
#[path = "../trace_controls.rs"]
mod trace_controls;
#[path = "../trace_diagnostic_endpoints.rs"]
mod trace_diagnostic_endpoints;
#[path = "../trace_init_parameters.rs"]
mod trace_init_parameters;
#[path = "../trace_private_composition.rs"]
mod trace_private_composition;
#[path = "../trace_private_startup.rs"]
mod trace_private_startup;
#[path = "../trace_random_membership.rs"]
mod trace_random_membership;
#[path = "../trace_runtime_names.rs"]
mod trace_runtime_names;
#[path = "../trace_startup_level.rs"]
mod trace_startup_level;
#[path = "../trace_transformed_randomness.rs"]
mod trace_transformed_randomness;
