//! Simulation, DFID and random choices.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../support/agreed.rs"]
mod agreed;

#[path = "../support/refused.rs"]
mod refused;

#[path = "../dfid.rs"]
mod dfid;
#[path = "../generate_membership.rs"]
mod generate_membership;
#[path = "../generation.rs"]
mod generation;
#[path = "../mode_budgets.rs"]
mod mode_budgets;
#[path = "../sample_validation.rs"]
mod sample_validation;
#[path = "../simulate.rs"]
mod simulate;
#[path = "../simulate_beside_error.rs"]
mod simulate_beside_error;
#[path = "../simulate_cdot_switch.rs"]
mod simulate_cdot_switch;
#[path = "../simulate_check_errors.rs"]
mod simulate_check_errors;
#[path = "../simulate_finite_choices.rs"]
mod simulate_finite_choices;
#[path = "../simulate_output.rs"]
mod simulate_output;
#[path = "../simulate_print.rs"]
mod simulate_print;
#[path = "../simulate_random_init.rs"]
mod simulate_random_init;
#[path = "../simulate_random_init_nested.rs"]
mod simulate_random_init_nested;
#[path = "../simulate_random_ops.rs"]
mod simulate_random_ops;
#[path = "../simulate_retention.rs"]
mod simulate_retention;
#[path = "../simulate_safety_roles.rs"]
mod simulate_safety_roles;
#[path = "../simulate_stop_requests.rs"]
mod simulate_stop_requests;
#[path = "../simulate_temporal.rs"]
mod simulate_temporal;
#[path = "../simulate_trace_dir.rs"]
mod simulate_trace_dir;
#[path = "../simulate_unbounded.rs"]
mod simulate_unbounded;
#[path = "../simulate_workers.rs"]
mod simulate_workers;
#[path = "../view_random.rs"]
mod view_random;
