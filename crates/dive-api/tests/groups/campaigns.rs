//! Fixture-wide campaigns, mostly gated by environment variables.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../counterexample_validation.rs"]
mod counterexample_validation;
#[path = "../fault_injection.rs"]
mod fault_injection;
#[path = "../metamorphic.rs"]
mod metamorphic;
#[path = "../metamorphic_directional.rs"]
mod metamorphic_directional;
#[path = "../output_agreement.rs"]
mod output_agreement;
