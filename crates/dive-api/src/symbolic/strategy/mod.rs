//! One file per strategy. [`check`](super::check) dispatches to them; each
//! is filled by the slice that ports its strategy.

pub(super) mod auto;
pub(super) mod compiled;
pub(super) mod finite_induction;
pub(super) mod induction;
pub(super) mod occupancy;
pub(super) mod path;
pub(super) mod property;
pub(super) mod smt;
pub(super) mod symbolic;
