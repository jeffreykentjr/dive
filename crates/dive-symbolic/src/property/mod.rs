//! Property proofs.
//!
//! `--property-proof NAME` proves one configured invariant: it binds the
//! labeled relation in the [`model`] dialect, closes the initial states over
//! the bits the property depends on, and certifies the closed set against
//! every action. Ported from `scripts/symbolic/property_proof.py`.

pub mod certify;
pub mod closure;
pub mod counters;
pub mod infer;
pub mod model;
pub(crate) mod rebuild;
pub mod session;
