//! The packed strategy (`--strategy compiled`).
//!
//! A bound model is lowered to guarded updates on a machine word ([`word`]) and
//! searched on a dense bitset or a set of rows. Ported from `scripts/symbolic/packed_codegen.py`
//! and `packed_worker.rs.in`.

pub mod checked;
pub(crate) mod cycle;
pub mod graph;
pub mod lower;
mod mask;
mod permutation;
pub mod program;
pub mod rank;
pub mod search;
pub mod witness;
pub mod word;
