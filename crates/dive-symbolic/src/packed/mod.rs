//! The packed strategy (`--strategy compiled`).
//!
//! A bound model that fits a machine word is lowered to guarded updates and
//! searched on a dense bitset. Ported from `scripts/symbolic/packed_codegen.py`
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
