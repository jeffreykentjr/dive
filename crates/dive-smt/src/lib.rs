//! The SMT backend of dive's symbolic checker.
//!
//! [`bounded`] and [`induction`] turn a
//! [`System`](dive_symbolic::system::System) into SMT-LIB
//! transcripts with one `(check-sat)` per question. This crate runs no solver
//! and reads no file: the caller sends [`Obligations::script`] to a solver
//! and hands the answers back to [`Obligations::verdict`].
//!
//! A [`Verdict`] never claims more than the answers support. An `unknown`
//! answer makes it [`Verdict::Unknown`], and so does a reachable application
//! of an operator outside its domain or type.

mod eval;
mod script;
mod unroll;
mod value;
mod verdict;

pub use unroll::{Obligations, bounded, bounded_filtered, induction};
pub use verdict::{Answer, Check, Question, Verdict};

#[cfg(test)]
mod tests;
