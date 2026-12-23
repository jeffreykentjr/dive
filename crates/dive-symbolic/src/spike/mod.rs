//! Spike S1 (throwaway): one lowering of `SymbolicInput` to `System`, one
//! grounder over `Term`, and BDD and SMT-LIB algebras under it.
pub mod backend;
pub mod ground;
pub mod lower;
