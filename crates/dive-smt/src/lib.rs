//! The SMT backend of dive's symbolic checker (ADR 0181).
//!
//! The crate is pure: it returns script bytes and reads answer bytes, and
//! touches no file, process or solver. It has no public items yet.
#![forbid(unsafe_code)]
