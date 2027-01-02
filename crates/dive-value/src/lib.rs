//! `dive-value`: TLA+ values with TLC's canonical ordering, equality, printing and
//! fingerprints; model values; lazy and enumerable sets.
//!
//! The crate has no dependencies on other dive crates. The design records behind it
//! are in the repository's [decision records](https://github.com/jeffreykentjr/dive/tree/main/docs/decisions).
//!
//! # Overview
//!
//! - [`Value`]: an immutable, 16-byte, `Send + Sync` value; compound values are shared
//!   behind `Arc`s, so cloning is cheap.
//! - [`Ctx`]: the semantics of a run: [`IntMode`] (TLC's 32-bit integers or
//!   arbitrary precision) and [`ValueOrder`] (TLC's intern order or dive's canonical
//!   order). Defaults are dive's; [`Ctx::tlc`] is `--compat=tlc`.
//! - [`Interner`]: the run's table of names (strings, model values, record fields).
//! - [`tlc`]: TLC's checked equality, comparison and membership, with TLC's errors.
//! - [`mod@print`]: TLC's value printing and pretty-printer.
//! - [`fp64`]: TLC's FP64 fingerprints.
//! - [`json`]: TLC's JSON form of values.
//! - [`codec`]: compact, deterministic byte encodings of values for state storage.
//! - [`readings`]: the search over identifications of values TLA+ leaves
//!   open, which the evaluators use to settle a judgment that depends on them.
//! - [`sortable`]: which sets have an order that no comparison of values of
//!   different kinds decides.
//!
//! ```
//! use dive_value::{Ctx, Interner, Value, print::print_value, tlc};
//!
//! let ctx = Ctx::tlc();
//! let names = Interner::new();
//! let s = Value::set(
//!     vec![Value::string(&names, "b"), Value::string(&names, "a")],
//!     ctx,
//! )?;
//! // TLC orders strings by intern order: "b" was interned first.
//! assert_eq!(print_value(&s, ctx)?, r#"{"b", "a"}"#);
//!
//! // TLC refuses to compare an integer with a string.
//! let err = tlc::equals(&Value::from(1), &Value::string(&names, "a"), ctx).unwrap_err();
//! assert_eq!(err.message(), "Attempted to check equality of integer 1 with non-integer:\n\"a\"");
//! # Ok::<(), dive_value::ValueError>(())
//! ```
#![forbid(unsafe_code)]

/// The SHA-256 of this crate's covered sources, computed by its build script
/// (ADR 0175). The symbolic implementation identity combines it with the
/// other covered crates' digests, so a stored receipt, seal or obligation
/// cache from a build with other sources authorizes nothing.
pub const SOURCE_DIGEST: &str = env!("DIVE_SOURCE_DIGEST");

mod atom;
pub mod codec;
mod comparable;
mod construction;
pub use construction::ConstructionError;
mod ctx;
mod depth;
mod enumerate;
mod error;
pub mod fp64;
mod function_domain;
mod int;
pub mod json;
mod names;
pub mod ops;
mod order;
mod pprint;
pub mod print;
pub mod readings;
mod receiver;
mod room;
pub mod sortable;
pub mod stop;
mod stream;
mod subsets;
mod text;
pub mod tlc;
mod value;
#[doc(hidden)]
pub mod walk;

pub use atom::{Atom, Interner};
pub use ctx::{Ctx, IntMode, ValueOrder};
pub use depth::{MAX_DEPTH, checked_operation_depth};
pub use enumerate::MAX_ENUMERATION;
pub use error::{Cause, ENUMERATION_CAP, ErrorKind, MEMORY_CAP, Result, ValueError};
pub use int::Int;
pub use names::NameError;
pub use receiver::{ReceiverDomain, ReceiverFailure, ReceiverMethod};
pub use room::{
    LARGE_ALLOCATION, MAX_SET_BYTES, MAX_TEXT_BYTES, MemoryLimit, MemoryLimitScope, SetRoom,
    limit_memory, memory_allows, memory_is_limited, refused_for_memory, sequence_room, text_room,
    written_room,
};
pub use stream::{ConcreteSubsetStream, SubsetCommit, SubsetScratch};
pub use subsets::{MAX_SIZED_SUBSET_ELEMENTS, next_sized_subset, sized_subset_count};
pub use text::{SPLIT_CHARACTER, utf16_substring};
pub use value::{
    DeferredKind, DeferredSet, DomainLookup, Fcn, FcnKind, Set, SetKind, Value,
    quiet_operation_active,
};

/// An owned incremental stream of set elements, with no complete output buffer.
/// See [`Set::concrete_element_stream`] for construction and a bounded example.
pub type SetElementStream = Box<dyn Iterator<Item = Value> + Send>;
