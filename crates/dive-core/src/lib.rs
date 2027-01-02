//! `dive-core`: Core, dive's compiled execution core for explicit-state
//! model checking.
//!
//! Core turns a bound specification into a [`Plan`] and evaluates it over
//! compact value handles instead of tree-walking the IR. [`compile()`] takes
//! `dive_ir` plus the binder's [`Handoff`] (constants, roles and the
//! definitions left to evaluate) and compiles every value expression and
//! every action into flat node arrays. A [`Machine`] interprets those nodes
//! over a [`Heap`]: persistent values live in a hash-consed, sharded
//! [`Store`] shared by all workers, and each worker builds intermediate
//! values in its own transient arena, released once a state is accepted.
//! Successor generation follows TLC's `getNextStates` rules and hands each
//! initial state and successor to a [`Sink`]; the exploration engine in
//! `dive-explore` provides that sink and does the searching, storing and
//! checking.
//!
//! Core serves both profiles, dive's default and `--compat=tlc`: it keeps
//! TLC's evaluation order and error classes, supports either integer mode
//! and either value order, and implements `SYMMETRY` reduction. Anything it
//! does not implement exactly is refused before or during the run with an
//! `unsupported` result naming the construct, never approximated.
//!
//! - [`handle`]: 64-bit tagged value words.
//! - [`store`]: the hash-consed, sharded persistent store.
//! - [`arena`]: the per-worker transient arena with epochs.
//! - [`heap`]: hashing, equality, order, builders and interning.
//! - [`int`]: integers of any size, in both integer modes.
//! - [`mod@compile`]: the plan compiler from `dive_ir` plus the binder handoff.
//! - [`eval`]: the interpreter for value nodes.
//! - [`generate`]: TLC's successor-generation rules.
//! - [`memo`]: keyed result caches.
//! - [`opts`]: strategy switches for ablation.
//!
//! # Example
//!
//! ```
//! use std::sync::Arc;
//! use dive_core::{Handle, Heap, Store};
//!
//! let store = Arc::new(Store::default());
//! let mut heap = Heap::new(store, false, false);
//! let one = Handle::int(1).unwrap();
//! let two = Handle::int(2).unwrap();
//! let a = heap.set_from(&mut vec![two, one]);
//! let b = heap.set_from(&mut vec![one, two, one]);
//! assert!(heap.eq(a, b));
//! let (pa, pb) = (heap.intern(a).unwrap(), heap.intern(b).unwrap());
//! assert_eq!(pa, pb); // hash-consed
//! ```
#![forbid(unsafe_code)]

pub mod arena;
pub mod candidate_codec;
pub mod certain;
mod compare;
pub mod compile;
pub mod convert;
pub mod debug;
mod eq3;
pub mod eval;
pub mod frontier_codec;
pub mod generate;
pub mod handle;
pub mod heap;
pub mod int;
pub mod kept;
pub mod key;
mod label_guard;
mod member_index;
pub mod memo;
mod mixed;
pub mod node;
pub mod opts;
pub mod owned_exchange;
pub mod packed_rows;
pub mod plan;
pub mod print;
pub mod random;
pub mod stdlib;
pub mod store;
pub mod strings;
pub mod symmetry;
pub mod unbounded;
mod walk;

pub use compile::{Handoff, Role, compile};
pub use eval::PERMUTED_ORDER;
pub use eval::{Machine, SimulationAccess};
pub use generate::Sink;
pub use generate::{WORKER_STACK, declare_stack, spawn_worker};
pub use handle::Handle;
pub use heap::Heap;
pub use label_guard::BoundActionIndex;
pub use opts::Opts;
pub use plan::Plan;
pub use store::{Semantics, Store};

/// What kind of failure an [`Error`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// A construct or size the core does not implement: never a verdict.
    Unsupported,
    /// An evaluation error TLC would also raise, with its TLC class
    /// ([`Error::tlc`]). The engine decides the reported site class.
    Eval,
    /// A bug in the core.
    Internal,
    /// Not an error: the sink ended the enumeration.
    Stop,
}

/// An error of the core. Boxed, so that `Result<Handle, Error>` is two
/// words and returns in registers on the interpreter's hot path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error(Box<ErrorData>);

/// The contents of an [`Error`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErrorData {
    /// The kind.
    pub kind: ErrorKind,
    /// What happened.
    pub message: String,
    /// TLC's class of an [`ErrorKind::Eval`] error, when the core knows it.
    /// `None` is an unclassified error, which the engine must not report
    /// as a verdict: it names it as unsupported instead.
    pub tlc: Option<TlcClass>,
    /// What an open comparison's error says of the readings that dive did not
    /// finish.
    pub readings: Readings,
    /// The first open comparison's error, when this is the undecided refusal
    /// of a result that combines several.
    pub opened: Option<Error>,
    /// Whether an [`ErrorKind::Unsupported`] error refuses to build a set
    /// for its size ([`Error::too_large`]).
    pub too_large: bool,
    /// Whether it refuses to build a set for the memory left
    /// ([`Error::no_room`]).
    pub no_room: bool,
    /// The rule that made the error, where other code must know it
    /// ([`Error::cause`]).
    pub cause: Option<dive_value::Cause>,
}

/// What the error of an open expression says of its value under each reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Readings {
    /// Nothing.
    Unknown,
    /// Each gives a Boolean.
    Boolean,
    /// Each gives a value, and that of one may be no Boolean.
    Value,
    /// The error stands for the failure of a later conjunct (D-062): no other
    /// operand decides past it, as none decides past that failure.
    Fail,
    /// One may fail, as nothing proves that it does not. No other operand
    /// decides past that either.
    MayFail,
}

/// How TLC raises an evaluation error: its `EC` code and whether it is an
/// `EvalException` (which a Java override passes through, and which the
/// checker reports with its own code) or an `Assert.fail`.
/// The site rules stay with the engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlcClass {
    /// The `tlc2.output.EC` code: 1000 for `GENERAL`.
    pub code: u32,
    /// Whether TLC raises it as an `EvalException`.
    pub eval_exception: bool,
}

impl TlcClass {
    /// `Assert.fail(EC.GENERAL, ...)`, TLC's most common evaluation error.
    pub const GENERAL: Self = Self {
        code: 1000,
        eval_exception: false,
    };

    /// An `EvalException` with `code`.
    #[must_use]
    pub const fn eval_exception(code: u32) -> Self {
        Self {
            code,
            eval_exception: true,
        }
    }
}

impl Error {
    fn new(kind: ErrorKind, message: String) -> Self {
        Self(Box::new(ErrorData {
            kind,
            message,
            tlc: None,
            readings: Readings::Unknown,
            opened: None,
            too_large: false,
            no_room: false,
            cause: None,
        }))
    }

    /// An unsupported construct.
    #[must_use]
    pub fn unsupported(what: impl Into<String>) -> Self {
        Self::new(ErrorKind::Unsupported, what.into())
    }

    /// The refusal to build a set for its size. An operator that needs no
    /// built set answers from the set's expression instead; anywhere else it
    /// is an unsupported construct.
    ///
    /// ```
    /// use dive_core::{Error, ErrorKind};
    /// let e = Error::too_large("a set of more than 2^24 elements");
    /// assert_eq!(e.kind(), ErrorKind::Unsupported);
    /// assert!(e.is_too_large());
    /// assert!(!Error::unsupported("x").is_too_large());
    /// ```
    #[must_use]
    pub fn too_large(what: impl Into<String>) -> Self {
        let mut e = Self::unsupported(what);
        e.0.too_large = true;
        e
    }

    /// Whether this refuses to build a set for its size.
    #[must_use]
    pub fn is_too_large(&self) -> bool {
        self.0.too_large
    }

    /// The refusal to build a set for the memory left. No other way of
    /// answering is tried: the answer must not depend on the machine.
    ///
    /// ```
    /// let e = dive_core::Error::no_room();
    /// assert!(e.is_no_room() && !e.is_too_large());
    /// ```
    #[must_use]
    pub fn no_room() -> Self {
        let mut e = Self::unsupported(
            "building a set that takes more memory than the limit leaves (--max-memory)",
        );
        e.0.no_room = true;
        e
    }

    /// Whether this refuses to build a set for the memory left.
    #[must_use]
    pub fn is_no_room(&self) -> bool {
        self.0.no_room
    }

    /// An unclassified evaluation error: the core has not established that
    /// TLC raises it, or with which class.
    #[must_use]
    pub fn eval(what: impl Into<String>) -> Self {
        Self::new(ErrorKind::Eval, what.into())
    }

    /// An evaluation error of TLC class `tlc`.
    ///
    /// ```
    /// use dive_core::{Error, TlcClass};
    /// let e = Error::eval_class(TlcClass::eval_exception(2179), "The second argument of \\div is 0.");
    /// assert_eq!(e.tlc(), Some(TlcClass { code: 2179, eval_exception: true }));
    /// assert_eq!(Error::eval("x").tlc(), None);
    /// ```
    #[must_use]
    pub fn eval_class(tlc: TlcClass, what: impl Into<String>) -> Self {
        Self(Box::new(ErrorData {
            kind: ErrorKind::Eval,
            message: what.into(),
            tlc: Some(tlc),
            readings: Readings::Unknown,
            opened: None,
            too_large: false,
            no_room: false,
            cause: None,
        }))
    }

    /// This error of an open comparison, standing for the failure of a later
    /// conjunct ([`Readings::Fail`]).
    #[must_use]
    pub(crate) fn failing(mut self) -> Self {
        self.0.readings = Readings::Fail;
        self
    }

    /// This error of an open expression, which gives a Boolean under every
    /// reading if `boolean`. A connective of such operands and of operands
    /// with a value gives one too.
    #[must_use]
    pub(crate) fn boolean(mut self, boolean: bool) -> Self {
        if !self.fails() {
            self.0.readings = if boolean {
                Readings::Boolean
            } else {
                Readings::Unknown
            };
        }
        self
    }

    /// This error of an open expression that may fail under a reading
    /// ([`Readings::MayFail`]).
    #[must_use]
    pub(crate) fn unproven(mut self) -> Self {
        self.0.readings = Readings::MayFail;
        self
    }

    /// Whether this stands for a failure or for a possible one
    /// ([`Readings::Fail`], [`Readings::MayFail`]).
    pub(crate) fn fails(&self) -> bool {
        matches!(self.0.readings, Readings::Fail | Readings::MayFail)
    }

    /// Whether this is the error of a possible failure ([`Self::unproven`]).
    pub(crate) fn is_unproven(&self) -> bool {
        self.0.readings == Readings::MayFail
    }

    /// This error where another operand may decide. A possible failure is then
    /// a refusal: the whole may have a value.
    pub(crate) fn beside_others(self) -> Self {
        if self.is_unproven() {
            crate::eq3::undecided_after(&self).unproven()
        } else {
            self
        }
    }

    /// Whether the open expression gives a Boolean under every reading.
    pub(crate) fn is_boolean(&self) -> bool {
        self.0.readings == Readings::Boolean
    }

    /// This error of an open expression that gives a value under every reading,
    /// always a Boolean if `boolean`.
    pub(crate) fn valued(mut self, boolean: bool) -> Self {
        self.0.readings = if boolean {
            Readings::Boolean
        } else {
            Readings::Value
        };
        self
    }

    /// This error of an expression that must give a Boolean: it stands for a
    /// failure if a reading may give another value.
    pub(crate) fn must_be_boolean(self) -> Self {
        if self.0.readings == Readings::Value {
            self.failing()
        } else {
            self
        }
    }

    /// This error of one part of an expression, which says nothing about the
    /// parts that were not evaluated.
    #[must_use]
    pub(crate) fn of_part(self) -> Self {
        self.boolean(false)
    }

    /// This undecided refusal of a result that combines `first` with other
    /// open comparisons.
    #[must_use]
    pub(crate) fn opened_by(mut self, first: Self) -> Self {
        self.0.opened = Some(first.first_opened());
        self
    }

    /// The error of the first open comparison that this error combines, else
    /// this error.
    #[must_use]
    pub(crate) fn first_opened(mut self) -> Self {
        self.0.opened.take().unwrap_or(self)
    }

    /// TLC's class of an evaluation error the core has classified.
    #[must_use]
    pub fn tlc(&self) -> Option<TlcClass> {
        self.0.tlc
    }

    /// This error, made by the rule `cause`.
    ///
    /// ```
    /// use dive_core::Error;
    /// use dive_value::Cause;
    /// let e = Error::eval("no order").caused_by(Cause::NoOrder);
    /// assert_eq!(e.cause(), Some(Cause::NoOrder));
    /// assert_eq!(Error::eval("no order").cause(), None);
    /// ```
    #[must_use]
    pub fn caused_by(mut self, cause: dive_value::Cause) -> Self {
        self.0.cause = Some(cause);
        self
    }

    /// The rule that made this error, whatever its text says.
    #[must_use]
    pub fn cause(&self) -> Option<dive_value::Cause> {
        self.0.cause
    }

    /// An internal error.
    #[must_use]
    pub fn internal(what: impl Into<String>) -> Self {
        Self::new(ErrorKind::Internal, what.into())
    }

    /// The sink's stop.
    #[must_use]
    pub fn stop() -> Self {
        Self::new(ErrorKind::Stop, String::new())
    }

    /// The kind.
    #[must_use]
    pub fn kind(&self) -> ErrorKind {
        self.0.kind
    }

    /// The message.
    #[must_use]
    pub fn message(&self) -> &str {
        &self.0.message
    }

    /// The kind and the message.
    #[must_use]
    pub fn into_parts(self) -> (ErrorKind, String) {
        (self.0.kind, self.0.message)
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0.message)
    }
}

impl std::error::Error for Error {}
