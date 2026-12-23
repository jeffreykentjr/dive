//! The unrolling interface of a backend: bounded checking, k-induction,
//! induction and trace invariants (ADR 0181 s.5). Queries are batches, so
//! that a solver can run in another process.

use crate::datum::Datum;
use crate::sort::Layout;
use crate::space::Halt;
use crate::system::System;

/// A predicate of a [`System`], by list and position.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PredicateId {
    /// Of [`System::invariants`].
    Invariant(usize),
    /// Of [`System::constraints`].
    Constraint(usize),
    /// Of [`System::action_constraints`].
    ActionConstraint(usize),
    /// Of [`System::assumptions`].
    Assumption(usize),
}

/// One condition on the frames of a query.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Clause {
    /// The frame is an initial state.
    Init {
        /// The frame.
        frame: u32,
    },
    /// Frame `from + 1` is a successor of frame `from`.
    Step {
        /// The source frame.
        from: u32,
        /// The action taken, or any.
        action: Option<usize>,
    },
    /// The predicate is true at the frame.
    Holds {
        /// The predicate.
        predicate: PredicateId,
        /// The frame.
        frame: u32,
    },
    /// The predicate is false at the frame.
    Fails {
        /// The predicate.
        predicate: PredicateId,
        /// The frame.
        frame: u32,
    },
    /// Some fault holds at the frame.
    Faults {
        /// The frame.
        frame: u32,
    },
    /// The frame is inside the layout.
    InLayout {
        /// The frame.
        frame: u32,
    },
    /// The frame is outside the layout.
    LeavesLayout {
        /// The frame.
        frame: u32,
    },
    /// The frame has no successor.
    Deadlocked {
        /// The frame.
        frame: u32,
    },
}

/// A satisfiability question over `frames` states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Query {
    /// Names the query in receipts and messages.
    pub id: String,
    /// The number of states.
    pub frames: u32,
    /// The conditions, all of which must hold.
    pub clauses: Vec<Clause>,
}

/// The answer to one query. Only [`Answer::Unsat`] proves anything.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// A candidate, one state per frame, until replayed.
    Sat(Vec<Vec<Datum>>),
    /// No states satisfy the query.
    Unsat,
    /// The backend could not decide, with its reason.
    Unknown(String),
}

/// A backend that answers bounded queries.
pub trait Unrolling {
    /// Answers `queries` in order, one answer each.
    ///
    /// # Errors
    ///
    /// Any [`Halt`].
    fn discharge(
        &mut self,
        system: &System,
        layout: &Layout,
        queries: &[Query],
    ) -> Result<Vec<Answer>, Halt>;
}
