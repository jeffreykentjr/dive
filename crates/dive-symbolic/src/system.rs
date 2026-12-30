//! The transition form that lowering produces and backends read
//! (ADR 0181 s.2).
//!
//! All nondeterminism is in [`Branch::choices`]; guards and updates read the
//! current state and bound variables only. `generated` is the number of
//! (source state, branch, choice tuple) triples whose guard is true, and for
//! `Init` of (branch, choice tuple) pairs. At a reached state the order is:
//! invariant faults, invariants, action faults, deadlock.
//!
//! Terms carry no sort, and a backend types them as TLC does: comparing values
//! of two different kinds (neither a model value), arithmetic on a
//! non-integer, a Boolean connective on a non-Boolean and applying a
//! non-function are evaluation errors that no [`Fault`] records. A backend
//! that cannot rule them out reports no verdict.

use dive_ir::{ExprId, VarId};

use crate::datum::Datum;
use crate::finding::FaultClass;
use crate::input::Symmetry;
use crate::term::{BindId, TermId, Terms};

/// A state variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarDecl {
    /// The variable.
    pub id: VarId,
    /// Its name.
    pub name: String,
}

/// One nondeterministic choice of a branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Choice {
    /// The variable bound.
    pub bind: BindId,
    /// Its domain, which may read the binds before it.
    pub domain: TermId,
}

/// What a branch does to one state variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Update {
    /// The variable keeps its value.
    Unchanged,
    /// The variable takes the value of the term.
    Assign(TermId),
}

/// A partial operator's failure: a term never changes meaning through a side
/// flag, and in a state where a fault holds the run ends. It is checked for
/// every tuple of the first `after` choices, also when a later domain is
/// empty.
///
/// Under a quantifier, set map or function constructor a fault holds when any
/// element would fail, although TLC may have stopped at an earlier element.
/// Over a short set of integers that TLC enumerates in ascending order, a
/// quantifier's fault holds only where no smaller element decides it. A
/// backend therefore reports a fault that can hold as no verdict, never as
/// TLC's error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fault {
    /// The number of choices bound where it is evaluated; 0 in a predicate.
    pub after: u32,
    /// Holds when the failure happens, path condition included.
    pub when: TermId,
    /// The kind of error.
    pub class: FaultClass,
    /// The failing expression.
    pub at: ExprId,
}

/// One deterministic way to take a step.
///
/// The choice domains are evaluated before the guard, so a domain may have no
/// value where the guard is false; it then has no members.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Branch {
    /// The choices, in order.
    pub choices: Vec<Choice>,
    /// Whether the step is enabled.
    pub guard: TermId,
    /// Exactly one update per variable, in variable order. `Init` branches
    /// assign every variable and read no state.
    pub updates: Vec<Update>,
    /// The failures evaluating the branch can raise.
    pub faults: Vec<Fault>,
}

/// A named action of `Next`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    /// Its name.
    pub name: String,
    /// Its expression.
    pub location: ExprId,
    /// Its branches.
    pub branches: Vec<Branch>,
}

/// A named predicate over states or steps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Predicate {
    /// Its name.
    pub name: String,
    /// The predicate.
    pub holds: TermId,
    /// The failures evaluating it can raise.
    pub faults: Vec<Fault>,
}

/// A lowered safety question.
#[derive(Clone, Debug)]
pub struct System {
    /// The terms every field below refers to.
    pub terms: Terms,
    /// The state variables.
    pub vars: Vec<VarDecl>,
    /// The strings and model values of the terms, in byte order. TLC's order
    /// of names is not modeled; the lowering emits no [`Term::Before`].
    ///
    /// [`Term::Before`]: crate::term::Term::Before
    pub atom_order: Vec<Datum>,
    /// The branches of `Init`.
    pub init: Vec<Branch>,
    /// The actions, in the order dive splits `Next`.
    pub actions: Vec<Action>,
    /// The invariants.
    pub invariants: Vec<Predicate>,
    /// The state constraints.
    pub constraints: Vec<Predicate>,
    /// The action constraints.
    pub action_constraints: Vec<Predicate>,
    /// The `ASSUME`s.
    pub assumptions: Vec<Predicate>,
    /// Whether a state without successors is a violation.
    pub check_deadlock: bool,
    /// The configured `SYMMETRY`.
    pub symmetry: Option<Symmetry>,
}
