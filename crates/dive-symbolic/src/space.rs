//! The fixpoint interface of a backend: reachability, action properties, fair
//! cycles, bad prefixes and bounded layers (ADR 0181 s.5). Search, temporal
//! and witness code is written against [`StateSpace`] alone.

use dive_ir::ExprId;

use crate::datum::Datum;
use crate::error::StopReason;
use crate::finding::{FaultClass, Unsupported};
use crate::model::Counts;
use crate::sort::Escape;

/// The name and place of an action.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionLabel {
    /// Its name.
    pub name: String,
    /// Its expression.
    pub location: ExprId,
}

/// A fault that some state or step reached.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaultHit {
    /// The kind of error.
    pub class: FaultClass,
    /// The failing expression.
    pub at: ExprId,
}

/// Why a backend operation gave no result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Halt {
    /// Values escaped the layout.
    Grow(Vec<Escape>),
    /// A model error.
    Fault(FaultHit),
    /// The backend lacks a feature.
    Unsupported(Unsupported),
    /// A budget was reached or the run was canceled.
    Stopped(StopReason),
    /// An internal invariant did not hold. This is a bug in dive.
    Bug(String),
}

/// Sets of states and of steps, and the images between them. Actions are
/// numbered as in [`StateSpace::actions`].
pub trait StateSpace {
    /// A set of states.
    type Set: Clone + PartialEq;
    /// A predicate over (current, next) pairs.
    type Edges: Clone;
    /// A lowered predicate, or a Core expression with its scope.
    type Atom;

    /// The initial states.
    ///
    /// # Errors
    ///
    /// Any [`Halt`], here and in every method that returns one.
    fn initial(&mut self) -> Result<Self::Set, Halt>;

    /// The actions.
    fn actions(&self) -> &[ActionLabel];

    /// The steps of one action, constraints applied.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn steps(&mut self, action: usize) -> Result<Self::Edges, Halt>;

    /// The stuttering steps.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn stutter(&mut self) -> Result<Self::Edges, Halt>;

    /// The successors of `from` along `along`.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn post(&mut self, from: &Self::Set, along: &Self::Edges) -> Result<Self::Set, Halt>;

    /// The predecessors of `to` along `along`; exact for reached states.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn pre(&mut self, to: &Self::Set, along: &Self::Edges) -> Result<Self::Set, Halt>;

    /// The states where a state atom holds.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn state_atom(&mut self, atom: &Self::Atom) -> Result<Self::Set, Halt>;

    /// The steps where an action atom holds.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn action_atom(&mut self, atom: &Self::Atom) -> Result<Self::Edges, Halt>;

    /// The union of two sets of states.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn union(&mut self, left: &Self::Set, right: &Self::Set) -> Result<Self::Set, Halt>;

    /// The intersection of two sets of states.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn intersection(&mut self, left: &Self::Set, right: &Self::Set) -> Result<Self::Set, Halt>;

    /// The states of `left` that are not in `right`.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn difference(&mut self, left: &Self::Set, right: &Self::Set) -> Result<Self::Set, Halt>;

    /// Whether the set has no states.
    fn is_empty(&self, set: &Self::Set) -> bool;

    /// The union of two sets of steps.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn edges_union(
        &mut self,
        left: &Self::Edges,
        right: &Self::Edges,
    ) -> Result<Self::Edges, Halt>;

    /// The intersection of two sets of steps.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn edges_intersection(
        &mut self,
        left: &Self::Edges,
        right: &Self::Edges,
    ) -> Result<Self::Edges, Halt>;

    /// The steps of `left` that are not in `right`.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn edges_difference(
        &mut self,
        left: &Self::Edges,
        right: &Self::Edges,
    ) -> Result<Self::Edges, Halt>;

    /// Whether there are no steps.
    fn edges_is_empty(&self, edges: &Self::Edges) -> bool;

    /// The states some step of `edges` starts from.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn sources(&mut self, edges: &Self::Edges) -> Result<Self::Set, Halt>;

    /// One state of a non-empty set, one value per variable.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn pick(&mut self, set: &Self::Set) -> Result<Vec<Datum>, Halt>;

    /// The exact counts of a set.
    ///
    /// # Errors
    ///
    /// See [`Halt`].
    fn count(&mut self, set: &Self::Set) -> Result<Counts, Halt>;
}
