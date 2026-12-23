//! Sorts, universes and layouts (ADR 0181 s.1).
//!
//! A sort says what shape a value has. A universe says which values are
//! possible, and belongs to the layout, not to the sort.

use std::collections::HashMap;

use dive_ir::VarId;
use num_bigint::BigInt;

use crate::datum::Datum;
use crate::ordered::OrderedMap;
use crate::term::{BindId, TermId};

/// A sort of one [`Sorts`] table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SortId(pub u32);

/// The shape of a value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    /// Booleans.
    Bool,
    /// Integers.
    Int,
    /// Strings.
    Str,
    /// Model values.
    Model,
    /// Tuples, by component.
    Tuple(Vec<SortId>),
    /// Records, by field name.
    Record(Vec<(String, SortId)>),
    /// Functions, whose domain may vary.
    Function {
        /// The sort of the arguments.
        key: SortId,
        /// The sort of the values.
        value: SortId,
    },
    /// Sets of one member sort.
    Set(SortId),
    /// Sequences of one element sort.
    Seq(SortId),
    /// One variable that holds several kinds.
    Union(Vec<SortId>),
}

/// A hash-consed table of sorts: equal sorts have equal ids.
///
/// ```
/// use dive_symbolic::sort::{Sort, Sorts};
///
/// let mut sorts = Sorts::default();
/// let int = sorts.intern(Sort::Int);
/// assert_eq!(sorts.intern(Sort::Int), int);
/// assert_eq!(sorts.get(int), Some(&Sort::Int));
/// ```
#[derive(Clone, Debug, Default)]
pub struct Sorts {
    sorts: Vec<Sort>,
    ids: HashMap<Sort, SortId>,
}

impl Sorts {
    /// The id of `sort`, added when new.
    pub fn intern(&mut self, sort: Sort) -> SortId {
        if let Some(id) = self.ids.get(&sort) {
            return *id;
        }
        let id = SortId(u32::try_from(self.sorts.len()).unwrap_or(u32::MAX));
        self.sorts.push(sort.clone());
        self.ids.insert(sort, id);
        id
    }

    /// The sort of `id`, when this table holds it.
    #[must_use]
    pub fn get(&self, id: SortId) -> Option<&Sort> {
        self.sorts.get(usize::try_from(id.0).ok()?)
    }
}

/// The sorts of one system's terms, binds and variables, filled by a later
/// analysis. Evaluating a term over values does not need it.
#[derive(Clone, Debug, Default)]
pub struct Sorting {
    /// The sorts referred to.
    pub sorts: Sorts,
    /// The sort of each term.
    pub terms: HashMap<TermId, SortId>,
    /// The sort of each bound variable.
    pub binds: HashMap<BindId, SortId>,
    /// The sort of each state variable.
    pub vars: HashMap<VarId, SortId>,
}

/// One step from a value into a part of it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PathStep {
    /// A record field.
    Field(String),
    /// The value of a function at one argument.
    At(Datum),
    /// The members of a set.
    Element,
    /// A position of a tuple or sequence.
    Position(usize),
}

/// A position inside the state: a variable and a path into its value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    /// The state variable.
    pub var: VarId,
    /// The path into its value.
    pub path: Vec<PathStep>,
}

/// The values possible at a [`Place`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Universe {
    /// A finite list, in [`Datum`] order.
    Values(Vec<Datum>),
    /// The integers from `low` to `high`, both included.
    Interval {
        /// The least value.
        low: BigInt,
        /// The greatest value.
        high: BigInt,
    },
    /// Sequences of at most `max` elements.
    Length {
        /// The greatest length.
        max: usize,
    },
    /// No bound; only the SMT backend accepts it.
    Unbounded,
}

/// Where a layout's universes came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayoutSource {
    /// Read from the named type invariant.
    TypeInvariant(String),
    /// Inferred from the specification.
    Inferred,
    /// Grown from escapes.
    Grown {
        /// The number of growth rounds.
        rounds: u32,
    },
}

/// The universe of every place of the state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The universes, by place.
    pub universes: OrderedMap<Place, Universe>,
    /// Where they came from.
    pub source: LayoutSource,
}

/// Values a backend met outside the universe of a place. Only the layout
/// service decides whether to grow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Escape {
    /// The place.
    pub place: Place,
    /// The values missing from its universe.
    pub values: Vec<Datum>,
}

#[cfg(test)]
mod tests {
    use super::{Sort, Sorts};

    #[test]
    fn equal_sorts_share_an_id() {
        let mut sorts = Sorts::default();
        let int = sorts.intern(Sort::Int);
        let set = sorts.intern(Sort::Set(int));
        assert_ne!(int, set);
        assert_eq!(sorts.intern(Sort::Set(int)), set);
        assert_eq!(sorts.get(set), Some(&Sort::Set(int)));
    }
}
