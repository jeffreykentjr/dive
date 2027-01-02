//! The values an expression denotes over the finite layout.
//!
//! A Boolean expression is a diagram. A scalar is an [`Atom`]: each
//! alternative with the condition under which it is the value. A set is
//! [`Members`]: each candidate with the condition under which it belongs. A
//! function is a map from ground indices to values. [`FunctionSpace`] and
//! [`PowerSet`] only bound a layout or a membership test.
//!
//! The data types are fixed here because the [`Dialect`](crate::dialect)
//! hooks and the evaluator dispatch name them. Compound values are shared by
//! reference: the Python engine skips an assignment when the assigned value
//! *is* the current-state value, and `Rc::ptr_eq` keeps that test. The
//! operations on values are in [`ops`](crate::ops). Ported from
//! `scripts/symbolic/engine.py` (`Atom`, `Enumeration`, `Members`,
//! `Function`, `FunctionSpace`, `PowerSet`).

use std::rc::Rc;

use num_bigint::BigInt;

use crate::bdd::Bdd;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;

/// What is known about the raw enumeration of a set that `Init` membership
/// walks, independently of its characteristic function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum Enumeration {
    /// The enumeration may repeat a member.
    #[default]
    Unproved,
    /// The enumeration yields each member once.
    Unique,
    /// A literal or an interval: normalized, and it also takes eager set
    /// operations with other reducible sets.
    Reducible,
}

/// A scalar: each alternative with the condition under which it is the value.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Atom(pub OrderedMap<Key, Bdd>);

/// A finite set: each candidate member with the condition under which it
/// belongs. Equality compares the candidates and their conditions only, as
/// the Python `dict` subclass does.
#[derive(Clone, Debug, Default)]
pub struct Members {
    /// The candidates in insertion order.
    pub items: OrderedMap<Key, Bdd>,
    /// What is known about the set's raw enumeration.
    pub enumeration: Enumeration,
    /// In the TLC profile, where membership requires a tuple because the
    /// set came from a Cartesian product. Independent of its enumeration.
    pub tuple_required: Option<Bdd>,
    /// In the TLC profile, the products and record sets without a member
    /// that the set can be, each with the condition under which it is that
    /// one. TLC still compares a candidate with their factors.
    pub empty_products: Vec<(Bdd, EmptyProduct)>,
}

/// The factors of a product or record set without a member.
#[derive(Clone, Debug)]
pub struct EmptyProduct {
    /// The field of each factor of a record set, in the factors' order.
    pub fields: Option<Rc<[String]>>,
    /// The factors, from the left.
    pub factors: Rc<[Rc<Members>]>,
}

impl Members {
    /// A set with a certified enumeration.
    ///
    /// A set built from another one starts over as
    /// [`Enumeration::Unproved`] (use `collect` or [`Members::default`]): the
    /// Python constructor does not copy the attribute, and only the
    /// evaluator arms that prove an enumeration set it again.
    ///
    /// ```
    /// use dive_symbolic::value::{Enumeration, Members};
    ///
    /// let literal = Members::new([], Enumeration::Reducible);
    /// let rebuilt: Members = literal.items.clone().into_iter().collect();
    /// assert_eq!(literal, rebuilt);
    /// assert_eq!(rebuilt.enumeration, Enumeration::Unproved);
    /// ```
    pub fn new(items: impl IntoIterator<Item = (Key, Bdd)>, enumeration: Enumeration) -> Self {
        Self {
            items: items.into_iter().collect(),
            enumeration,
            tuple_required: None,
            empty_products: Vec::new(),
        }
    }
}

impl FromIterator<(Key, Bdd)> for Members {
    fn from_iter<I: IntoIterator<Item = (Key, Bdd)>>(items: I) -> Self {
        Self::new(items, Enumeration::Unproved)
    }
}

impl FromIterator<(Key, Bdd)> for Atom {
    fn from_iter<I: IntoIterator<Item = (Key, Bdd)>>(items: I) -> Self {
        Self(items.into_iter().collect())
    }
}

impl FromIterator<(Key, Value)> for Function {
    fn from_iter<I: IntoIterator<Item = (Key, Value)>>(items: I) -> Self {
        Self(items.into_iter().collect())
    }
}

impl PartialEq for Members {
    fn eq(&self, other: &Self) -> bool {
        self.items == other.items
    }
}

impl Eq for Members {}

/// A function with a ground domain.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Function(pub OrderedMap<Key, Value>);

/// A finite function with an integer domain that depends on the state.
/// Each key maps to its presence condition and the result when present.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SparseFunction(pub OrderedMap<Key, (Bdd, Value)>);

/// An inferred map layout. Each integer key has its own finite
/// alphabet, with absence implicit in addition to those results.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SparseSpace(pub OrderedMap<Key, Vec<Key>>);

/// `[domain -> codomain]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionSpace {
    /// The domain.
    pub domain: Value,
    /// The codomain.
    pub codomain: Value,
}

/// A function in a set whose functions are listed one by one, because they
/// have no [`Key`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ListedFunction {
    /// Its domain and its results, both in the order of `CHOOSE`. Two
    /// functions compare as these do.
    pub order: Key,
    /// The function.
    pub value: Value,
    /// Where it is a member.
    pub when: Bdd,
}

/// `SUBSET domain`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PowerSet {
    /// The set whose subsets these are.
    pub domain: Value,
}

/// A sequence read from a structural layout ([`SeqSpace`]): its length, and
/// the value at each position, which holds where the length reaches it.
/// Every position up to the longest length has a value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sequence {
    /// The length, an integer scalar.
    pub len: Atom,
    /// Position values in order. Stored positions are scalars.
    /// Temporary tuples can also keep finite sets for indexed reads.
    pub slots: Vec<Value>,
}

/// The layout of a sequence field of an inferred layout: lengths up to
/// `capacity`, each position over `element`. A position past the length
/// holds the first element alternative, so each sequence has one encoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeqSpace {
    /// The longest length.
    pub capacity: usize,
    /// The scalar alternatives of a position.
    pub element: Value,
}
/// `[f : S, ...]` whose field sets are not all sets of scalars: some field
/// ranges over functions, sets or such records. Its members are records
/// whose fields are not all scalars, each the function on its field names
/// ([`Key::Str`] keys in field-name order). The fields are in that order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordSpace(pub Vec<(Key, Value)>);

/// A projected integer counter's assignment in a property proof: a constant,
/// or an increment of the counter's own value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IntegerUpdate {
    /// Whether `value` is added to the current value.
    pub relative: bool,
    /// The constant or the increment.
    pub value: BigInt,
}

/// The value of an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// A Boolean expression.
    Bool(Bdd),
    /// A scalar.
    Atom(Rc<Atom>),
    /// A finite set.
    Members(Rc<Members>),
    /// A function.
    Function(Rc<Function>),
    /// A function whose integer keys can be absent.
    Sparse(Rc<SparseFunction>),
    /// The layout of a map with optional entries.
    SparseSpace(Rc<SparseSpace>),
    /// A set of functions.
    FunctionSpace(Rc<FunctionSpace>),
    /// Some of a set's functions, each once.
    Functions(Rc<[ListedFunction]>),
    /// A powerset.
    PowerSet(Rc<PowerSet>),
    /// A set of records whose fields are not all scalars.
    RecordSpace(Rc<RecordSpace>),
    /// A projected counter's assignment (property proof only).
    IntegerUpdate(IntegerUpdate),
    /// A sequence read from a structural layout.
    Sequence(Rc<Sequence>),
    /// The layout of a structural sequence field.
    SeqSpace(Rc<SeqSpace>),
}

impl From<Sequence> for Value {
    fn from(sequence: Sequence) -> Self {
        Self::Sequence(Rc::new(sequence))
    }
}

impl From<Atom> for Value {
    fn from(atom: Atom) -> Self {
        Self::Atom(Rc::new(atom))
    }
}

impl From<Members> for Value {
    fn from(members: Members) -> Self {
        Self::Members(Rc::new(members))
    }
}

impl From<Function> for Value {
    fn from(function: Function) -> Self {
        Self::Function(Rc::new(function))
    }
}

impl From<Bdd> for Value {
    fn from(function: Bdd) -> Self {
        Self::Bool(function)
    }
}

impl Value {
    /// `[domain -> codomain]`.
    #[must_use]
    pub fn function_space(domain: Self, codomain: Self) -> Self {
        Self::FunctionSpace(Rc::new(FunctionSpace { domain, codomain }))
    }

    /// `SUBSET domain`.
    #[must_use]
    pub fn powerset(domain: Self) -> Self {
        Self::PowerSet(Rc::new(PowerSet { domain }))
    }

    /// The layout of sequences up to `capacity` long over `element`.
    #[must_use]
    pub fn seq_space(capacity: usize, element: Self) -> Self {
        Self::SeqSpace(Rc::new(SeqSpace { capacity, element }))
    }

    /// Whether both are values of one kind: Python's `type(a) is type(b)`.
    ///
    /// ```
    /// use dive_symbolic::value::{Atom, Members, Value};
    ///
    /// let atom = Value::from(Atom::default());
    /// assert!(atom.same_kind(&Value::from(Atom::default())));
    /// assert!(!atom.same_kind(&Value::from(Members::default())));
    /// ```
    #[must_use]
    pub fn same_kind(&self, other: &Self) -> bool {
        std::mem::discriminant(self) == std::mem::discriminant(other)
    }

    /// Whether both are the same object: Python's `is`. Booleans compare by
    /// function, because a diagram handle is its identity.
    ///
    /// ```
    /// use std::rc::Rc;
    /// use dive_symbolic::value::{Atom, Value};
    ///
    /// let atom = Rc::new(Atom::default());
    /// let value = Value::Atom(Rc::clone(&atom));
    /// assert!(value.is(&Value::Atom(atom)));
    /// assert!(!value.is(&Value::Atom(Rc::new(Atom::default()))));
    /// ```
    #[must_use]
    pub fn is(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool(left), Self::Bool(right)) => left == right,
            (Self::Atom(left), Self::Atom(right)) => Rc::ptr_eq(left, right),
            (Self::Members(left), Self::Members(right)) => Rc::ptr_eq(left, right),
            (Self::SparseSpace(left), Self::SparseSpace(right)) => Rc::ptr_eq(left, right),
            (Self::Sparse(left), Self::Sparse(right)) => Rc::ptr_eq(left, right),
            (Self::Function(left), Self::Function(right)) => Rc::ptr_eq(left, right),
            (Self::FunctionSpace(left), Self::FunctionSpace(right)) => Rc::ptr_eq(left, right),
            (Self::Functions(left), Self::Functions(right)) => Rc::ptr_eq(left, right),
            (Self::PowerSet(left), Self::PowerSet(right)) => Rc::ptr_eq(left, right),
            (Self::Sequence(left), Self::Sequence(right)) => Rc::ptr_eq(left, right),
            (Self::SeqSpace(left), Self::SeqSpace(right)) => Rc::ptr_eq(left, right),
            (Self::RecordSpace(left), Self::RecordSpace(right)) => Rc::ptr_eq(left, right),
            _ => false,
        }
    }
}
