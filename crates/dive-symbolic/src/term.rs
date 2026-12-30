//! The hash-consed term arena of the transition form (ADR 0181 s.2).
//!
//! Adding a [`Term`] variant is a change of its own to this file that lands
//! before the feature using it.

use std::collections::HashMap;

use dive_ir::VarId;

use crate::datum::Datum;
/// A term of one [`Terms`] arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TermId(pub u32);

/// A variable bound by a choice, quantifier or comprehension.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BindId(pub u32);

/// Which state a read is from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Frame {
    /// The source state.
    Current,
    /// The successor; only action predicates read it.
    Next,
}

/// An integer operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArithOp {
    /// `a + b`.
    Add,
    /// `a - b`.
    Sub,
    /// `-a`.
    Neg,
    /// `a * b`.
    Mul,
    /// `a \div b`, rounded down, also for a negative `b`.
    Div,
    /// `a % b`.
    Mod,
    /// `a ^ b`.
    Pow,
}

/// An integer comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    /// `<`.
    Lt,
    /// `=<`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

/// A binary set operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SetOp {
    /// `\cup`.
    Union,
    /// `\cap`.
    Intersect,
    /// `\`.
    Difference,
}

/// A sequence operation; the operands follow TLA+ argument order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SeqOp {
    /// `Len(s)`.
    Len,
    /// `Head(s)`.
    Head,
    /// `Tail(s)`.
    Tail,
    /// `Append(s, e)`.
    Append,
    /// `s \o t`.
    Concat,
    /// `SubSeq(s, m, n)`.
    SubSeq,
    /// `SelectSeq(s, test)`, the test as a [`Term::Lambda`].
    SelectSeq,
}

/// `\E` or `\A`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QuantKind {
    /// `\E`.
    Exists,
    /// `\A`.
    Forall,
}

/// A set with no finite enumeration; it is read by membership.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Infinite {
    /// `Nat`.
    Nat,
    /// `Int`.
    Int,
    /// `STRING`.
    Str,
    /// `Seq(s)`.
    Seq(TermId),
}

/// A term. It carries no sort.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    /// A constant value.
    Const(Datum),
    /// A state variable.
    Read {
        /// The variable.
        var: VarId,
        /// Which state.
        frame: Frame,
    },
    /// A bound variable.
    Bound(BindId),
    /// Negation.
    Not(TermId),
    /// Conjunction.
    And(Vec<TermId>),
    /// Disjunction.
    Or(Vec<TermId>),
    /// `IF`: condition, then, else.
    Ite(TermId, TermId, TermId),
    /// Equality.
    Eq(TermId, TermId),
    /// Integer arithmetic.
    Arith(ArithOp, Vec<TermId>),
    /// Integer comparison.
    Compare(CmpOp, TermId, TermId),
    /// Whether the first value precedes the second in the order `dive check`
    /// sorts a set, which is `dive-value`'s total order and not
    /// [`Datum`]'s `Ord`: model values, Booleans, integers, strings, finite
    /// sets (by size, then members), then functions, tuples and records (by
    /// domain size, domain, values). Names follow [`System::atom_order`].
    ///
    /// [`System::atom_order`]: crate::system::System::atom_order
    Before(TermId, TermId),
    /// Whether both values are integers and the first is smaller. It is false
    /// for values of any other kind, where [`Term::Compare`] is an error.
    SmallerInteger(TermId, TermId),
    /// `Nat`, `Int`, `STRING` or `Seq(s)`; a finite backend refuses to
    /// enumerate one.
    Infinite(Infinite),
    /// A tuple.
    Tuple(Vec<TermId>),
    /// A record.
    Record(Vec<(String, TermId)>),
    /// A record field.
    Field(TermId, String),
    /// `[x \in domain |-> body]`.
    Lambda {
        /// The argument.
        bind: BindId,
        /// The domain.
        domain: TermId,
        /// The value at `bind`.
        body: TermId,
    },
    /// `f[x]`.
    Apply(TermId, TermId),
    /// `[f EXCEPT ![x] = v]`: function, argument, value.
    Except(TermId, TermId, TermId),
    /// `DOMAIN f`.
    Domain(TermId),
    /// A set of `(guard, element)` pairs: each element is in when its guard
    /// holds.
    Enumerate(Vec<(TermId, TermId)>),
    /// `a..b`.
    Interval(TermId, TermId),
    /// `SUBSET s`.
    PowerSet(TermId),
    /// `[s -> t]`.
    FunctionSet(TermId, TermId),
    /// `{x \in domain : keep}`.
    Filter {
        /// The member.
        bind: BindId,
        /// The set filtered.
        domain: TermId,
        /// The test.
        keep: TermId,
    },
    /// `{body : x \in s, y \in t}`.
    Map {
        /// The bound variables and their domains.
        binds: Vec<(BindId, TermId)>,
        /// The member for one choice of them.
        body: TermId,
    },
    /// A record set or Cartesian product. Enumeration is the same as for
    /// a map, but membership checks the argument even for an empty product.
    Product {
        /// The component variables and their domains.
        binds: Vec<(BindId, TermId)>,
        /// The record or tuple of bound components.
        body: TermId,
    },
    /// A binary set operation.
    SetOp(SetOp, TermId, TermId),
    /// `UNION s`.
    BigUnion(TermId),
    /// `x \in s`.
    Member(TermId, TermId),
    /// `s \subseteq t`.
    Subset(TermId, TermId),
    /// `Cardinality(s)`.
    Cardinality(TermId),
    /// A sequence operation.
    Seq(SeqOp, Vec<TermId>),
    /// `\E` or `\A` over one domain.
    Quant {
        /// Which quantifier.
        kind: QuantKind,
        /// The bound variable.
        bind: BindId,
        /// The domain.
        domain: TermId,
        /// The predicate.
        body: TermId,
    },
    /// `CHOOSE bind \in domain : body`.
    Choose {
        /// The bound variable.
        bind: BindId,
        /// The domain.
        domain: TermId,
        /// The predicate.
        body: TermId,
    },
    /// A fold of `step` over a set or sequence.
    Fold {
        /// The collection.
        over: TermId,
        /// The initial accumulator.
        start: TermId,
        /// The accumulator's variable in `step`.
        acc: BindId,
        /// The element's variable in `step`.
        item: BindId,
        /// The next accumulator.
        step: TermId,
    },
}

/// A hash-consed arena of terms: equal terms have equal ids.
///
/// ```
/// use dive_symbolic::datum::Datum;
/// use dive_symbolic::term::{Term, Terms};
///
/// let mut terms = Terms::default();
/// let truth = terms.intern(Term::Const(Datum::Bool(true)));
/// assert_eq!(terms.intern(Term::Const(Datum::Bool(true))), truth);
/// assert_eq!(terms.get(truth), Some(&Term::Const(Datum::Bool(true))));
/// ```
#[derive(Clone, Debug, Default)]
pub struct Terms {
    entries: Vec<Term>,
    ids: HashMap<Term, TermId>,
}

impl Terms {
    /// The id of `term`, added when new.
    pub fn intern(&mut self, term: Term) -> TermId {
        if let Some(id) = self.ids.get(&term) {
            return *id;
        }
        let id = TermId(u32::try_from(self.entries.len()).unwrap_or(u32::MAX));
        self.entries.push(term.clone());
        self.ids.insert(term, id);
        id
    }

    /// Whether TLC is known to enumerate the integers of `set` in ascending
    /// order. It does for a written set, an interval, and what it computes
    /// from those at once. A constant or a state variable may hold a set that
    /// TLC enumerates in another order, such as a `UNION`.
    #[must_use]
    pub fn ascending(&self, set: TermId) -> bool {
        match self.get(set) {
            Some(Term::Enumerate(_) | Term::Interval(..)) => true,
            Some(Term::Filter { domain, .. }) => self.ascending(*domain),
            Some(Term::SetOp(_, a, b)) => self.ascending(*a) && self.ascending(*b),
            _ => false,
        }
    }

    /// The term of `id`, when this arena holds it.
    #[must_use]
    pub fn get(&self, id: TermId) -> Option<&Term> {
        self.entries.get(usize::try_from(id.0).ok()?)
    }
}

#[cfg(test)]
mod tests {
    use super::{Term, Terms};
    use crate::datum::Datum;

    #[test]
    fn equal_terms_share_an_id() {
        let mut terms = Terms::default();
        let one = terms.intern(Term::Const(Datum::Int(1.into())));
        let two = terms.intern(Term::Const(Datum::Int(2.into())));
        assert_ne!(one, two);
        let same = terms.intern(Term::Eq(one, two));
        assert_eq!(terms.intern(Term::Eq(one, two)), same);
        assert_eq!(terms.get(same), Some(&Term::Eq(one, two)));
    }
}
