//! The hash-consed term arena of the transition form (ADR 0181 s.2).
//!
//! Adding a [`Term`] variant is a change of its own to this file that lands
//! before the feature using it.

use std::collections::HashMap;

use dive_ir::VarId;

use crate::datum::Datum;
use crate::sort::{SortId, Sorts};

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
    /// `a \div b`.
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

/// A term. Every term has a sort, kept by its [`Terms`] arena.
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
    /// `Nat` (added by the spike).
    Naturals,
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

/// A hash-consed arena of terms and their sorts. Equal terms of equal sort
/// have equal ids.
///
/// ```
/// use dive_symbolic::datum::Datum;
/// use dive_symbolic::sort::Sort;
/// use dive_symbolic::term::{Term, Terms};
///
/// let mut terms = Terms::default();
/// let boolean = terms.sorts.intern(Sort::Bool);
/// let truth = terms.intern(Term::Const(Datum::Bool(true)), boolean);
/// assert_eq!(terms.intern(Term::Const(Datum::Bool(true)), boolean), truth);
/// assert_eq!(terms.sort_of(truth), Some(boolean));
/// ```
#[derive(Clone, Debug, Default)]
pub struct Terms {
    /// The sorts the terms refer to.
    pub sorts: Sorts,
    terms: Vec<(Term, SortId)>,
    ids: HashMap<(Term, SortId), TermId>,
}

impl Terms {
    /// The id of `term` with `sort`, added when new.
    pub fn intern(&mut self, term: Term, sort: SortId) -> TermId {
        let key = (term, sort);
        if let Some(id) = self.ids.get(&key) {
            return *id;
        }
        let id = TermId(u32::try_from(self.terms.len()).unwrap_or(u32::MAX));
        self.terms.push(key.clone());
        self.ids.insert(key, id);
        id
    }

    /// The term of `id`, when this arena holds it.
    #[must_use]
    pub fn get(&self, id: TermId) -> Option<&Term> {
        self.entry(id).map(|(term, _)| term)
    }

    /// The sort of `id`, when this arena holds it.
    #[must_use]
    pub fn sort_of(&self, id: TermId) -> Option<SortId> {
        self.entry(id).map(|(_, sort)| *sort)
    }

    fn entry(&self, id: TermId) -> Option<&(Term, SortId)> {
        self.terms.get(usize::try_from(id.0).ok()?)
    }
}

#[cfg(test)]
mod tests {
    use super::{Term, Terms};
    use crate::datum::Datum;
    use crate::sort::Sort;

    #[test]
    fn equal_terms_share_an_id() {
        let mut terms = Terms::default();
        let int = terms.sorts.intern(Sort::Int);
        let boolean = terms.sorts.intern(Sort::Bool);
        let one = terms.intern(Term::Const(Datum::Int(1.into())), int);
        let two = terms.intern(Term::Const(Datum::Int(2.into())), int);
        assert_ne!(one, two);
        let same = terms.intern(Term::Eq(one, two), boolean);
        assert_eq!(terms.intern(Term::Eq(one, two), boolean), same);
        assert_eq!(terms.get(same), Some(&Term::Eq(one, two)));
        assert_eq!(terms.sort_of(same), Some(boolean));
    }

    #[test]
    fn the_sort_is_part_of_the_term() {
        let mut terms = Terms::default();
        let int = terms.sorts.intern(Sort::Int);
        let text = terms.sorts.intern(Sort::Str);
        let ints = terms.sorts.intern(Sort::Set(int));
        let texts = terms.sorts.intern(Sort::Set(text));
        let empty = Term::Const(Datum::set(Vec::new()));
        assert_ne!(
            terms.intern(empty.clone(), ints),
            terms.intern(empty, texts)
        );
    }
}
