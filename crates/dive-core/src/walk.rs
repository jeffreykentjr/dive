//! What a walk over sets already found, by handle.
//!
//! A set built from shared parts, as `v \X v` is, has far more paths than
//! parts: a walk that reads each path to a part takes 2^n steps, and one that
//! builds something for each takes 2^n memory. So a walk past its first
//! [`Walks::PLAIN`] parts keeps what it finds and reads each part once. The
//! answers live as long as the outermost walk.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use num_bigint::BigInt;

use crate::compare::Shape;
use crate::handle::Handle;

/// What a walk asks about a part.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Question {
    /// [`crate::heap::Heap::is_finite`].
    Finite,
    /// `Heap::product_empty`.
    AxisEmpty,
    /// `Heap::listed_size`.
    Listed,
    /// `Heap::materialize`.
    Built,
    /// `compare::materialized_in`, with sets left as written or without.
    Materialized(bool),
    /// `compare::shape`.
    Shape,
    /// `compare::set_shape`.
    SetShape,
    /// `mixed::plain_set`.
    Plain,
    /// `Machine::member_set_empty`.
    MemberEmpty,
    /// `Machine::factor_finiteness`.
    FactorFinite,
    /// `Machine::finite_factor`.
    Admitted,
    /// `Machine::finite_empty`.
    Empty,
    /// `Machine::finite_size`.
    Size,
    /// `Machine::exact_composite_size`.
    ExactSize,
    /// `Machine::exact_empty`.
    ExactEmpty,
}

/// An answer that holds wherever in the walk the part is met.
#[derive(Clone, Debug)]
pub(crate) enum Answer {
    Yes(bool),
    Size(u128),
    Exact(BigInt),
    Set(Handle),
    Shape(Arc<Shape>),
}

/// A result whose definite answers a walk keeps. An error, or an answer that
/// is not known, may depend on the depth it was asked at.
pub(crate) trait Kept: Sized {
    fn answer(&self) -> Option<Answer>;
    fn of(answer: Answer) -> Option<Self>;
}

impl Kept for bool {
    fn answer(&self) -> Option<Answer> {
        Some(Answer::Yes(*self))
    }
    fn of(answer: Answer) -> Option<Self> {
        matches!(answer, Answer::Yes(_)).then_some(matches!(answer, Answer::Yes(true)))
    }
}

impl Kept for u64 {
    fn answer(&self) -> Option<Answer> {
        Some(Answer::Size((*self).into()))
    }
    fn of(answer: Answer) -> Option<Self> {
        match answer {
            Answer::Size(n) => n.try_into().ok(),
            _ => None,
        }
    }
}

impl Kept for u128 {
    fn answer(&self) -> Option<Answer> {
        Some(Answer::Size(*self))
    }
    fn of(answer: Answer) -> Option<Self> {
        match answer {
            Answer::Size(n) => Some(n),
            _ => None,
        }
    }
}

impl Kept for BigInt {
    fn answer(&self) -> Option<Answer> {
        Some(Answer::Exact(self.clone()))
    }
    fn of(answer: Answer) -> Option<Self> {
        match answer {
            Answer::Exact(n) => Some(n),
            _ => None,
        }
    }
}

impl Kept for Handle {
    fn answer(&self) -> Option<Answer> {
        Some(Answer::Set(*self))
    }
    fn of(answer: Answer) -> Option<Self> {
        match answer {
            Answer::Set(h) => Some(h),
            _ => None,
        }
    }
}

impl Kept for Arc<Shape> {
    fn answer(&self) -> Option<Answer> {
        Some(Answer::Shape(Self::clone(self)))
    }
    fn of(answer: Answer) -> Option<Self> {
        match answer {
            Answer::Shape(shape) => Some(shape),
            _ => None,
        }
    }
}

impl<T: Kept> Kept for Option<T> {
    fn answer(&self) -> Option<Answer> {
        self.as_ref().and_then(Kept::answer)
    }
    fn of(answer: Answer) -> Option<Self> {
        T::of(answer).map(Some)
    }
}

/// The walks of one heap that are under way.
#[derive(Debug, Default)]
pub(crate) struct Walks {
    open: Cell<u32>,
    entered: Cell<u32>,
    found: RefCell<HashMap<(Question, Handle), Answer>>,
    /// Whether the first is a member of the second.
    members: RefCell<HashMap<(Handle, Handle), bool>>,
}

impl Walks {
    const PLAIN: u32 = 64;
    /// As [`Walks::PLAIN`] for the shapes of values. Ones that are kept are
    /// not extended in place, which a set of many like values wants.
    const PLAIN_SHAPES: u32 = 1 << 12;

    fn keeps(&self, question: Question) -> bool {
        let plain = match question {
            Question::Shape | Question::SetShape => Self::PLAIN_SHAPES,
            _ => Self::PLAIN,
        };
        self.entered.get() > plain
    }

    /// What the walk found about `h`; `None` opens the question, which
    /// [`Walks::leave`] closes.
    pub(crate) fn enter<T: Kept>(&self, question: Question, h: Handle) -> Option<T> {
        if self.keeps(question)
            && let Some(answer) = self.found.borrow().get(&(question, h)).cloned()
        {
            return T::of(answer);
        }
        self.entered.set(self.entered.get().saturating_add(1));
        self.open.set(self.open.get() + 1);
        None
    }

    pub(crate) fn leave<T: Kept>(&self, question: Question, h: Handle, found: Option<&T>) {
        if self.open.get() > 1
            && self.keeps(question)
            && let Some(answer) = found.and_then(Kept::answer)
        {
            self.found.borrow_mut().insert((question, h), answer);
        }
        self.close();
    }

    /// [`Walks::enter`] for whether `x` is a member of `set`, which
    /// [`Walks::leave_pair`] closes.
    pub(crate) fn enter_pair(&self, x: Handle, set: Handle) -> Option<bool> {
        if self.entered.get() > Self::PLAIN
            && let Some(&found) = self.members.borrow().get(&(x, set))
        {
            return Some(found);
        }
        self.entered.set(self.entered.get().saturating_add(1));
        self.open.set(self.open.get() + 1);
        None
    }

    pub(crate) fn leave_pair(&self, x: Handle, set: Handle, found: Option<&bool>) {
        if self.open.get() > 1
            && self.entered.get() > Self::PLAIN
            && let Some(&found) = found
        {
            self.members.borrow_mut().insert((x, set), found);
        }
        self.close();
    }

    fn close(&self) {
        let open = self.open.get().saturating_sub(1);
        self.open.set(open);
        if open == 0 && self.entered.replace(0) > Self::PLAIN {
            self.found.take();
            self.members.take();
        }
    }

    /// Runs `walk`, whose parts are walks of their own, as one.
    pub(crate) fn whole<T>(&self, walk: impl FnOnce() -> T) -> T {
        self.open.set(self.open.get() + 1);
        let found = walk();
        self.close();
        found
    }

    /// Keeps every answer from here on: the walk has read much without asking.
    pub(crate) fn keep_all(&self) {
        let least = Self::PLAIN_SHAPES + 1;
        self.entered.set(self.entered.get().max(least));
    }

    /// Ends the walks that a stop unwound.
    pub(crate) fn cut(&self) {
        self.open.set(0);
        self.entered.set(0);
        self.found.take();
        self.members.take();
    }

    /// Forgets the sets built so far: their memory is freed.
    pub(crate) fn forget_sets(&self) {
        if self.entered.get() > Self::PLAIN {
            self.found
                .borrow_mut()
                .retain(|_, answer| !matches!(answer, Answer::Set(_)));
        }
    }
}

/// What one walk made of the parts it met, by handle. It keeps nothing for its
/// first [`Walks::PLAIN`] parts, so that a small value does not pay for it.
pub(crate) struct Memo<T> {
    read: u32,
    found: HashMap<Handle, T>,
}

impl<T> Default for Memo<T> {
    fn default() -> Self {
        Self {
            read: 0,
            found: HashMap::new(),
        }
    }
}

impl<T: Clone> Memo<T> {
    /// What the walk made of `h`; counts a step otherwise.
    #[inline]
    pub(crate) fn get(&mut self, h: Handle) -> Option<T> {
        dive_value::stop::tick();
        if self.read <= Walks::PLAIN {
            self.read += 1;
            return None;
        }
        self.found.get(&h).cloned()
    }

    #[inline]
    pub(crate) fn keep(&mut self, h: Handle, made: &T) {
        if self.read > Walks::PLAIN && h.is_compound() {
            self.found.insert(h, made.clone());
        }
    }
}

impl Memo<u8> {
    /// [`Memo::again`] for a walk that ends at a depth: a part it met deeper
    /// before is read again, for it may have read only some of it.
    #[inline]
    pub(crate) fn again_at(&mut self, h: Handle, depth: u8) -> bool {
        let met = self.get(h).is_some_and(|met| met <= depth);
        if !met {
            self.keep(h, &depth);
        }
        met
    }
}

/// The pairs of values that one comparison found equal. It keeps none before
/// it has read [`Equal::PLAIN`] pairs: two values that are equal and built
/// from shared parts, but not from the same ones, have 2^n paths to a pair.
pub(crate) struct Equal {
    left: u32,
    pairs: HashSet<(Handle, Handle)>,
}

impl Equal {
    const PLAIN: u32 = 1 << 16;

    pub(crate) fn new() -> Self {
        Self {
            left: Self::PLAIN,
            pairs: HashSet::new(),
        }
    }

    /// Whether the pair is known to be equal; counts it otherwise.
    #[inline]
    pub(crate) fn known(&mut self, a: Handle, b: Handle) -> bool {
        if self.left > 0 {
            self.left -= 1;
            return false;
        }
        self.pairs.contains(&(a, b))
    }

    /// Keeps that `a` and `b`, whose parts are `parts`, are equal.
    #[inline]
    pub(crate) fn keep(&mut self, a: Handle, b: Handle, parts: &[Handle]) {
        if self.left == 0 && parts.iter().any(|part| part.is_compound()) {
            self.pairs.insert((a, b));
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, reason = "test fixtures")]
mod tests {
    use super::*;
    use crate::eval::holds_unbuilt;
    use crate::heap::Heap;
    use crate::store::Store;

    fn nest(heap: &mut Heap, last: Handle, depth: usize) -> Handle {
        (0..depth).fold(last, |v, _| heap.tuple(&[v, v]))
    }

    /// Read by each path, the value takes 2^60 steps (#2932).
    #[test]
    fn an_unbuilt_part_is_looked_for_once_in_each_part() {
        let mut heap = Heap::new(Arc::new(Store::default()), false, false);
        let one = Handle::int(7).unwrap();
        let (set, unbuilt) = (heap.set_from(&mut vec![one]), heap.set_enum(&[one]));
        for (last, found) in [(set, false), (unbuilt, true)] {
            let value = nest(&mut heap, last, 60);
            assert_eq!(holds_unbuilt(&heap, value), found);
        }
        // A part cut off by the depth is read again where it is met nearer.
        let near = nest(&mut heap, unbuilt, 10);
        let far = nest(&mut heap, near, 60);
        assert!(!holds_unbuilt(&heap, far));
        let both = heap.tuple(&[far, near]);
        assert!(holds_unbuilt(&heap, both));
    }
}
