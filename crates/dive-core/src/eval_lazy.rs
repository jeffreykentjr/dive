//! Membership in a set that TLC keeps lazy.
//!
//! TLC and the independent evaluator evaluate every operand of such a set
//! once, also one that the answer does not need, and then ask the operands.
//! [`Built`] is that value. In the default profile the answers are combined
//! strong-Kleene (ADR 0172), so an operand that is no set, or whose identity
//! TLA+ leaves open, does not change an answer that another one decides.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use super::{Machine, Open, eval_err};
use crate::Error;
use crate::compare::{self, Shape};
use crate::handle::{Handle, Tag};
use crate::heap::{ENUMERATED_FUNCTION, ENUMERATED_NO_SET, MAX_ENUMERATE};
use crate::node::Kind;
use crate::plan::{Arith, Bind, Code, Node, P, Reads, SetOp};

/// A lazy set with its operands evaluated.
#[derive(Debug)]
pub(super) enum Built {
    /// An operand's value.
    Value(Handle),
    /// An operand that no element can be asked of, with the reason (default
    /// profile): TLA+ leaves its identity open, or it is a `UNION` that the
    /// core does not build.
    Undecided(Error),
    /// [`Built::Undecided`] with a member that is no set, so that TLC fails
    /// where it asks the `UNION`.
    NoSet(Error),
    /// The value of a node that was evaluated before or is memoized, and the
    /// node that writes it ([`Machine::member_kept`]).
    Kept(P, Handle),
    /// `\cup`, `\cap` or `\`, with the operand TLC asks first in front.
    Op(SetOp, Rc<Built>, Rc<Built>),
    /// The filter node and its domain. The predicate runs on the element.
    Filter(P, Rc<Built>),
    /// `[S -> T]`.
    Functions(Handle, Rc<Built>),
    /// `UNION {S, T}`.
    Union(Vec<Rc<Built>>),
}

/// The thunks met while a set is built, by slot: TLC builds each once.
type Shared = Vec<(u32, Rc<Built>)>;

/// What is known about a value that a set is asked for.
#[derive(Default)]
struct Asked {
    /// The answers for the parts of the set that stand in it more than once.
    parts: HashMap<(*const Built, Handle), Result<bool, Error>>,
    /// The part of the set that the value was read from.
    drawn: Option<Drawn>,
}

/// A list whose elements are asked for one after the other.
#[derive(Clone, Copy)]
struct Drawn {
    list: Handle,
    /// The element asked for.
    element: Handle,
    /// Whether a search of the list has found one of its elements. The list is
    /// then comparable in all its parts and need not be searched for the
    /// others.
    searched: bool,
}

type Listings = HashMap<*const Built, Listing>;

/// How TLC reads the domain of a filter.
#[derive(Clone)]
enum Listing {
    /// Element by element.
    Listed,
    /// It keeps the filter lazy.
    Lazy,
    /// TLA+ leaves the domain's identity open, or the core does not build it.
    Open(Error),
}

/// The last value of each node of [`Code::reads`] that a membership test asked.
#[derive(Debug, Default)]
pub(super) struct Recent {
    values: HashMap<P, Last>,
    /// The arena's reset count, and the bytes held for these values since.
    held: (u64, usize),
}

/// A value and what it was computed from.
#[derive(Debug)]
struct Last {
    reads: Arc<Reads>,
    key: Vec<Handle>,
    value: Handle,
    /// The arena's reset count, when a transient is among them.
    resets: Option<u64>,
    used: bool,
}

/// The most bytes that the values of [`Recent`] may hold between two resets of
/// the arena. A part that needs more is evaluated again for each test.
const MAX_HELD: usize = 64 << 20;

/// The kind of a value whose evaluation cannot fail.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sure {
    Bool,
    Int(Range),
}

/// Bounds of an integer, each `None` where none is known.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Range {
    low: Option<i64>,
    high: Option<i64>,
}

impl Range {
    const ANY: Self = Self {
        low: None,
        high: None,
    };

    const fn new(low: i64, high: i64) -> Self {
        Self {
            low: Some(low),
            high: Some(high),
        }
    }

    /// Around both ranges.
    fn around(self, other: Self) -> Self {
        let end = |a: Option<i64>, b: Option<i64>, of: fn(i64, i64) -> i64| Some(of(a?, b?));
        Self {
            low: end(self.low, other.low, i64::min),
            high: end(self.high, other.high, i64::max),
        }
    }

    /// The range of `op` on any two values, or `None` when it can fail. Only
    /// `\div` and `%` can, where the divisor may be less than 1.
    fn apply(op: Arith, a: Self, b: Self) -> Option<Self> {
        let sum = |a: Option<i64>, b: Option<i64>| a?.checked_add(b?);
        let less = |a: Option<i64>, b: Option<i64>| a?.checked_sub(b?);
        let positive = b.low.is_some_and(|low| low > 0);
        match op {
            Arith::Add => Some(Self {
                low: sum(a.low, b.low),
                high: sum(a.high, b.high),
            }),
            Arith::Sub => Some(Self {
                low: less(a.low, b.high),
                high: less(a.high, b.low),
            }),
            Arith::Mul => {
                let corners = || {
                    let mut all = [0; 4];
                    let ends = [
                        (a.low, b.low),
                        (a.low, b.high),
                        (a.high, b.low),
                        (a.high, b.high),
                    ];
                    for (corner, (x, y)) in all.iter_mut().zip(ends) {
                        *corner = x?.checked_mul(y?)?;
                    }
                    Some(Self::new(*all.iter().min()?, *all.iter().max()?))
                };
                Some(corners().unwrap_or(Self::ANY))
            }
            // A divisor of at least 1 keeps the sign.
            Arith::Div if positive => Some(Self {
                low: a.low.map(|low| low.min(0)),
                high: a.high.map(|high| high.max(0)),
            }),
            Arith::Mod if positive => Some(Self {
                low: Some(0),
                high: b.high.map(|high| high - 1),
            }),
            _ => None,
        }
    }
}

/// The largest set whose elements [`Machine::integers`] looks at.
const SMALL_SET: usize = 64;

/// The refusal of a filter whose condition may have no value on an element
/// that cannot be listed.
const OPEN_FILTER_DOMAIN: &str = "membership in a set operation on a filter whose condition can fail, over a set whose elements depend on an equality TLA+ leaves unspecified";

type Shapes = HashMap<*const Built, Option<Shape>>;
type Listed = HashMap<*const Built, Handle>;

/// Whether a filter stands in `set`.
fn filters(set: &Rc<Built>, known: &mut HashMap<*const Built, bool>) -> bool {
    if let Some(&found) = known.get(&Rc::as_ptr(set)) {
        return found;
    }
    let found = match &**set {
        Built::Value(_) | Built::Undecided(_) | Built::NoSet(_) | Built::Kept(..) => false,
        Built::Op(_, a, b) => filters(a, known) || filters(b, known),
        Built::Filter(..) => true,
        Built::Functions(_, range) => filters(range, known),
        Built::Union(sets) => sets.iter().any(|s| filters(s, known)),
    };
    known.insert(Rc::as_ptr(set), found);
    found
}

impl Machine {
    /// Membership of `x` in the lazy set `set`.
    pub(super) fn member_built(&mut self, code: &Code, x: Handle, set: P) -> Result<bool, Error> {
        let built = match self.minus_of_no_set(code, set) {
            Ok(None) => self.build_lazy(code, set),
            Ok(Some(built)) => Ok(built),
            Err(e) => Err(e),
        };
        match built.and_then(|built| self.member_of(code, x, &built)) {
            Err(e) if e.is_too_large() => self.member_large(code, x, set, e),
            r => r,
        }
    }

    /// `A \ UNION B`, the whole set of a membership test, with its operands
    /// evaluated. When `B` has a member that is no set, TLC meets that only if
    /// it asks the `UNION`: where it lists `A` it asks for every element, and
    /// where it keeps `A` lazy only for an element of `A`. So the `UNION` is
    /// undecided for such an `A`, when every member of `B` has a value. In any
    /// other place its error stands. `None` for any other set.
    fn minus_of_no_set(&mut self, code: &Code, set: P) -> Result<Option<Rc<Built>>, Error> {
        if !self.kleene() {
            return Ok(None);
        }
        let unwrapped = |p: P| match code.nodes.get(p as usize) {
            Some(&Node::Spec(body)) => code.nodes.get(body as usize),
            node => node,
        };
        let Some(&Node::SetBin(SetOp::Minus, a, b)) = unwrapped(set) else {
            return Ok(None);
        };
        let Some(&Node::BigUnion(sets)) = unwrapped(b) else {
            return Ok(None);
        };
        let mut shared = Shared::new();
        let left = self.built(code, a, &mut shared)?;
        let right = match self.built(code, b, &mut shared) {
            Ok(right) => right,
            Err(e)
                if e.kind() == crate::ErrorKind::Eval
                    && [ENUMERATED_NO_SET, ENUMERATED_FUNCTION].contains(&e.message())
                    && matches!(self.listing(&left, &mut Listings::new()), Listing::Lazy)
                    && self.members_known(code, sets)? =>
            {
                Rc::new(Built::NoSet(e))
            }
            Err(e) => return Err(e),
        };
        self.no_set_asked(SetOp::Minus, &left, &right)?;
        Ok(Some(Rc::new(Built::Op(SetOp::Minus, left, right))))
    }

    /// The error of `left op right` where TLC lists one side and asks the other,
    /// a `UNION` with a member that is no set, for its elements.
    fn no_set_asked(&self, op: SetOp, left: &Rc<Built>, right: &Rc<Built>) -> Result<(), Error> {
        let asks = |side: &Rc<Built>| {
            !matches!(&**side, Built::Value(v) if self.heap.view_is_empty_set(*v))
                && matches!(self.listing(side, &mut Listings::new()), Listing::Listed)
        };
        match (op, &**left, &**right) {
            (SetOp::Minus | SetOp::Cap, _, Built::NoSet(e)) if asks(left) => Err(e.clone()),
            (SetOp::Cap, Built::NoSet(e), _) if asks(right) => Err(e.clone()),
            _ => Ok(()),
        }
    }

    /// Whether each of the written `sets` is a set, as far as the core builds
    /// it. One without a value stops the run.
    fn members_are_sets(
        &mut self,
        code: &Code,
        sets: &[P],
        shared: &mut Shared,
    ) -> Result<bool, Error> {
        let mut all = true;
        for &set in sets {
            if let Built::Value(value) = &*self.built(code, set, shared)? {
                all &= compare::class(&self.heap, *value) == compare::Class::Set;
            }
        }
        Ok(all)
    }

    /// Whether every member of `sets`, the operand of a `UNION`, has a value
    /// that nothing in it is left to evaluate for. An error that is no
    /// evaluation error, such as a stop of the run, is returned.
    fn members_known(&mut self, code: &Code, sets: P) -> Result<bool, Error> {
        let whole = [sets];
        for &part in Self::written_sets(code, sets).unwrap_or(&whole) {
            match self.eval(code, part) {
                Ok(value) if !self.heap.is_lazy(value) => {}
                Err(e)
                    if !matches!(
                        e.kind(),
                        crate::ErrorKind::Eval | crate::ErrorKind::Unsupported
                    ) =>
                {
                    return Err(e);
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// The lazy set `set` with its operands evaluated.
    pub(super) fn build_lazy(&mut self, code: &Code, set: P) -> Result<Rc<Built>, Error> {
        self.built(code, set, &mut Shared::new())
    }

    /// Membership of `x` in a set from [`Self::build_lazy`].
    pub(super) fn member_of(
        &mut self,
        code: &Code,
        x: Handle,
        set: &Rc<Built>,
    ) -> Result<bool, Error> {
        self.member_of_built(code, x, set, &mut Asked::default())
    }

    fn built(&mut self, code: &Code, set: P, shared: &mut Shared) -> Result<Rc<Built>, Error> {
        let tlc = self.heap.store().semantics().tlc_comparisons;
        let node = code
            .nodes
            .get(set as usize)
            .filter(|_| !tlc || code.lazy_sets.contains(&set));
        let built = match node {
            Some(Node::Spec(b)) => return self.built(code, *b, shared),
            Some(&Node::Lazy { slot, body }) => {
                return self.built_thunk(code, set, (slot, body), shared);
            }
            Some(Node::Scope { reset, body }) => {
                for &s in reset {
                    self.set_slot(s, Handle::EMPTY);
                }
                shared.retain(|(s, _)| !reset.contains(s));
                return self.built(code, *body, shared);
            }
            Some(Node::Memo { site, body })
                if code.sites.get(*site as usize).is_some_and(|s| s.candidate) =>
            {
                return self.built(code, *body, shared);
            }
            Some(Node::Memo { body, .. }) if tlc => Built::Kept(*body, self.eval(code, set)?),
            Some(&Node::SetBin(op, a, b)) => {
                let left = self.built(code, a, shared)?;
                let right = self.built(code, b, shared)?;
                self.no_set_asked(op, &left, &right)?;
                // TLC's `\cup` puts the operand it holds as a set first.
                if op == SetOp::Cup && code.kept.contains(&a) && !code.kept.contains(&b) {
                    Built::Op(op, right, left)
                } else {
                    Built::Op(op, left, right)
                }
            }
            Some(&Node::FcnSet(d, r)) => {
                let domain = self.eval_component(code, d)?;
                Built::Functions(domain, self.built(code, r, shared)?)
            }
            Some(Node::Filter { bind, pred, .. }) => {
                let listed = !tlc && !code.lazy_filters.contains(&set);
                if listed && let Some(value) = self.recent(set) {
                    return Ok(Rc::new(Built::Value(value)));
                }
                let domain = self.built(code, bind.domain, shared)?;
                if listed {
                    if self.lists_all(code, bind, *pred, &domain)
                        && let Some(value) = self.listed_filter(code, set)?
                    {
                        return Ok(Rc::new(Built::Value(value)));
                    }
                    self.check_elements(code, (set, bind, *pred), &domain)?;
                }
                Built::Filter(set, domain)
            }
            Some(&Node::If(c, a, b)) => {
                let taken = if self.eval_bool(code, c)? { a } else { b };
                return self.built(code, taken, shared);
            }
            Some(Node::Case(arms, other)) => {
                for &(guard, value) in arms {
                    if self.eval_bool(code, guard)? {
                        return self.built(code, value, shared);
                    }
                }
                let Some(value) = *other else {
                    return Err(eval_err("TLC encountered a CASE with no conditions true"));
                };
                return self.built(code, value, shared);
            }
            Some(&Node::BigUnion(sets))
                if tlc && let Some(sets) = Self::written_sets(code, sets) =>
            {
                let mut members = Vec::with_capacity(sets.len());
                for &s in sets {
                    members.push(self.built(code, s, shared)?);
                }
                // TLC sorts the sets in the braces, so it compares them.
                if members.len() > 1 {
                    self.sorted(code, &members)?;
                }
                Built::Union(members)
            }
            _ => match self.eval_recent(code, set) {
                Ok(value) => Built::Value(value),
                Err(e) if self.kleene() && crate::eq3::is_open(&e) => Built::Undecided(e),
                Err(e)
                    if !tlc
                        && e.kind() == crate::ErrorKind::Unsupported
                        && let Some(&Node::BigUnion(sets)) = node
                        && let Some(sets) = Self::written_sets(code, sets) =>
                {
                    // The answer may not need it, but a set in it that has no
                    // value stops the run.
                    if self.members_are_sets(code, sets, shared)? {
                        Built::Undecided(e)
                    } else {
                        Built::NoSet(e)
                    }
                }
                Err(e) => return Err(e),
            },
        };
        Ok(Rc::new(built))
    }

    /// [`Self::built`] of the thunk `thunk`, with its slot and its body.
    fn built_thunk(
        &mut self,
        code: &Code,
        thunk: P,
        (slot, body): (u32, P),
        shared: &mut Shared,
    ) -> Result<Rc<Built>, Error> {
        let value = self.slot(slot);
        if !value.is_empty() {
            let tlc = self.heap.store().semantics().tlc_comparisons;
            return Ok(Rc::new(if tlc {
                Built::Kept(thunk, value)
            } else {
                Built::Value(value)
            }));
        }
        if let Some((_, built)) = shared.iter().find(|(s, _)| *s == slot) {
            return Ok(Rc::clone(built));
        }
        let built = match self.kept_filter(code, thunk, body, shared)? {
            Some(value) => Rc::new(Built::Value(value)),
            None => self.built(code, body, shared)?,
        };
        shared.push((slot, Rc::clone(&built)));
        Ok(built)
    }

    /// The value of the unforced thunk `thunk`, kept in its slot, when `body`
    /// is a filter whose condition [`Self::check_filter`] would evaluate on
    /// every element, or a set image: each later use of the definition then
    /// reads the value.
    fn kept_filter(
        &mut self,
        code: &Code,
        thunk: P,
        body: P,
        shared: &mut Shared,
    ) -> Result<Option<Handle>, Error> {
        let filter = match code.nodes.get(body as usize) {
            Some(&Node::Spec(filter)) => filter,
            _ => body,
        };
        if self.heap.store().semantics().tlc_comparisons {
            return Ok(None);
        }
        match code.nodes.get(filter as usize) {
            Some(Node::Filter { bind, pred, .. }) if !code.lazy_filters.contains(&filter) => {
                let domain = self.built(code, bind.domain, shared)?;
                if !self.lists_all(code, bind, *pred, &domain) {
                    return Ok(None);
                }
            }
            Some(Node::Map { .. }) => {}
            _ => return Ok(None),
        }
        match self.eval(code, thunk) {
            Ok(value) => Ok(Some(value)),
            // `Node::Spec` refuses an error that TLC might not raise. This
            // filter is one it lists, so `check_filter` gives the error.
            Err(e) if crate::eq3::is_open(&e) || e.kind() == crate::ErrorKind::Unsupported => {
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// Whether [`Self::check_filter`] evaluates the condition on every element.
    fn lists_all(&self, code: &Code, bind: &Bind, pred: P, domain: &Rc<Built>) -> bool {
        let integers = self.integers(domain).filter(|_| !bind.tuple);
        self.surely(code, pred, bind, integers) != Some(Sure::Bool)
            && matches!(self.listing(domain, &mut Listings::new()), Listing::Listed)
    }

    /// The value of the filter `set`, to be read by the tests after this one,
    /// or `None` where it has none: [`Self::check_filter`] then tells what
    /// that means for this test.
    fn listed_filter(&mut self, code: &Code, set: P) -> Result<Option<Handle>, Error> {
        if !code.reads.contains_key(&set) || self.heap.speculative {
            return Ok(None);
        }
        match self.eval_recent(code, set) {
            Ok(value) => Ok(Some(value)),
            Err(e)
                if e.is_too_large()
                    || matches!(
                        e.kind(),
                        crate::ErrorKind::Eval | crate::ErrorKind::Unsupported
                    ) =>
            {
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// The value of `p`, which is evaluated only if something that it reads
    /// has changed since the last time.
    fn eval_recent(&mut self, code: &Code, p: P) -> Result<Handle, Error> {
        if let Some(value) = self.recent(p) {
            return Ok(value);
        }
        let before = self.heap.arena.footprint();
        let value = self.eval(code, p)?;
        self.keep_recent(code, p, value, before);
        Ok(value)
    }

    /// The last value of `p`, if everything that `p` reads is as it was then
    /// and the value was not freed since. The handle of a freed value never
    /// names another one between two resets of the arena.
    fn recent(&mut self, p: P) -> Option<Handle> {
        let last = self.recent.values.get(&p)?;
        let live = last
            .resets
            .is_none_or(|r| r == self.heap.arena.cache_revision().0)
            && (!last.value.is_transient() || self.heap.arena.lookup(last.value).is_some())
            && self.read_now(&last.reads).eq(last.key.iter().copied());
        if !live {
            return None;
        }
        let last = self.recent.values.get_mut(&p)?;
        last.used = true;
        Some(last.value)
    }

    /// Notes `value` as the last value of `p`. A transient one is freed with
    /// the test that asked for it, until it is asked for again: then it stays,
    /// with all that was allocated since the arena held `before` bytes, as the
    /// value of a forced thunk does.
    fn keep_recent(&mut self, code: &Code, p: P, value: Handle, before: usize) {
        let Some(reads) = code.reads.get(&p) else {
            return;
        };
        if self.heap.speculative || self.heap.is_lazy(value) {
            return;
        }
        let resets = self.heap.arena.cache_revision().0;
        let key: Vec<Handle> = self.read_now(reads).collect();
        let last = self.recent.values.get(&p);
        if value.is_transient() && last.is_some_and(|k| k.used || k.key == key) {
            if self.recent.held.0 != resets {
                self.recent.held = (resets, 0);
            }
            let held = self.recent.held.1 + self.heap.arena.footprint().saturating_sub(before);
            if held <= MAX_HELD {
                self.recent.held.1 = held;
                self.transient_slots.push(self.base);
            }
        }
        let transient = key.iter().chain([&value]).any(|h| h.is_transient());
        self.recent.values.insert(
            p,
            Last {
                reads: Arc::clone(reads),
                key,
                value,
                resets: transient.then_some(resets),
                used: false,
            },
        );
    }

    /// The values that `reads` names, now.
    fn read_now<'a>(&'a self, reads: &'a Reads) -> impl Iterator<Item = Handle> + 'a {
        let of = |row: &'a [Handle]| {
            move |&v: &u16| row.get(usize::from(v)).copied().unwrap_or(Handle::EMPTY)
        };
        reads
            .vars
            .iter()
            .map(of(&self.s0))
            .chain(reads.primed.iter().map(of(&self.s1)))
            .chain(reads.slots.iter().map(|&s| self.slot(s)))
    }

    /// [`Self::check_filter`] of the filter `set`, where a failure on a value
    /// that may be missing from the domain counts only if the filter can fail.
    fn check_elements(
        &mut self,
        code: &Code,
        (set, bind, pred): (P, &Bind, P),
        domain: &Rc<Built>,
    ) -> Result<(), Error> {
        let mut open = false;
        match self.check_filter(code, bind, pred, domain, &mut open) {
            Err(e) if !open || !self.never_fails(code, set, &e)? => Err(e),
            _ => Ok(()),
        }
    }

    /// Evaluates the condition of a filter on every element of its domain, as
    /// TLC does when it can list the domain, so that a condition without a
    /// value stops the run although the element asked about decides. A
    /// condition that is surely a Boolean needs no evaluation, which keeps a
    /// large interval cheap. An open comparison stops nothing here: the
    /// membership test meets it where the answer depends on it. After a failure
    /// `possible` says whether the element may be missing from the domain.
    fn check_filter(
        &mut self,
        code: &Code,
        bind: &Bind,
        pred: P,
        domain: &Rc<Built>,
        possible: &mut bool,
    ) -> Result<(), Error> {
        let integers = self.integers(domain).filter(|_| !bind.tuple);
        if self.surely(code, pred, bind, integers) == Some(Sure::Bool) {
            return Ok(());
        }
        let mut known = Listings::new();
        match self.listing(domain, &mut known) {
            Listing::Lazy => return Ok(()),
            Listing::Open(e) => {
                return Err(match e.kind() {
                    crate::ErrorKind::Unsupported => e,
                    _ => Error::unsupported(OPEN_FILTER_DOMAIN),
                });
            }
            Listing::Listed => {}
        }
        let whole = matches!(&**domain, Built::Value(_));
        for list in self.lists(domain, &mut known) {
            if self.heap.interval_exceeds(list, MAX_ENUMERATE) {
                return Err(Error::unsupported(
                    "filtering an interval larger than dive's enumeration limit of 2147483647 elements",
                ));
            }
            let mut searched = false;
            let mut written = self.written(list).map(Vec::into_iter);
            let mut cursor = match &written {
                Some(_) => None,
                None => Some(self.work_cursor(list)?),
            };
            loop {
                let before = self.heap.mark();
                let forced = self.thunk_mark();
                let next = match (&mut written, &mut cursor) {
                    (Some(elements), _) => elements.next(),
                    (None, Some(cursor)) => self.work_next(cursor)?,
                    (None, None) => None,
                };
                let Some(e) = next else {
                    break;
                };
                self.charge(1)?;
                let mut open = Open::default();
                // A set operation in the domain may drop the element.
                let mut asked = Asked {
                    drawn: Some(Drawn {
                        list,
                        element: e,
                        searched,
                    }),
                    ..Asked::default()
                };
                *possible = false;
                let drawn = if whole {
                    Some(true)
                } else {
                    self.kleene_try(&mut open, |m| {
                        m.member_of_built(code, e, domain, &mut asked)
                    })?
                };
                searched = asked.drawn.is_some_and(|drawn| drawn.searched);
                if drawn != Some(false) {
                    *possible = drawn.is_none();
                    self.kleene_try(&mut open, |m| m.filter_pred(code, bind, pred, e))?;
                }
                if self.thunks_released(forced) {
                    self.heap.rollback(before);
                }
            }
        }
        Ok(())
    }

    /// Whether the filter `set` has a value under every reading, although its
    /// condition fails with `e` on a value that may be missing from the domain.
    /// That is so where the value can be an element only by being equal to
    /// another one that the domain is listed from, as `"a"` in
    /// `{k \in ({"a", 1} \cap {"b", 1}) : k > 0}`, which then holds 1 alone. In
    /// `{"a", 1} \cap {2, 1}` it may equal 2, which is not in the first list.
    fn never_fails(&mut self, code: &Code, set: P, e: &Error) -> Result<bool, Error> {
        if self.debugger.is_some()
            || crate::eq3::reading_active()
            || e.kind() == crate::ErrorKind::Stop
            || e.is_no_room()
        {
            return Ok(false);
        }
        let (verdict, _) = self.under_readings(
            |m| m.eval_inner(code, set).map(|_| true),
            |_, _| String::new(),
        )?;
        Ok(matches!(verdict, dive_value::readings::Verdict::Agreed(_)))
    }

    /// Whether TLC lists `set` when it filters it: a set enumeration, an
    /// interval, or an operation on them.
    fn listing(&self, set: &Rc<Built>, known: &mut Listings) -> Listing {
        if let Some(listing) = known.get(&Rc::as_ptr(set)) {
            return listing.clone();
        }
        let listing = match &**set {
            Built::Value(value) | Built::Kept(_, value) => match self.heap.kind(*value) {
                Some(Kind::Set | Kind::SetEnum | Kind::Interval) => Listing::Listed,
                _ => Listing::Lazy,
            },
            Built::Undecided(e) | Built::NoSet(e) => Listing::Open(e.clone()),
            Built::Op(SetOp::Cup, a, b) => match (self.listing(a, known), self.listing(b, known)) {
                (Listing::Listed, other) | (other, Listing::Listed) => other,
                (Listing::Lazy, _) | (_, Listing::Lazy) => Listing::Lazy,
                (open, _) => open,
            },
            Built::Op(SetOp::Cap, a, b) => match (self.listing(a, known), self.listing(b, known)) {
                (Listing::Listed, _) | (_, Listing::Listed) => Listing::Listed,
                (open @ Listing::Open(_), _) | (_, open @ Listing::Open(_)) => open,
                _ => Listing::Lazy,
            },
            Built::Op(SetOp::Minus, a, _) | Built::Filter(_, a) => self.listing(a, known),
            Built::Functions(..) | Built::Union(_) => Listing::Lazy,
        };
        known.insert(Rc::as_ptr(set), listing.clone());
        listing
    }

    /// The sets that hold the elements of a listed `set`. An intersection, a
    /// difference or a filter may drop some of them.
    fn lists(&self, set: &Rc<Built>, known: &mut Listings) -> Vec<Handle> {
        let (mut lists, mut open, mut seen) = (Vec::new(), vec![set], HashSet::new());
        while let Some(set) = open.pop() {
            if !seen.insert(Rc::as_ptr(set)) {
                continue;
            }
            match &**set {
                Built::Value(value) | Built::Kept(_, value) => lists.push(*value),
                Built::Op(SetOp::Cup, a, b) => open.extend([b, a]),
                Built::Op(SetOp::Cap, a, b) => {
                    let listed = matches!(self.listing(a, known), Listing::Listed);
                    open.push(if listed { a } else { b });
                }
                Built::Op(SetOp::Minus, a, _) | Built::Filter(_, a) => open.push(a),
                Built::Undecided(_) | Built::NoSet(_) | Built::Functions(..) | Built::Union(_) => {}
            }
        }
        lists
    }

    /// A range around the elements of `set`, when its parts show that they are
    /// all integers.
    fn integers(&self, set: &Rc<Built>) -> Option<Range> {
        self.integers_in(set, &mut HashMap::new())
    }

    fn integers_in(
        &self,
        set: &Rc<Built>,
        known: &mut HashMap<*const Built, Option<Range>>,
    ) -> Option<Range> {
        if let Some(&range) = known.get(&Rc::as_ptr(set)) {
            return range;
        }
        let range = match &**set {
            Built::Value(value) | Built::Kept(_, value) => self.integers_of(*value),
            Built::Op(SetOp::Cup, a, b) => self
                .integers_in(a, known)
                .and_then(|a| Some(a.around(self.integers_in(b, known)?))),
            Built::Op(SetOp::Cap, a, b) => self
                .integers_in(a, known)
                .or_else(|| self.integers_in(b, known)),
            Built::Op(SetOp::Minus, a, _) | Built::Filter(_, a) => self.integers_in(a, known),
            Built::Undecided(_) | Built::NoSet(_) | Built::Functions(..) | Built::Union(_) => None,
        };
        known.insert(Rc::as_ptr(set), range);
        range
    }

    fn integers_of(&self, set: Handle) -> Option<Range> {
        let kind = self.heap.kind(set)?;
        let view = self.heap.view(set);
        match kind {
            Kind::Interval => Some(Range {
                low: Some(view.lo),
                high: view.data.first().and_then(|high| high.as_int()),
            }),
            Kind::Nat => Some(Range {
                low: Some(0),
                high: None,
            }),
            Kind::Int => Some(Range::ANY),
            Kind::Set if view.data.len() <= SMALL_SET => {
                let mut elements = view
                    .data
                    .iter()
                    .map(|e| e.as_int().map(|i| Range::new(i, i)));
                // No element is asked about in the empty set.
                let first = elements.next().unwrap_or(Some(Range::ANY))?;
                elements.try_fold(first, |all, e| Some(all.around(e?)))
            }
            _ => None,
        }
    }

    /// The kind of the value of `p` for every element that `bind` binds, when
    /// its evaluation cannot fail; `integers` is a range around these elements
    /// when they are integers.
    fn surely(&self, code: &Code, p: P, bind: &Bind, integers: Option<Range>) -> Option<Sure> {
        let sure = |p: P| self.surely(code, p, bind, integers);
        let bools = |a: P, b: P| sure(a) == Some(Sure::Bool) && sure(b) == Some(Sure::Bool);
        let ints = |a: P, b: P| match (sure(a)?, sure(b)?) {
            (Sure::Int(a), Sure::Int(b)) => Some((a, b)),
            _ => None,
        };
        let of = |value: Handle| match value.as_int() {
            Some(i) => Some(Sure::Int(Range::new(i, i))),
            None => (value.tag() == Tag::Bool).then_some(Sure::Bool),
        };
        match code.nodes.get(p as usize)? {
            Node::Const(value) => of(*value),
            Node::Slot(slot) if bind.slots.contains(slot) => integers.map(Sure::Int),
            Node::Slot(slot) => of(self.slot(*slot)),
            Node::Var(i) => of(*self.s0.get(usize::from(*i))?),
            Node::Not(a) => (sure(*a) == Some(Sure::Bool)).then_some(Sure::Bool),
            Node::And(parts) | Node::Or(parts) => parts
                .iter()
                .all(|&part| sure(part) == Some(Sure::Bool))
                .then_some(Sure::Bool),
            Node::Implies(a, b) | Node::Equiv(a, b) => bools(*a, *b).then_some(Sure::Bool),
            Node::Cmp(_, a, b) => ints(*a, *b).map(|_| Sure::Bool),
            Node::Eq(a, b) | Node::Neq(a, b) => {
                (bools(*a, *b) || ints(*a, *b).is_some()).then_some(Sure::Bool)
            }
            // Java's integers can overflow.
            Node::Arith(..) if self.heap.int_mode() == crate::int::IntMode::Tlc => None,
            Node::Arith(op, a, b) => {
                let (a, b) = ints(*a, *b)?;
                Range::apply(*op, a, b).map(Sure::Int)
            }
            _ => None,
        }
    }

    /// The sets of a `UNION` written as `{S, T}`.
    pub(super) fn written_sets(code: &Code, sets: P) -> Option<&[P]> {
        match code.nodes.get(sets as usize) {
            Some(Node::SetEnum(sets)) => Some(sets),
            _ => None,
        }
    }

    /// Refuses `sets` that TLC could fail to sort, and evaluates the filters in
    /// them on every element, as listing them for the comparison does.
    fn sorted(&mut self, code: &Code, sets: &[Rc<Built>]) -> Result<(), Error> {
        let mut known = Shapes::new();
        let shapes = sets.iter().map(|s| self.built_shape(code, s, &mut known));
        compare::guard_shapes(shapes)?;
        let mut listed = Listed::new();
        for set in sets {
            if filters(set, &mut HashMap::new()) {
                self.listed(code, set, &mut listed)?;
            }
        }
        Ok(())
    }

    /// The shape of a finite set, or `None`.
    fn built_shape(&self, code: &Code, set: &Rc<Built>, known: &mut Shapes) -> Option<Shape> {
        if let Some(shape) = known.get(&Rc::as_ptr(set)) {
            return shape.clone();
        }
        let shape = match &**set {
            Built::Value(value) | Built::Kept(_, value) => compare::set_shape(&self.heap, *value),
            Built::Undecided(_) | Built::NoSet(_) => None,
            Built::Op(_, a, b) => self
                .built_shape(code, a, known)
                .and_then(|a| a.unify(self.built_shape(code, b, known)?)),
            // The predicate runs once more on the element tested.
            Built::Filter(node, _) if code.effects.contains(node) => None,
            Built::Filter(_, domain) => self.built_shape(code, domain, known),
            Built::Functions(domain, range) => self
                .built_shape(code, range, known)
                .and_then(|range| compare::functions_shape(&self.heap, *domain, &range)),
            Built::Union(sets) => sets.iter().try_fold(Shape::Hole, |all, s| {
                all.unify(self.built_shape(code, s, known)?)
            }),
        };
        known.insert(Rc::as_ptr(set), shape.clone());
        shape
    }

    /// The elements of a set that has a shape, as one value.
    fn listed(
        &mut self,
        code: &Code,
        set: &Rc<Built>,
        known: &mut Listed,
    ) -> Result<Handle, Error> {
        if let Some(&value) = known.get(&Rc::as_ptr(set)) {
            return Ok(value);
        }
        let value = match &**set {
            Built::Value(value) | Built::Kept(_, value) => *value,
            Built::Undecided(e) | Built::NoSet(e) => return Err(e.clone()),
            Built::Op(op, a, b) => {
                let a = self.listed(code, a, known)?;
                let b = self.listed(code, b, known)?;
                self.set_bin(*op, a, b)?
            }
            Built::Filter(node, domain) => {
                let Some(Node::Filter { bind, pred, .. }) = code.nodes.get(*node as usize) else {
                    return Err(Error::internal("a lazy filter without its node"));
                };
                let domain = self.listed(code, domain, known)?;
                let domain = self.work_norm(domain)?;
                let mut kept = Vec::new();
                for e in self.work_elements(domain)? {
                    self.charge(1)?;
                    if self.filter_pred(code, bind, *pred, e)? {
                        kept.push(e);
                    }
                }
                self.heap.set_sorted(&kept)
            }
            Built::Functions(domain, range) => {
                let range = self.listed(code, range, known)?;
                self.heap.symbolic(Kind::FcnSet, 0, &[*domain, range])
            }
            Built::Union(sets) => {
                let mut all = self.heap.set_sorted(&[]);
                for s in sets {
                    let s = self.listed(code, s, known)?;
                    all = self.set_bin(SetOp::Cup, all, s)?;
                }
                all
            }
        };
        known.insert(Rc::as_ptr(set), value);
        Ok(value)
    }

    fn member_of_built(
        &mut self,
        code: &Code,
        x: Handle,
        set: &Rc<Built>,
        asked: &mut Asked,
    ) -> Result<bool, Error> {
        let key = (Rc::as_ptr(set), x);
        let shared = Rc::strong_count(set) > 1;
        if shared && let Some(held) = asked.parts.get(&key) {
            return held.clone();
        }
        let held = self.ask(code, x, set, asked);
        if shared {
            asked.parts.insert(key, held.clone());
        }
        held
    }

    /// `x \in list`, without a search where `x` is known to be drawn from it.
    fn ask_list(&mut self, x: Handle, list: Handle, asked: &mut Asked) -> Result<bool, Error> {
        match &mut asked.drawn {
            Some(drawn) if (drawn.list, drawn.element) == (list, x) => {
                if !drawn.searched {
                    #[cfg(test)]
                    tests::SEARCHES.with(|count| count.set(count.get() + 1));
                    drawn.searched = self.member(x, list)?;
                }
                Ok(drawn.searched)
            }
            _ => self.member(x, list),
        }
    }

    /// [`Self::member_of_built`] of a part that was not asked before.
    fn ask(
        &mut self,
        code: &Code,
        x: Handle,
        set: &Rc<Built>,
        asked: &mut Asked,
    ) -> Result<bool, Error> {
        let tlc = self.heap.store().semantics().tlc_comparisons;
        let held = match &**set {
            Built::Value(value) => self.ask_list(x, *value, asked)?,
            Built::Undecided(e) | Built::NoSet(e) => return Err(e.clone()),
            Built::Kept(node, value) => match code.nodes.get(*node as usize) {
                Some(Node::Lazy { .. }) => self.member_lazy(code, x, *node)?,
                _ => self.member_kept(code, x, *node, *value)?,
            },
            Built::Op(op, a, b) if !tlc => {
                let decides = *op == SetOp::Cup;
                let mut open = Open::default();
                let left = |m: &mut Self| m.member_of_built(code, x, a, asked);
                match self.kleene_try(&mut open, left) {
                    Err(e) if decides && crate::eq3::is_typed(&e) => {
                        return if self.member_of_built(code, x, b, asked)? {
                            Ok(true)
                        } else {
                            Err(e)
                        };
                    }
                    Err(e) => return Err(e),
                    Ok(Some(held)) if held == decides => return Ok(decides),
                    Ok(_) => {}
                }
                let right = |m: &mut Self| {
                    m.member_of_built(code, x, b, asked)
                        .map(|held| held != (*op == SetOp::Minus))
                };
                if self.kleene_try(&mut open, right)? == Some(decides) {
                    return Ok(decides);
                }
                return open.error().map_or(Ok(!decides), Err);
            }
            Built::Op(op, a, b) => {
                let left = self.member_of_built(code, x, a, asked)?;
                match op {
                    SetOp::Cup if left => true,
                    SetOp::Cap | SetOp::Minus if !left => false,
                    SetOp::Cup | SetOp::Cap => self.member_of_built(code, x, b, asked)?,
                    SetOp::Minus => !self.member_of_built(code, x, b, asked)?,
                }
            }
            Built::Filter(node, domain) => {
                if code.kept_filters.contains(node) || self.left_empty(code, *node) {
                    return Err(Error::unsupported(super::EMPTY_FILTER_REUSED));
                }
                let Some(Node::Filter { bind, pred, .. }) = code.nodes.get(*node as usize) else {
                    return Err(Error::internal("a lazy filter without its node"));
                };
                if tlc {
                    return Ok(self.member_of_built(code, x, domain, asked)?
                        && self.filter_pred(code, bind, *pred, x)?);
                }
                return self.kleene_and(
                    &mut |m| m.member_of_built(code, x, domain, asked),
                    &mut |m| m.filter_pred(code, bind, *pred, x),
                );
            }
            Built::Functions(domain, range) => {
                // Only a value that is no function needs the range as a value.
                let values = self.fcn_set_values(x, *domain, &mut |m| {
                    let range = m.listed(code, range, &mut Listed::new())?;
                    m.eval_component_value(range)
                })?;
                let Some(values) = values else {
                    return Ok(false);
                };
                let mut held = true;
                for (i, &value) in values.iter().enumerate() {
                    if !self.member_of_built(code, value, range, asked)? {
                        held = false;
                        if self.values_move(x) {
                            self.try_rest(&values[i + 1..], |m, value| {
                                m.member_of_built(code, value, range, asked)
                            })?;
                        }
                        break;
                    }
                }
                held
            }
            // `UnionValue.member` asks the sets in TLC's order, which decides
            // between TRUE and an error.
            Built::Union(sets) => {
                let (mut found, mut failed) = (false, None);
                for s in sets {
                    match self.member_of_built(code, x, s, asked) {
                        Ok(held) => found |= held,
                        Err(e) => failed = failed.or(Some(e)),
                    }
                }
                match failed {
                    None => found,
                    Some(e) if !found => return Err(e),
                    Some(_) => return Err(Error::unsupported(super::UNION_PART_UNTESTED)),
                }
            }
        };
        Ok(held)
    }
}

#[cfg(test)]
#[path = "eval_lazy_tests.rs"]
mod tests;
