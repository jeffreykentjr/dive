//! Membership in a set that TLC keeps lazy.
//!
//! TLC and the independent evaluator evaluate every operand of such a set
//! once, also one that the answer does not need, and then ask the operands.
//! [`Built`] is that value. In the default profile the answers are combined
//! strong-Kleene (ADR 0172), so an operand that is no set, or whose identity
//! TLA+ leaves open, does not change an answer that another one decides.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::{Machine, Open, eval_err};
use crate::Error;
use crate::compare::{self, Shape};
use crate::handle::{Handle, Tag};
use crate::heap::{ENUMERATED_FUNCTION, ENUMERATED_NO_SET, MAX_ENUMERATE};
use crate::node::Kind;
use crate::plan::{Arith, Bind, Code, Node, P, SetOp};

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

/// The answers for the parts of a set that stand in it more than once.
type Asked = HashMap<(*const Built, Handle), Result<bool, Error>>;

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

/// The kind of a value whose evaluation cannot fail.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sure {
    Bool,
    Int,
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
        self.member_of_built(code, x, set, &mut Asked::new())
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
                let domain = self.built(code, bind.domain, shared)?;
                if !tlc && !code.lazy_filters.contains(&set) {
                    self.check_filter(code, bind, *pred, &domain)?;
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
            _ => match self.eval(code, set) {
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
                let integers = !bind.tuple && self.integers(&domain);
                if self.surely(code, *pred, bind, integers) == Some(Sure::Bool)
                    || !matches!(self.listing(&domain, &mut Listings::new()), Listing::Listed)
                {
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

    /// Evaluates the condition of a filter on every element of its domain, as
    /// TLC does when it can list the domain, so that a condition without a
    /// value stops the run although the element asked about decides. A
    /// condition that is surely a Boolean needs no evaluation, which keeps a
    /// large interval cheap. An open comparison stops nothing here: the
    /// membership test meets it where the answer depends on it.
    fn check_filter(
        &mut self,
        code: &Code,
        bind: &Bind,
        pred: P,
        domain: &Rc<Built>,
    ) -> Result<(), Error> {
        let integers = !bind.tuple && self.integers(domain);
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
                let drawn = whole
                    || self.kleene_try(&mut open, |m| m.member_of(code, e, domain))? != Some(false);
                if drawn {
                    self.kleene_try(&mut open, |m| m.filter_pred(code, bind, pred, e))?;
                }
                if self.thunks_released(forced) {
                    self.heap.rollback(before);
                }
            }
        }
        Ok(())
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

    /// Whether every element of `set` is an integer, from its parts.
    fn integers(&self, set: &Rc<Built>) -> bool {
        self.integers_in(set, &mut HashMap::new())
    }

    fn integers_in(&self, set: &Rc<Built>, known: &mut HashMap<*const Built, bool>) -> bool {
        if let Some(&held) = known.get(&Rc::as_ptr(set)) {
            return held;
        }
        let held = match &**set {
            Built::Value(value) | Built::Kept(_, value) => match self.heap.kind(*value) {
                Some(Kind::Interval | Kind::Nat | Kind::Int) => true,
                Some(Kind::Set) => {
                    let elements = self.heap.view(*value).data;
                    elements.len() <= SMALL_SET && elements.iter().all(|e| e.as_int().is_some())
                }
                _ => false,
            },
            Built::Op(SetOp::Cup, a, b) => self.integers_in(a, known) && self.integers_in(b, known),
            Built::Op(SetOp::Cap, a, b) => self.integers_in(a, known) || self.integers_in(b, known),
            Built::Op(SetOp::Minus, a, _) | Built::Filter(_, a) => self.integers_in(a, known),
            Built::Undecided(_) | Built::NoSet(_) | Built::Functions(..) | Built::Union(_) => false,
        };
        known.insert(Rc::as_ptr(set), held);
        held
    }

    /// The kind of the value of `p` for every element that `bind` binds, when
    /// its evaluation cannot fail; `integers` when these elements are
    /// integers.
    fn surely(&self, code: &Code, p: P, bind: &Bind, integers: bool) -> Option<Sure> {
        let sure = |p: P| self.surely(code, p, bind, integers);
        let both = |a: P, b: P, kind: Sure| sure(a) == Some(kind) && sure(b) == Some(kind);
        let of = |value: Handle| {
            if value.as_int().is_some() {
                Some(Sure::Int)
            } else {
                (value.tag() == Tag::Bool).then_some(Sure::Bool)
            }
        };
        match code.nodes.get(p as usize)? {
            Node::Const(value) => of(*value),
            Node::Slot(slot) if bind.slots.contains(slot) => integers.then_some(Sure::Int),
            Node::Slot(slot) => of(self.slot(*slot)),
            Node::Var(i) => of(*self.s0.get(usize::from(*i))?),
            Node::Not(a) => (sure(*a) == Some(Sure::Bool)).then_some(Sure::Bool),
            Node::And(parts) | Node::Or(parts) => parts
                .iter()
                .all(|&part| sure(part) == Some(Sure::Bool))
                .then_some(Sure::Bool),
            Node::Implies(a, b) | Node::Equiv(a, b) => {
                both(*a, *b, Sure::Bool).then_some(Sure::Bool)
            }
            Node::Cmp(_, a, b) => both(*a, *b, Sure::Int).then_some(Sure::Bool),
            Node::Eq(a, b) | Node::Neq(a, b) => {
                (both(*a, *b, Sure::Int) || both(*a, *b, Sure::Bool)).then_some(Sure::Bool)
            }
            Node::Arith(Arith::Add | Arith::Sub | Arith::Mul, a, b) => {
                both(*a, *b, Sure::Int).then_some(Sure::Int)
            }
            Node::Arith(Arith::Div | Arith::Mod, a, b) => {
                let divisor = match code.nodes.get(*b as usize) {
                    Some(Node::Const(value)) => value.as_int(),
                    _ => None,
                };
                (sure(*a) == Some(Sure::Int) && divisor.is_some_and(|d| d > 0)).then_some(Sure::Int)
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
                .and_then(|range| compare::functions_shape(&self.heap, *domain, range)),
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
        if shared && let Some(held) = asked.get(&key) {
            return held.clone();
        }
        let held = self.ask(code, x, set, asked);
        if shared {
            asked.insert(key, held.clone());
        }
        held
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
            Built::Value(value) => self.member(x, *value)?,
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
                for value in values {
                    if !self.member_of_built(code, value, range, asked)? {
                        held = false;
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
