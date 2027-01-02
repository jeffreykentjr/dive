//! Questions about a set too large to build.
//!
//! An operator builds its set operands. When a build is refused for its size
//! ([`Error::too_large`]), the operators here answer from the set's
//! expression instead: they visit its elements one at a time and free each
//! one after its visit. A set that can be built never comes here, so its
//! result, its errors and its memo sites are those of the ordinary evaluation.
//!
//! Only two forms of set are answered this way ([`Machine::form`]): a set of
//! functions, records, tuples, subsets or numbers whose parts are finite sets
//! with a value, and a filter of such a set, to any depth. Any other set too
//! large to build is refused: one operand of `\cup`, `\cap`, `\` or `UNION`
//! can decide a question while TLC stops at an error of the other.
//!
//! The element that decides does not end the visit while an expression of the
//! set could still fail on a later one ([`Rest`]): TLC evaluates all of the
//! set and reports that error. Only a set of more elements than TLC builds
//! ([`SetLimit::shown`]) is left at that number.
//!
//! [`SetLimit::shown`]: crate::heap::SetLimit::shown

use std::rc::Rc;

use super::lazy::Built;
use super::{Decided, Machine, Open, Unit};
use crate::Error;
use crate::compare::{self, Shape};
use crate::handle::Handle;
use crate::heap::{Cursor, MAX_ENUMERATE, MAX_SUBSET_BASE};
use crate::kept::{Claim, Kept};
use crate::node::Kind;
use crate::plan::{Bind, Code, Node, P, SetOp};
use dive_value::sortable::SortOrder;

/// The most compound elements counted by a `Cardinality`.
const MAX_COUNT: usize = 1 << 28;

/// Nesting of set expressions followed.
const MAX_DEPTH: u8 = 64;

/// What a visitor of a set's elements asks for next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Visit {
    /// The next element; this one, and all built since, may be freed.
    Next,
    /// The next element; this one, or a value built from it, is kept.
    Keep,
    /// No more elements.
    Stop,
    /// As [`Visit::Stop`], by a visitor that cannot fail on another element.
    Settled,
}

/// What a visit of a set's elements must guarantee.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Need {
    /// Every element at least once, in any order, up to the first that
    /// decides, where TLC stops too: `S \subseteq T` evaluates a filter `S`
    /// no further. A powerset too wide to list whole is searched too.
    First,
    /// As [`Need::First`] for a question before which TLC builds the set.
    Some,
    /// Every element exactly once, in any order.
    Once,
    /// Every element exactly once, in canonical order.
    Ordered,
}

type Visitor<'a> = &'a mut dyn FnMut(&mut Machine, Handle) -> Result<Visit, Error>;

/// A visit of the elements of an expression that can fail. Once the visitor
/// has its answer, the others are still evaluated, up to `most` of the set.
struct Rest {
    answered: bool,
    seen: usize,
    most: usize,
    /// How many more elements the evaluations of those may try, once one has.
    left: Option<usize>,
}

impl Rest {
    fn new(most: usize) -> Self {
        Self {
            answered: false,
            seen: 0,
            most,
            left: None,
        }
    }

    /// An element of the set.
    fn element(&mut self, m: &mut Machine, e: Handle, visit: Visitor<'_>) -> Result<Visit, Error> {
        self.seen += 1;
        let next = if self.answered {
            if m.among_permuted {
                let mut decided = m.decided();
                decided.left = self.left.unwrap_or(decided.left);
                m.attempt(&mut decided, |m| visit(m, e))?;
                self.left = Some(decided.left);
            }
            Visit::Next
        } else {
            visit(m, e)?
        };
        // The answer may be the element. The elements left may still fail the
        // predicate of a filter.
        let next = if matches!(next, Visit::Stop | Visit::Settled) {
            self.answered = true;
            Visit::Keep
        } else {
            next
        };
        Ok(if self.answered && self.seen > self.most {
            Visit::Stop
        } else {
            next
        })
    }
}

/// How [`Machine::subseteq_large`] tests an element.
#[derive(Debug)]
enum Tested {
    /// In a value.
    Value(Handle),
    /// By the predicates of a filter.
    Filter(Rc<Built>),
}

/// The visitor of a set whose question is answered already.
#[allow(clippy::unnecessary_wraps, reason = "a `Visitor`")]
fn answered(_: &mut Machine, _: Handle) -> Result<Visit, Error> {
    Ok(Visit::Settled)
}

/// The elements of one bound group, or its domain's expression when the
/// domain is too large to list.
enum Source {
    Listed(Vec<Handle>),
    Expression(P),
}

pub(super) fn unlisted() -> Error {
    Error::too_large("listing a set too large to build")
}

impl Machine {
    /// Visits the elements of the set expression `p` without building the
    /// set. `false` when the visitor stopped.
    ///
    /// # Errors
    /// An evaluation error on the way, or [`Error::too_large`] when the
    /// expression cannot be visited as `need` asks.
    pub(crate) fn each_element(
        &mut self,
        code: &Code,
        p: P,
        need: Need,
        visit: Visitor<'_>,
    ) -> Result<bool, Error> {
        if self.form(code, p)?.is_none() {
            return Err(unlisted());
        }
        self.each_element_at(code, p, need, 0, visit)
    }

    /// The shape of the set `p` when it has one of the forms that may be
    /// visited in place of a build, and `None` for any other set. The parts
    /// it is written with have been evaluated, are sets and are finite; what
    /// can still fail is the predicate of a filter, which the visit finds.
    fn form(&mut self, code: &Code, p: P) -> Result<Option<Shape>, Error> {
        let Some(leaf) = self.visited(code, p) else {
            return Ok(None);
        };
        Ok(self
            .part(code, leaf)?
            .and_then(|set| compare::set_shape(&self.heap, set)))
    }

    /// What the filter `p` filters at its bottom, or `p` itself, when that is
    /// a value, an interval or a set of functions, records, tuples or subsets.
    /// `None` when evaluating `p` again could have an effect again.
    fn visited(&self, code: &Code, mut p: P) -> Option<P> {
        if code.effects.contains(&p) {
            return None;
        }
        for _ in 0..MAX_DEPTH {
            p = match code.nodes.get(p as usize)? {
                Node::Lazy { slot, body } if self.slot(*slot).is_empty() => *body,
                Node::Spec(body) | Node::Memo { body, .. } => *body,
                Node::Filter { bind, .. } if self.kept_value(code, p).is_none() => bind.domain,
                Node::Const(_)
                | Node::Slot(_)
                | Node::Lazy { .. }
                | Node::Var(_)
                | Node::Primed(_)
                | Node::Range(..)
                | Node::Filter { .. }
                | Node::FcnSet(..)
                | Node::RecSet(..)
                | Node::Product(_)
                | Node::Powerset(_) => return Some(p),
                _ => return None,
            };
        }
        None
    }

    /// The value of `p`, or `None` when it has none or is too large.
    fn part(&mut self, code: &Code, p: P) -> Result<Option<Handle>, Error> {
        match self.eval(code, p) {
            Ok(value) => Ok(Some(value)),
            Err(e) if e.kind() == crate::ErrorKind::Stop || e.is_no_room() => Err(e),
            Err(_) => Ok(None),
        }
    }

    /// The set `p` when it can be built, is finite and TLC cannot fail to
    /// build it.
    fn settled(&mut self, code: &Code, p: P) -> Result<Option<(Handle, Shape)>, Error> {
        if code.effects.contains(&p) || !self.built_as_tlc_does(code, p) {
            return Ok(None);
        }
        let set = match self.eval_norm(code, p) {
            Ok(set) => set,
            Err(e) if e.kind() == crate::ErrorKind::Stop || e.is_no_room() => return Err(e),
            Err(_) => return Ok(None),
        };
        Ok(compare::set_shape(&self.heap, set).map(|shape| (set, shape)))
    }

    /// Whether the value of `p` shows every error of TLC's. Under its
    /// comparisons, a union, intersection or difference that TLC keeps lazy
    /// can hide one.
    fn built_as_tlc_does(&self, code: &Code, p: P) -> bool {
        !self.heap.store().semantics().tlc_comparisons
            || !code.lazy_sets.contains(&p)
            || self.visited(code, p).is_some()
    }

    fn each_element_at(
        &mut self,
        code: &Code,
        p: P,
        need: Need,
        depth: u8,
        visit: Visitor<'_>,
    ) -> Result<bool, Error> {
        if depth >= MAX_DEPTH {
            return Err(unlisted());
        }
        let depth = depth + 1;
        let mut rest = Rest::new(if need == Need::First {
            0
        } else {
            self.heap.set_limit.shown
        });
        match code.nodes.get(p as usize) {
            Some(Node::Lazy { slot, body }) if self.slot(*slot).is_empty() => {
                self.each_element_at(code, *body, need, depth, visit)
            }
            Some(Node::Scope { reset, body }) => {
                for &s in reset {
                    self.set_slot(s, Handle::EMPTY);
                }
                self.each_element_at(code, *body, need, depth, visit)
            }
            // The elements are asked for here, so a search of them is not
            // ahead of TLC's.
            Some(Node::Spec(body)) => self
                .each_element_at(code, *body, need, depth, visit)
                .map_err(super::speculative),
            Some(Node::Memo { body, .. }) => self.each_element_at(code, *body, need, depth, visit),
            Some(Node::Filter { bind, pred, subset }) => {
                if let Some((cursor, base)) = self.subset_cursor(code, *subset)? {
                    let limit = "enumerating a set of more than 2^31 - 1 elements";
                    return self.each_of(cursor, base, u64::MAX, limit, visit);
                }
                if let Some(set) = self.kept(code, p)? {
                    return self.each_member(set, need, visit);
                }
                let known = code.left.get(&p);
                if known.is_some_and(|k| k.is_large()) {
                    rest.most = 0;
                }
                self.each_filtered(code, bind, *pred, need, depth, &mut rest, visit)?;
                if rest.answered
                    && rest.seen > self.heap.set_limit.shown
                    && let Some(known) = known
                {
                    known.set_large();
                }
                Ok(!rest.answered)
            }
            _ => {
                let set = self.eval(code, p)?;
                self.each_member(set, need, visit)
            }
        }
    }

    /// Visits the elements of a filter, until `rest` ends it.
    #[allow(clippy::too_many_arguments, reason = "a filter and its visit")]
    fn each_filtered(
        &mut self,
        code: &Code,
        bind: &Bind,
        pred: P,
        need: Need,
        depth: u8,
        rest: &mut Rest,
        visit: Visitor<'_>,
    ) -> Result<bool, Error> {
        self.each_element_at(code, bind.domain, need, depth, &mut |m, e| {
            m.bind_one(bind, e)?;
            if m.eval_bool(code, pred)? {
                rest.element(m, e, visit)
            } else {
                Ok(Visit::Next)
            }
        })
    }

    /// The elements of a filter that has at most [`SetLimit::shown`], or
    /// `None` for a larger one, which is then `known` to be.
    ///
    /// [`SetLimit::shown`]: crate::heap::SetLimit::shown
    fn few_elements(
        &mut self,
        code: &Code,
        bind: &Bind,
        pred: P,
        known: &Kept,
    ) -> Result<Option<Handle>, Error> {
        let room = self.heap.room();
        let most = self.heap.set_limit.shown;
        let (mut out, mut rest) = (Vec::new(), Rest::new(most));
        self.each_filtered(
            code,
            bind,
            pred,
            Need::Ordered,
            0,
            &mut rest,
            &mut |m, e| {
                if out.len() == most {
                    return Ok(Visit::Settled);
                }
                m.heap.keep(&room, &mut out, e)?;
                Ok(Visit::Keep)
            },
        )?;
        if rest.answered {
            known.set_large();
            return Ok(None);
        }
        self.heap.build_sorted(&out).map(Some)
    }

    /// Visits the elements of the set value `set` in canonical order.
    fn each_member(&mut self, set: Handle, need: Need, visit: Visitor<'_>) -> Result<bool, Error> {
        // Nothing is said here about an infinite set: the refusal stands.
        if compare::class(&self.heap, set) == compare::Class::Set && !self.heap.is_finite(set) {
            return Err(unlisted());
        }
        let mut left = u64::MAX;
        let mut limit = "enumerating a set of more than 2^31 - 1 elements";
        if self
            .heap
            .listed_size(set, 0)
            .is_some_and(|n| n > MAX_ENUMERATE as u128)
        {
            left = left.min(self.opts.search_limit);
            if let Some(searches) = &mut self.searches {
                searches.begun += 1;
            }
        }
        let cursor = if let Some(cursor) = self.wide_powerset(set, need)? {
            limit = "enumerating SUBSET of a set of more than 24 elements";
            cursor
        } else {
            self.work_cursor(set)?
        };
        self.each_of(cursor, set, left, limit, visit)
    }

    /// Visits what `cursor` lists, at most `left` elements. `set` holds the
    /// values that they hold.
    fn each_of(
        &mut self,
        cursor: Cursor,
        set: Handle,
        left: u64,
        limit: &str,
        visit: Visitor<'_>,
    ) -> Result<bool, Error> {
        let outer = std::mem::replace(&mut self.among_permuted, false);
        let moves = self.order_moves(&[set]);
        let result = self.each_listed(cursor, set, moves, left, limit, visit);
        self.among_permuted = outer;
        result
    }

    /// [`Self::each_of`]. Where the order of the elements `moves`, the visitor
    /// also gets those after the one it stopped at ([`Self::attempt`]). There
    /// may be more than can be tried in each state; past the number that is
    /// listed at once, the reduction is refused instead.
    fn each_listed(
        &mut self,
        mut cursor: Cursor,
        set: Handle,
        moves: bool,
        mut left: u64,
        limit: &str,
        visit: Visitor<'_>,
    ) -> Result<bool, Error> {
        let mut decided: Option<Decided> = None;
        loop {
            let before = self.heap.mark();
            let forced = self.thunk_mark();
            let Some(e) = self.work_next(&mut cursor)? else {
                return Ok(decided.is_none());
            };
            if decided.is_none() && left == 0 {
                self.note_search(set);
                return Err(Error::too_large(limit));
            }
            left = left.saturating_sub(1);
            self.charge(1)?;
            // An evaluation in the visitor visits sets of its own.
            self.among_permuted = moves;
            if let Some(decided) = &mut decided {
                self.attempt(decided, |m| visit(m, e))?;
                if self.thunks_released(forced) {
                    self.heap.rollback(before);
                }
                continue;
            }
            match visit(self, e)? {
                Visit::Stop if moves => decided = Some(self.decided()),
                Visit::Stop | Visit::Settled => return Ok(false),
                Visit::Keep => {}
                Visit::Next => {
                    if self.thunks_released(forced) {
                        self.heap.rollback(before);
                    }
                }
            }
        }
    }

    /// Keeps `set` when its search, which found no element that decides, is the
    /// first one.
    fn note_search(&mut self, set: Handle) {
        if !matches!(&self.searches, Some(searches) if searches.begun == 1) {
            return;
        }
        let Some(printer) = self.heap.store().printer().cloned() else {
            return;
        };
        let (names, draw) = (&printer.names, crate::print::Conversion::Draw);
        let value = crate::print::to_value(&mut self.heap, names, set, printer.ctx, draw);
        if let Some(searches) = &mut self.searches {
            searches.first = value.ok();
        }
    }

    /// A cursor over a powerset too wide to list whole, for a search a
    /// first witness ends.
    fn wide_powerset(&mut self, set: Handle, need: Need) -> Result<Option<Cursor>, Error> {
        if need > Need::Some || self.heap.kind(set) != Some(Kind::Subset) {
            return Ok(None);
        }
        let base = self.heap.view(set).data[0];
        if self.written(base).is_some()
            || self
                .heap
                .listed_size(base, 0)
                .is_none_or(|n| n <= MAX_SUBSET_BASE as u128)
        {
            return Ok(None);
        }
        let base = self.work_norm(base)?;
        Ok(Some(Cursor::subsets(self.work_elements(base)?)))
    }

    /// Runs `visit` under every binding of `binds`, the first variable
    /// fastest, listing only the domains that can be listed. `false` when it
    /// stopped.
    pub(crate) fn each_binding(
        &mut self,
        code: &Code,
        binds: &[Bind],
        visit: &mut dyn FnMut(&mut Self) -> Result<Visit, Error>,
    ) -> Result<bool, Error> {
        // The caller has evaluated the domains once.
        if binds.iter().any(|b| code.effects.contains(&b.domain)) {
            return Err(unlisted());
        }
        let unbuilt = self.unbuilt_domains() && !crate::eq3::reading_active();
        let mut units = Vec::new();
        for (bi, bind) in binds.iter().enumerate() {
            let at = |unit: Unit| Unit { bind: bi, ..unit };
            let listed = if self.large.contains(&bind.domain) {
                Err(unlisted())
            } else {
                self.units_as(code, std::slice::from_ref(bind), unbuilt)
            };
            match listed {
                Ok(listed) => units.extend(
                    listed
                        .into_iter()
                        .map(|(unit, elems)| (at(unit), Source::Listed(elems))),
                ),
                Err(e) if e.is_too_large() => {
                    if self.form(code, bind.domain)?.is_none() {
                        return Err(e);
                    }
                    self.note_large(bind.domain);
                    let width = if bind.tuple { 1 } else { bind.slots.len() };
                    units.extend((0..width).map(|vi| {
                        let unit = Unit {
                            bind: bi,
                            var: (!bind.tuple).then_some(vi),
                        };
                        (unit, Source::Expression(bind.domain))
                    }));
                }
                Err(e) => return Err(e),
            }
        }
        if units
            .iter()
            .any(|(_, source)| matches!(source, Source::Listed(elems) if elems.is_empty()))
        {
            // TLC lists every domain before the first binding.
            for (_, source) in &units {
                if let Source::Expression(p) = source {
                    self.each_element(code, *p, Need::Some, &mut answered)?;
                }
            }
            return Ok(true);
        }
        Ok(!matches!(
            self.each_unit(code, binds, &units, visit)?,
            Visit::Stop | Visit::Settled
        ))
    }

    fn each_unit(
        &mut self,
        code: &Code,
        binds: &[Bind],
        units: &[(Unit, Source)],
        visit: &mut dyn FnMut(&mut Self) -> Result<Visit, Error>,
    ) -> Result<Visit, Error> {
        let Some(((unit, source), inner)) = units.split_last() else {
            self.charge(1)?;
            return visit(self);
        };
        let mut kept = Visit::Next;
        let mut one = |m: &mut Self, e: Handle| {
            m.bind_unit(binds, *unit, e)?;
            let next = m.each_unit(code, binds, inner, visit)?;
            if next == Visit::Keep {
                kept = Visit::Keep;
            }
            Ok(next)
        };
        match source {
            Source::Listed(elems) => {
                for (i, &e) in elems.iter().enumerate() {
                    if one(self, e)? == Visit::Stop {
                        if self.order_moves(elems) {
                            self.try_rest(&elems[i + 1..], one)?;
                        }
                        return Ok(Visit::Stop);
                    }
                }
            }
            Source::Expression(p) => {
                if !self.each_element(code, *p, Need::Once, &mut one)? {
                    return Ok(Visit::Stop);
                }
            }
        }
        Ok(kept)
    }

    /// `x = y` of two set expressions when building one was `refused`: the
    /// elements of the one that cannot be built are compared with the other
    /// set, up to the first that is not in it.
    pub(super) fn eq_large(
        &mut self,
        code: &Code,
        a: P,
        b: P,
        refused: Error,
    ) -> Result<bool, Error> {
        if a == b && !self.heap.store().semantics().tlc_comparisons {
            self.each_element(code, a, Need::Some, &mut answered)?;
            return Ok(true);
        }
        // Build first the side that was not refused before, or a literal, so
        // that the large one is not built again to be refused.
        let literal = matches!(
            code.nodes.get(a as usize),
            Some(Node::Const(_) | Node::SetEnum(_))
        );
        let left_large = self.large.contains(&a) || !(literal || self.large.contains(&b));
        let sides = if left_large {
            [(a, b), (b, a)]
        } else {
            [(b, a), (a, b)]
        };
        for (large, other) in sides {
            let Some((other, shape)) = self.settled(code, other)? else {
                continue;
            };
            // No comparison of an element with one of the other set can fail.
            if !self
                .form(code, large)?
                .is_some_and(|large| large.unifies(shape))
            {
                return Err(refused);
            }
            self.note_large(large);
            let elems = self.work_elements(other)?;
            let mut found = 0usize;
            let same = self.each_element(
                code,
                large,
                if elems.is_empty() {
                    Need::Some
                } else {
                    Need::Once
                },
                &mut |m, e| {
                    if found == elems.len() || !m.member(e, other)? {
                        return Ok(Visit::Settled);
                    }
                    found += 1;
                    Ok(Visit::Next)
                },
            )?;
            return Ok(same && found == elems.len());
        }
        Err(refused)
    }

    /// `a = b` when one is the empty set and the other a filter of a domain
    /// too large to list, which is visited: building it first could take
    /// gigabytes. `None` for any other operands.
    pub(super) fn equals_empty(&mut self, code: &Code, a: P, b: P) -> Result<Option<bool>, Error> {
        let empty = |m: &Self, p: P| match code.nodes.get(p as usize) {
            Some(&Node::Const(h)) => {
                m.heap.kind(h) == Some(Kind::Set) && m.heap.view(h).data.is_empty()
            }
            Some(Node::SetEnum(items)) => items.is_empty(),
            _ => false,
        };
        let set = if empty(self, b) {
            a
        } else if empty(self, a) {
            b
        } else {
            return Ok(None);
        };
        let Some((size, numbers)) = self.filtered_size(code, set)? else {
            return Ok(None);
        };
        let limit = self.heap.set_limit;
        let most = if numbers { limit.scalars } else { limit.listed };
        if size <= most as u128 {
            return Ok(None);
        }
        if self.form(code, set)?.is_none() {
            return Ok(None);
        }
        let few = std::mem::replace(&mut self.few, true);
        let equal = self.each_element(code, set, Need::Some, &mut answered);
        self.few = few;
        equal.map(Some)
    }

    /// Whether `p` is a filter of a set of functions, records, tuples or
    /// subsets too large to list. TLC keeps such a filter as its definition,
    /// so a question about given elements is asked of that. It builds a
    /// filter of numbers, and so does the core, whatever the question: an
    /// error of the predicate is found on whichever element raises it.
    pub(super) fn filters_large(&mut self, code: &Code, p: P) -> Result<bool, Error> {
        let limit = self.heap.set_limit.listed as u128;
        Ok(self
            .filtered_size(code, p)?
            .is_some_and(|(size, numbers)| !numbers && size > limit))
    }

    /// The size of the domain at the bottom of the filter `p`, and whether
    /// TLC lists it, so that it builds the filter: any but a set of functions,
    /// records, tuples or subsets.
    fn filtered_size(&mut self, code: &Code, p: P) -> Result<Option<(u128, bool)>, Error> {
        if self.fuel != u64::MAX {
            return Ok(None);
        }
        let Some(domain) = self.filtered_domain(code, p) else {
            return Ok(None);
        };
        let Some(domain) = self.part(code, domain)? else {
            return Ok(None);
        };
        let numbers = !matches!(
            self.heap.kind(domain),
            Some(Kind::FcnSet | Kind::RecSet | Kind::Product | Kind::Subset)
        );
        Ok(self.heap.listed_size(domain, 0).map(|size| (size, numbers)))
    }

    /// Whether `p` is a set of functions, records, tuples or subsets, or a
    /// filter of one, large enough that listing it first costs much more than
    /// visiting its elements. TLC lists none.
    pub(super) fn streams(&mut self, code: &Code, p: P) -> Result<bool, Error> {
        if self.fuel != u64::MAX || self.debugger.is_some() {
            return Ok(false);
        }
        let Some((domain, _)) = self.bottom(code, p) else {
            return Ok(false);
        };
        let Some(domain) = self.part(code, domain)? else {
            return Ok(false);
        };
        Ok(matches!(
            self.heap.kind(domain),
            Some(Kind::FcnSet | Kind::RecSet | Kind::Product | Kind::Subset)
        ) && self
            .heap
            .listed_size(domain, 0)
            .is_some_and(|n| n > self.heap.set_limit.streamed as u128))
    }

    /// `p` without the nodes that only delay or remember its value.
    fn unwrapped(&self, code: &Code, mut p: P) -> P {
        for _ in 0..MAX_DEPTH {
            p = match code.nodes.get(p as usize) {
                Some(Node::Lazy { slot, body }) if self.slot(*slot).is_empty() => *body,
                Some(Node::Spec(body) | Node::Memo { body, .. }) => *body,
                _ => return p,
            };
        }
        p
    }

    /// The domain at the bottom of the filter `p`, when it is written as a
    /// set of functions, records, tuples or subsets.
    fn filtered_domain(&self, code: &Code, p: P) -> Option<P> {
        self.bottom(code, p)
            .and_then(|(domain, filtered)| filtered.then_some(domain))
    }

    /// The set of functions, records, tuples or subsets that `p` is or
    /// filters, and whether it filters it.
    fn bottom(&self, code: &Code, p: P) -> Option<(P, bool)> {
        if code.effects.contains(&p) {
            return None;
        }
        let (mut p, mut filtered) = (p, false);
        for _ in 0..MAX_DEPTH {
            p = match code.nodes.get(p as usize)? {
                Node::Lazy { slot, body } if self.slot(*slot).is_empty() => *body,
                Node::Spec(body) | Node::Memo { body, .. } => *body,
                Node::Filter { bind, .. } => {
                    if self.kept_value(code, p).is_some() {
                        return None;
                    }
                    filtered = true;
                    bind.domain
                }
                Node::Const(_)
                | Node::FcnSet(..)
                | Node::RecSet(..)
                | Node::Product(_)
                | Node::Powerset(_) => return Some((p, filtered)),
                _ => return None,
            };
        }
        None
    }

    /// Whether the closed set `p` filters more elements than a set the core
    /// lists has.
    pub(crate) fn filters_many(&mut self, code: &Code, p: P) -> bool {
        let (mut p, mut filtered) = (p, false);
        for _ in 0..MAX_DEPTH {
            p = match code.nodes.get(p as usize) {
                Some(Node::Lazy { slot, body }) if self.slot(*slot).is_empty() => *body,
                Some(Node::Scope { body, .. } | Node::Spec(body) | Node::Memo { body, .. }) => {
                    *body
                }
                Some(Node::Filter { bind, .. }) => {
                    filtered = true;
                    bind.domain
                }
                Some(
                    Node::Const(_)
                    | Node::Range(..)
                    | Node::FcnSet(..)
                    | Node::RecSet(..)
                    | Node::Product(_)
                    | Node::Powerset(_),
                ) if filtered => {
                    return self.eval(code, p).is_ok_and(|domain| {
                        self.heap
                            .listed_size(domain, 0)
                            .is_some_and(|n| n > self.heap.set_limit.listed as u128)
                    });
                }
                _ => return false,
            };
        }
        false
    }

    /// The value of the filter `p` left to its uses, when it is built.
    fn kept_value(&self, code: &Code, p: P) -> Option<Handle> {
        if code.left.is_empty() {
            return None;
        }
        code.left.get(&p)?.value(self.heap.store())
    }

    /// The value of the filter `p` when its definition was left to its uses:
    /// the first use that needs all of it builds it for all of them. `None`
    /// for any other filter, one whose value cannot be kept, and while only
    /// a few elements are searched.
    pub(crate) fn kept(&mut self, code: &Code, p: P) -> Result<Option<Handle>, Error> {
        if code.left.is_empty() {
            return Ok(None);
        }
        let Some(kept) = code.left.get(&p) else {
            return Ok(None);
        };
        if self.fuel != u64::MAX || self.heap.speculative || crate::eq3::reading_active() {
            return Ok(kept.value(self.heap.store()));
        }
        let few = self.few;
        if few && kept.is_large() {
            return Ok(kept.value(self.heap.store()));
        }
        let build = loop {
            match kept.claim(self.heap.store()) {
                Claim::Value(set) => return Ok(Some(set)),
                Claim::InPlace => return Ok(None),
                Claim::Build(build) => break build,
                Claim::Wait => self.poll_work()?,
            }
        };
        let Some(Node::Filter { bind, pred, subset }) = code.nodes.get(p as usize) else {
            return Ok(None);
        };
        // As at start-up: calls are answered once, and warnings are the
        // uses' own.
        let calls = self.calls.replace(super::CallCache::default());
        let warned = self.warnings.len();
        let before = self.heap.mark();
        let forced = self.thunk_mark();
        let bound = self.transient_bound;
        self.set_transient_bound(usize::MAX);
        let room = self.heap.room();
        let set = if few {
            self.few_elements(code, bind, *pred, kept)
        } else {
            self.filter(code, bind, *pred, *subset).map(Some)
        };
        let set = set.and_then(|set| {
            let Some(set) = set else {
                return Ok(None);
            };
            // The store's copy takes about as much again.
            let bytes = self.heap.built_since(&room);
            if dive_value::memory_allows(bytes) == Some(false) {
                return Err(Error::no_room());
            }
            self.heap.intern_const(set).map(Some)
        });
        self.set_transient_bound(bound);
        self.calls = calls;
        self.warnings.truncate(warned);
        if self.thunks_released(forced) {
            self.heap.discard(before);
        }
        match set {
            Ok(Some(set)) => {
                build.finish(set, self.heap.store());
                Ok(Some(set))
            }
            Ok(None) => {
                build.stopped();
                Ok(None)
            }
            Err(e) if e.kind() == crate::ErrorKind::Stop => {
                build.stopped();
                Err(e)
            }
            // The visit in its place needs less.
            Err(e) if few && (e.is_too_large() || e.is_no_room()) => {
                build.stopped();
                Ok(None)
            }
            Err(_) => Ok(None),
        }
    }

    /// Remembers that the set `p` was too large to build, so that the next
    /// question about it does not try again first.
    pub(super) fn note_large(&mut self, p: P) {
        const REMEMBERED: usize = 64;
        if self.large.len() < REMEMBERED && !self.large.contains(&p) {
            self.large.push(p);
        }
    }

    /// Whether `x` is in the set `p`, which was too large to build. TLC keeps
    /// a filter of functions, records, tuples or subsets as its definition and
    /// tests `x` alone. It builds a filter of numbers, so all of that is
    /// evaluated.
    pub(super) fn member_large(
        &mut self,
        code: &Code,
        x: Handle,
        p: P,
        refused: Error,
    ) -> Result<bool, Error> {
        if let Some(Node::Powerset(base)) = code.nodes.get(self.unwrapped(code, p) as usize) {
            if compare::class(&self.heap, x) != compare::Class::Set || !self.heap.is_finite(x) {
                return Err(refused);
            }
            let elems = self.work_elements(x)?;
            for (i, &e) in elems.iter().enumerate() {
                if !self.member_large(code, e, *base, refused.clone())? {
                    if self.order_moves(&elems) {
                        self.try_rest(&elems[i + 1..], |m, e| {
                            m.member_large(code, e, *base, refused.clone())
                        })?;
                    }
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        match self.filtered_size(code, p)? {
            Some((_, false)) if self.form(code, p)?.is_some() => {
                let set = self.filter_parts(code, p)?;
                self.member_of(code, x, &set)
            }
            Some((_, true)) => {
                let absent = self.each_element(code, p, Need::Some, &mut |m, e| {
                    Ok(if compare::equals(&m.heap, e, x)? {
                        Visit::Stop
                    } else {
                        Visit::Next
                    })
                })?;
                Ok(!absent)
            }
            _ => Err(refused),
        }
    }

    /// The filter `p` of a set that has a [`Self::form`], for membership tests:
    /// its predicates and the set at its bottom.
    fn filter_parts(&mut self, code: &Code, p: P) -> Result<Rc<Built>, Error> {
        Ok(Rc::new(match code.nodes.get(p as usize) {
            Some(&Node::Lazy { slot, body }) => {
                let value = self.slot(slot);
                if value.is_empty() {
                    return self.filter_parts(code, body);
                }
                if self.heap.store().semantics().tlc_comparisons {
                    Built::Kept(p, value)
                } else {
                    Built::Value(value)
                }
            }
            Some(Node::Spec(body) | Node::Memo { body, .. }) => {
                return self.filter_parts(code, *body);
            }
            Some(Node::Filter { bind, .. }) if self.kept_value(code, p).is_none() => {
                Built::Filter(p, self.filter_parts(code, bind.domain)?)
            }
            _ => Built::Value(self.eval(code, p)?),
        }))
    }

    /// `a \subseteq b` without building either: the elements of `a` are
    /// tested one at a time, up to the first outside `b`, as TLC does.
    ///
    /// # Errors
    /// An evaluation error on the way, or [`Error::too_large`] when a set has
    /// another form.
    pub(super) fn subseteq_large(&mut self, code: &Code, a: P, b: P) -> Result<bool, Error> {
        let part = if self.form(code, a)?.is_some() {
            None
        } else if let Some((set, _)) = self.settled(code, a)? {
            Some(set)
        } else {
            return Err(unlisted());
        };
        if a == b && !self.heap.store().semantics().tlc_comparisons {
            self.each_element(code, a, Need::Some, &mut answered)?;
            return Ok(true);
        }
        let Some(set) = self.tested(code, b)? else {
            return Err(unlisted());
        };
        // `SUBSET s \subseteq SUBSET t` when `s \subseteq t`.
        if let &Tested::Value(set) = &set
            && self.heap.kind(set) == Some(Kind::Subset)
            && let Some((leaf, false)) = self.bottom(code, a)
            && let Some(part) = self.part(code, leaf)?
            && self.heap.kind(part) == Some(Kind::Subset)
        {
            let (part, base) = (self.heap.view(part).data[0], self.heap.view(set).data[0]);
            let part = self.work_norm(part)?;
            let (mut within, mut undecided) = (true, false);
            for e in self.work_elements(part)? {
                match self.member(e, base) {
                    Ok(true) => {}
                    Ok(false) => within = false,
                    Err(e) if crate::eq3::is_open(&e) => undecided = true,
                    Err(e) => return Err(e),
                }
            }
            if !within || !undecided {
                return Ok(within);
            }
        }
        let kleene = self.kleene();
        let mut open = Open::default();
        let mut test = |m: &mut Self, e| {
            let held = |m: &mut Self| match &set {
                Tested::Value(set) => m.member(e, *set),
                Tested::Filter(set) => m.member_of(code, e, set),
            };
            let held = if kleene {
                m.kleene_try(&mut open, held)?
            } else {
                Some(held(m)?)
            };
            Ok(if held == Some(false) {
                Visit::Stop
            } else {
                Visit::Next
            })
        };
        let whole = if let Some(part) = part {
            self.each_member(part, Need::First, &mut test)?
        } else {
            // TLC keeps only a filter of functions, records, tuples or subsets,
            // and builds any other before it compares it.
            let kept = matches!(self.filtered_size(code, a)?, Some((_, false)));
            let need = if kept { Need::First } else { Need::Some };
            self.each_element(code, a, need, &mut test)?
        };
        match open.error() {
            Some(e) if whole => Err(e),
            _ => Ok(whole),
        }
    }

    /// How an element is tested against the set `p`, or `None` when that
    /// could pass over an error of TLC's.
    fn tested(&mut self, code: &Code, p: P) -> Result<Option<Tested>, Error> {
        if matches!(self.filtered_size(code, p)?, Some((_, false))) {
            return match self.form(code, p)? {
                Some(_) => Ok(Some(Tested::Filter(self.filter_parts(code, p)?))),
                None => Ok(None),
            };
        }
        if code.effects.contains(&p) || !self.built_as_tlc_does(code, p) {
            return Ok(None);
        }
        Ok(self
            .part(code, p)?
            .filter(|&set| compare::is_written_set(&self.heap, set))
            .map(Tested::Value))
    }

    /// `CHOOSE bind \in S : body` over a set too large to build: the first
    /// element of `S` in canonical order that satisfies `body`.
    pub(super) fn choose_large(
        &mut self,
        code: &Code,
        bind: &Bind,
        body: P,
    ) -> Result<Option<Handle>, Error> {
        self.note_large(bind.domain);
        let leaf = match self.visited(code, bind.domain) {
            Some(leaf) => self.part(code, leaf)?,
            None => None,
        };
        let ordered = self.heap.store().semantics().tlc_comparisons
            || match leaf {
                Some(set) => crate::mixed::of_set(&self.heap, set)? == SortOrder::Exists,
                None => false,
            };
        let mut found = None;
        self.each_element(code, bind.domain, Need::Ordered, &mut |m, e| {
            m.bind_one(bind, e)?;
            if m.eval_bool(code, body)? {
                if !ordered {
                    return Err(crate::mixed::no_order_large());
                }
                // Refused unless it is first under every permutation, and
                // then no other element can come before it.
                m.settled_large_choice(e)?;
                found = Some(e);
                return Ok(Visit::Settled);
            }
            Ok(Visit::Next)
        })?;
        Ok(found)
    }

    /// [`Self::each_binding`] for a visitor that keeps what it is given,
    /// for as many bindings as a set the core lists has elements.
    pub(super) fn each_kept_binding(
        &mut self,
        code: &Code,
        binds: &[Bind],
        f: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        let room = self.heap.room();
        let mut kept = 0;
        self.each_binding(code, binds, &mut |m| {
            kept += 1;
            if kept > m.heap.set_limit.listed {
                return Err(Error::too_large(
                    "enumerating a set of more than 2^24 elements",
                ));
            }
            m.heap.check_room(&room, 0)?;
            Ok(if f(m)? { Visit::Keep } else { Visit::Stop })
        })
    }

    /// Runs `build`, freeing what it built when it is refused for size.
    pub(super) fn building(
        &mut self,
        build: impl FnOnce(&mut Self) -> Result<Handle, Error>,
    ) -> Result<Handle, Error> {
        let before = self.heap.mark();
        let forced = self.thunk_mark();
        let result = build(self);
        if result
            .as_ref()
            .is_err_and(|e| e.is_too_large() || e.is_no_room())
            && self.thunks_released(forced)
        {
            self.heap.discard(before);
        }
        result
    }

    /// Puts the closed `elems` in canonical order and drops repeated ones, as
    /// [`crate::heap::Heap::sort_distinct`]. Many elements take seconds to
    /// sort, so they are sorted in parts, with a poll of the run's budget
    /// between two.
    pub(super) fn sort_distinct(&mut self, elems: &mut Vec<Handle>) -> Result<(), Error> {
        const PART: usize = 1 << 16;
        let mut merged = Vec::new();
        let bytes = std::mem::size_of_val(elems.as_slice()) as u64;
        if elems.len() <= PART
            || dive_value::memory_allows(bytes) == Some(false)
            || merged.try_reserve_exact(elems.len()).is_err()
        {
            let (Some(&first), Some(&last)) = (elems.first(), elems.last()) else {
                return Ok(());
            };
            return self.heap.stoppable(&[first, last], || {
                self.heap.sort_distinct(elems);
                Ok(())
            });
        }
        for part in elems.chunks_mut(PART) {
            self.poll_work()?;
            part.sort_unstable_by(|&a, &b| self.heap.cmp(a, b));
        }
        let mut ends: Vec<usize> = (PART..elems.len()).step_by(PART).collect();
        ends.push(elems.len());
        while ends.len() > 1 {
            merged.clear();
            let mut start = 0;
            let mut joined = Vec::with_capacity(ends.len().div_ceil(2));
            for pair in ends.chunks(2) {
                let (middle, end) = (pair[0], pair[pair.len() - 1]);
                self.merge(&elems[start..middle], &elems[middle..end], &mut merged)?;
                joined.push(merged.len());
                start = end;
            }
            std::mem::swap(elems, &mut merged);
            ends = joined;
        }
        Ok(())
    }

    /// Appends the elements of the sorted `a` and `b` to `out` in order, each
    /// once.
    fn merge(&mut self, a: &[Handle], b: &[Handle], out: &mut Vec<Handle>) -> Result<(), Error> {
        const POLLED: usize = 1 << 14;
        let first = out.len();
        let (mut i, mut j) = (0, 0);
        while i < a.len() || j < b.len() {
            if (i + j).is_multiple_of(POLLED) {
                self.poll_work()?;
            }
            let left = j == b.len() || i < a.len() && self.heap.cmp(a[i], b[j]).is_le();
            let next = if left { a[i] } else { b[j] };
            if left {
                i += 1;
            } else {
                j += 1;
            }
            if out.len() == first || !self.heap.eq(out[out.len() - 1], next) {
                out.push(next);
            }
        }
        Ok(())
    }

    /// `{body : binds}`.
    pub(super) fn map_set(
        &mut self,
        code: &Code,
        binds: &[Bind],
        body: P,
    ) -> Result<Handle, Error> {
        // The images of a large domain are often few: repeated ones are
        // dropped whenever this many more have been collected.
        const COMPACT: usize = 1 << 20;
        self.building(|m| {
            let room = m.heap.room();
            let mut out = Vec::new();
            let limit = m.heap.set_limit;
            let mut full = COMPACT.min(2 * limit.kept);
            let mut add = |m: &mut Self| {
                let v = m.eval_component(code, body)?;
                let v = m.work_norm(v)?;
                m.charge(1)?;
                if out.len() >= full {
                    m.sort_distinct(&mut out)?;
                    let most = m.heap.set_limit.kept_of(&out);
                    if out.len() > most {
                        return Err(Error::too_large(format!(
                            "building a set of more than {most} elements"
                        )));
                    }
                    full = COMPACT.max(2 * out.len()).min(2 * most);
                }
                m.heap.make_room(&room, &mut out)?;
                out.push(v);
                Ok(if v.is_transient() {
                    Visit::Keep
                } else {
                    Visit::Next
                })
            };
            if m.fuel != u64::MAX {
                m.binding_stream(code, binds, &mut |m| add(m).map(|_| true))?;
                return m.written_set(out);
            }
            let units = if binds.iter().any(|b| m.large.contains(&b.domain)) {
                Err(unlisted())
            } else {
                let unbuilt = m.unbuilt_domains() && !crate::eq3::reading_active();
                m.units_as(code, binds, unbuilt)
            };
            match units {
                Ok(units) => {
                    m.each_unit_binding(binds, &units, &mut |m| add(m).map(|_| true))?;
                }
                Err(e) if e.is_too_large() => {
                    m.each_binding(code, binds, &mut add)?;
                }
                Err(e) => return Err(e),
            }
            if !m.heap.arena.try_room(out.len()) {
                return Err(Error::no_room());
            }
            m.written_set(out)
        })
    }

    /// The elements kept by a filter whose domain is too large to build.
    pub(super) fn filter_large(
        &mut self,
        code: &Code,
        bind: &Bind,
        pred: P,
    ) -> Result<Handle, Error> {
        let room = self.heap.room();
        let mut out = Vec::new();
        self.each_element(code, bind.domain, Need::Ordered, &mut |m, e| {
            m.bind_one(bind, e)?;
            if !m.eval_bool(code, pred)? {
                return Ok(Visit::Next);
            }
            m.heap.keep(&room, &mut out, e)?;
            Ok(Visit::Keep)
        })?;
        self.heap.build_sorted(&out)
    }

    /// The number of elements of the set `p`, which was too large to build.
    pub(super) fn count_large(&mut self, code: &Code, p: P) -> Result<Handle, Error> {
        self.note_large(p);
        let mut n = 0usize;
        self.each_element(code, p, Need::Once, &mut |_, e| {
            n += 1;
            let most = if e.is_compound() {
                MAX_COUNT
            } else {
                MAX_ENUMERATE
            };
            if n > most {
                return Err(Error::too_large(format!(
                    "counting a set of more than {most} elements"
                )));
            }
            Ok(Visit::Next)
        })?;
        super::mk_int(i64::try_from(n).unwrap_or(i64::MAX))
    }

    /// `IsFiniteSet(p)` when building `p` was refused: the forms that may be
    /// visited are finite. TLC builds a filter of numbers first.
    pub(super) fn is_finite_large(
        &mut self,
        code: &Code,
        p: P,
        refused: &Error,
    ) -> Result<bool, Error> {
        if self.form(code, p)?.is_none() {
            return Err(refused.clone());
        }
        if !matches!(self.filtered_size(code, p)?, Some((_, false))) {
            self.each_element(code, p, Need::Some, &mut answered)?;
        }
        Ok(true)
    }

    /// `a \cap b` or `a \ b` when building an operand was refused: the
    /// elements of the operand that can be built, tested on the other's
    /// expression.
    pub(super) fn part_large(
        &mut self,
        code: &Code,
        op: SetOp,
        a: P,
        b: P,
        refused: Error,
    ) -> Result<Handle, Error> {
        let sides = match op {
            SetOp::Cup => return Err(refused),
            // TLC lists the right operand only when it holds it as a set.
            // Otherwise it lists the left one, with every error of it.
            SetOp::Cap if code.listed.contains(&b) => vec![(b, a), (a, b)],
            SetOp::Cap | SetOp::Minus => vec![(a, b)],
        };
        for (part, other) in sides {
            let Some(Tested::Filter(whole)) = self.tested(code, other)? else {
                continue;
            };
            let Some((part, _)) = self.settled(code, part)? else {
                continue;
            };
            let mut out = Vec::new();
            for e in self.work_elements(part)? {
                self.charge(1)?;
                if self.member_of(code, e, &whole)? == (op == SetOp::Cap) {
                    out.push(e);
                }
            }
            return self.heap.build_sorted(&out);
        }
        Err(refused)
    }
}
