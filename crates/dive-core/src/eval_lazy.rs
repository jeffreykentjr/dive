//! Membership in a set that TLC keeps lazy.
//!
//! TLC and the independent evaluator evaluate every operand of such a set
//! once, also one that the answer does not need, and then ask the operands.
//! [`Built`] is that value. In the default profile the answers are combined
//! strong-Kleene (ADR 0172), so an operand that is no set, or whose identity
//! TLA+ leaves open, does not change an answer that another one decides.

use std::collections::HashMap;
use std::rc::Rc;

use super::{Machine, Open, eval_err};
use crate::Error;
use crate::compare::{self, Shape};
use crate::handle::Handle;
use crate::node::Kind;
use crate::plan::{Code, Node, P, SetOp};

/// A lazy set with its operands evaluated.
#[derive(Debug)]
pub(super) enum Built {
    /// An operand's value.
    Value(Handle),
    /// An operand that no element can be asked of, with the reason (default
    /// profile): TLA+ leaves its identity open, or it is a `UNION` that the
    /// core does not build.
    Undecided(Error),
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

type Shapes = HashMap<*const Built, Option<Shape>>;
type Listed = HashMap<*const Built, Handle>;

/// Whether a filter stands in `set`.
fn filters(set: &Rc<Built>, known: &mut HashMap<*const Built, bool>) -> bool {
    if let Some(&found) = known.get(&Rc::as_ptr(set)) {
        return found;
    }
    let found = match &**set {
        Built::Value(_) | Built::Undecided(_) | Built::Kept(..) => false,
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
        let built = self.build_lazy(code, set)?;
        self.member_of(code, x, &built)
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
                let value = self.slot(slot);
                if !value.is_empty() {
                    if tlc {
                        Built::Kept(set, value)
                    } else {
                        Built::Value(value)
                    }
                } else if let Some((_, built)) = shared.iter().find(|(s, _)| *s == slot) {
                    return Ok(Rc::clone(built));
                } else {
                    let built = self.built(code, body, shared)?;
                    shared.push((slot, Rc::clone(&built)));
                    return Ok(built);
                }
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
            Some(Node::Filter { bind, .. }) => {
                Built::Filter(set, self.built(code, bind.domain, shared)?)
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
                Err(e) if !tlc && crate::eq3::is_open(&e) => Built::Undecided(e),
                Err(e)
                    if !tlc
                        && e.kind() == crate::ErrorKind::Unsupported
                        && let Some(&Node::BigUnion(sets)) = node
                        && let Some(sets) = Self::written_sets(code, sets) =>
                {
                    // The answer may not need it, but a set in it that has no
                    // value stops the run.
                    for &s in sets {
                        self.built(code, s, shared)?;
                    }
                    Built::Undecided(e)
                }
                Err(e) => return Err(e),
            },
        };
        Ok(Rc::new(built))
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
            Built::Undecided(_) => None,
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
            Built::Undecided(e) => return Err(e.clone()),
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
            Built::Undecided(e) => return Err(e.clone()),
            Built::Kept(node, value) => match code.nodes.get(*node as usize) {
                Some(Node::Lazy { .. }) => self.member_lazy(code, x, *node)?,
                _ => self.member_kept(code, x, *node, *value)?,
            },
            Built::Op(op, a, b) if !tlc => {
                let decides = *op == SetOp::Cup;
                let mut open = Open::default();
                let left = |m: &mut Self| m.member_of_built(code, x, a, asked);
                if self.kleene_try(&mut open, left)? == Some(decides) {
                    return Ok(decides);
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
                if code.kept_filters.contains(node) {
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
