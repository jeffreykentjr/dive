//! Membership under `--compat=tlc` in a set that TLC keeps lazy.
//!
//! TLC evaluates every operand of such a set once, also one that the answer
//! does not need, and then asks the operands. [`Built`] is that value.

use std::collections::HashMap;
use std::rc::Rc;

use super::{Machine, eval_err};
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
type Asked = HashMap<(*const Built, Handle), bool>;

type Shapes = HashMap<*const Built, Option<Shape>>;
type Listed = HashMap<*const Built, Handle>;

/// Whether a filter stands in `set`.
fn filters(set: &Rc<Built>, known: &mut HashMap<*const Built, bool>) -> bool {
    if let Some(&found) = known.get(&Rc::as_ptr(set)) {
        return found;
    }
    let found = match &**set {
        Built::Value(_) | Built::Kept(..) => false,
        Built::Op(_, a, b) => filters(a, known) || filters(b, known),
        Built::Filter(..) => true,
        Built::Functions(_, range) => filters(range, known),
        Built::Union(sets) => sets.iter().any(|s| filters(s, known)),
    };
    known.insert(Rc::as_ptr(set), found);
    found
}

impl Machine {
    /// Membership of `x` in the lazy set `set`, as TLC decides it.
    pub(super) fn member_tlc(&mut self, code: &Code, x: Handle, set: P) -> Result<bool, Error> {
        let built = self.built(code, set, &mut Shared::new())?;
        self.member_of_built(code, x, &built, &mut Asked::new())
    }

    fn built(&mut self, code: &Code, set: P, shared: &mut Shared) -> Result<Rc<Built>, Error> {
        let node = code
            .nodes
            .get(set as usize)
            .filter(|_| code.lazy_sets.contains(&set));
        let built = match node {
            Some(Node::Spec(b)) => return self.built(code, *b, shared),
            Some(&Node::Lazy { slot, body }) => {
                let value = self.slot(slot);
                if !value.is_empty() {
                    Built::Kept(set, value)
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
            Some(Node::Memo { site, body }) => {
                if code.sites.get(*site as usize).is_some_and(|s| s.candidate) {
                    return self.built(code, *body, shared);
                }
                Built::Kept(*body, self.eval(code, set)?)
            }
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
            Some(&Node::BigUnion(sets)) if let Some(sets) = Self::written_sets(code, sets) => {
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
            _ => Built::Value(self.eval(code, set)?),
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
        if shared && let Some(&held) = asked.get(&key) {
            return Ok(held);
        }
        let held = match &**set {
            Built::Value(value) => self.member(x, *value)?,
            Built::Kept(node, value) => match code.nodes.get(*node as usize) {
                Some(Node::Lazy { .. }) => self.member_lazy(code, x, *node)?,
                _ => self.member_kept(code, x, *node, *value)?,
            },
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
                self.member_of_built(code, x, domain, asked)?
                    && self.filter_pred(code, bind, *pred, x)?
            }
            Built::Functions(domain, range) => {
                let values = self.fcn_set_values(x, *domain, &mut |_| {
                    Err(Error::internal("the range of a lazy set of functions"))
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
        if shared {
            asked.insert(key, held);
        }
        Ok(held)
    }
}
