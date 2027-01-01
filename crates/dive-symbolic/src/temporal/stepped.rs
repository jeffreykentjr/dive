//! The steps of an action whose primed expressions the action does not
//! assign, as `total' = total + 1` where `total == x + n` maps two variables:
//! the action is read on each edge of the graph, which gives `x'` and `n'`.

use dive_ir::ExprId;

use super::Edge;
use crate::bdd::{Bdd, Bit};
use crate::dialect;
use crate::error::Error;
use crate::eval;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::step_box;
use crate::value::{Atom, Function, Members, Sequence, SparseFunction, Value};

/// Where each edge is an `action` step that changes `sub`, which the caller has
/// read in every state. As TLC does, `<<A>>_v` reads the action only on the
/// steps that change `sub`, and `[A]_v`, with `boxed`, on every step.
///
/// # Errors
///
/// The refusals of reading the action and the subscript, and of a variable
/// whose values have no such reading; a stop.
pub(super) fn steps(
    cx: &mut Cx<'_>,
    action: ExprId,
    sub: ExprId,
    env: &Env,
    edges: &[Edge],
    boxed: bool,
) -> Result<Vec<Bdd>, Error> {
    let mut per = Vec::with_capacity(edges.len());
    for edge in edges {
        let assigned = successor(cx, &edge.change)?;
        per.push(ops::narrowed(cx, &edge.guard, |cx| {
            // Stuttering, and a step to the same state, leaves `sub` as it is.
            let changed = if edge.change.is_empty() {
                cx.manager.constant(false)
            } else {
                let same = step_box::unchanged(cx, sub, env, &assigned)?;
                cx.manager.not(&same)?
            };
            let taken = if boxed {
                holds(cx, action, env, &assigned)?
            } else {
                let read = cx.manager.and(&edge.guard, &changed)?;
                if cx.manager.is_false(&read) {
                    return Ok(read);
                }
                ops::narrowed(cx, &read, |cx| holds(cx, action, env, &assigned))?
            };
            cx.manager.and(&taken, &changed)
        })?);
    }
    Ok(per)
}

fn holds(cx: &mut Cx<'_>, action: ExprId, env: &Env, assigned: &Assigned) -> Result<Bdd, Error> {
    let value = eval::eval(cx, action, env, assigned)?;
    dialect::boolean(cx, &value)
}

/// The value of every variable after `change`.
fn successor(cx: &mut Cx<'_>, change: &[(Bit, Bdd)]) -> Result<Assigned, Error> {
    let current: Vec<_> = cx
        .model
        .state
        .iter()
        .map(|(var, value)| (*var, value.clone()))
        .collect();
    let mut assigned = Assigned::new();
    for (var, value) in current {
        assigned.insert(var, after(cx, &value, change)?);
    }
    Ok(assigned)
}

/// `value`, read from the current state, as it reads after `change`.
fn after(cx: &mut Cx<'_>, value: &Value, change: &[(Bit, Bdd)]) -> Result<Value, Error> {
    Ok(match value {
        Value::Bool(holds) => Value::Bool(cx.manager.compose(holds, change)?),
        Value::Atom(atom) => Atom(conditions(cx, &atom.0, change)?).into(),
        Value::Members(set) => {
            let mut out = Members::new(conditions(cx, &set.items, change)?, set.enumeration);
            out.tuple_required = match &set.tuple_required {
                Some(when) => Some(cx.manager.compose(when, change)?),
                None => None,
            };
            out.into()
        }
        Value::Function(function) => {
            let mut cells = OrderedMap::new();
            for (key, cell) in function.0.iter() {
                cells.insert(key.clone(), cx.nested(|cx| after(cx, cell, change))?);
            }
            Function(cells).into()
        }
        Value::Sparse(function) => {
            let mut cells = OrderedMap::new();
            for (key, (present, cell)) in function.0.iter() {
                let present = cx.manager.compose(present, change)?;
                let cell = cx.nested(|cx| after(cx, cell, change))?;
                cells.insert(key.clone(), (present, cell));
            }
            Value::Sparse(std::rc::Rc::new(SparseFunction(cells)))
        }
        Value::Sequence(sequence) => {
            let len = Atom(conditions(cx, &sequence.len.0, change)?);
            let mut slots = Vec::with_capacity(sequence.slots.len());
            for slot in &sequence.slots {
                slots.push(cx.nested(|cx| after(cx, slot, change))?);
            }
            Sequence { len, slots }.into()
        }
        _ => {
            return Err(Error::refusal(
                "a step of a temporal property over a mapping",
            ));
        }
    })
}

fn conditions(
    cx: &mut Cx<'_>,
    alternatives: &OrderedMap<Key, Bdd>,
    change: &[(Bit, Bdd)],
) -> Result<OrderedMap<Key, Bdd>, Error> {
    let mut out = OrderedMap::new();
    for (key, when) in alternatives.iter() {
        out.insert(key.clone(), cx.manager.compose(when, change)?);
    }
    Ok(out)
}
