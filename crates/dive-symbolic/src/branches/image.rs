//! `x \in {f(y) : y \in T}` where `f(y)` is a set that depends on the state.
//!
//! The set `{f(y) : y \in T}` holds each value once, whichever `y` gives it.
//! As a value it needs one key for every set that `f(y)` can be, which for a
//! board of twenty pieces is more than can be listed. The choice does not:
//! it takes `f(y)` itself, once for each `y` in `T`, in the states where no
//! earlier `y` gives the same set. So each member is one witness, as TLC
//! counts them.

use std::rc::Rc;

use dive_ir::{Bound, BuiltinOp, DefId, Expr, ExprId, OpRef, VarId};

use super::{Call, extended, within};
use crate::bdd::Bdd;
use crate::dialect::{self, Binder, EmitBranch};
use crate::error::Error;
use crate::eval::{self, comprehension, core};
use crate::model::{Cx, Env};
use crate::value::Value;

/// The element, the bounds and the scope of a set map.
type Map<'a> = (ExprId, &'a [Bound], Rc<Env>);

/// How many definitions and `LET`s [`mapped`] looks through.
const DEPTH: usize = 64;

/// The witnesses of `var \in set` where `set` is a set map whose values are
/// sets that depend on the state. `false`, and no witness, for any other
/// set.
///
/// # Errors
///
/// The refusals of the map's domain and values and of comparing two values;
/// a stop; `emit`'s error.
#[inline(never)]
pub(super) fn choose(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    var: VarId,
    set: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    if cx.model.doc.symmetry.is_some() || !candidate(cx, set)? {
        return Ok(false);
    }
    let before = std::mem::replace(&mut cx.model.enumerating, true);
    let images = within(cx, call, |cx| images(cx, call, set));
    cx.model.enumerating = before;
    let Some(images) = images? else {
        return Ok(false);
    };
    for (index, (member, value)) in images.iter().enumerate() {
        let mut active = cx.manager.and(&call.guard, member)?;
        for (earlier, other) in &images[..index] {
            cx.manager.check()?;
            let both = cx.manager.and(&active, earlier)?;
            if cx.manager.is_false(&both) {
                continue;
            }
            let equal = crate::ops::narrowed(cx, &both, |cx| dialect::same(cx, value, other))?;
            let repeated = cx.manager.and(earlier, &equal)?;
            let first = cx.manager.not(&repeated)?;
            active = cx.manager.and(&active, &first)?;
        }
        if !cx.manager.is_false(&active) {
            emit(cx, active, &extended(call.assigned, var, value.clone()))?;
        }
    }
    Ok(true)
}

/// Each binding's value under the condition that the domain holds it, when
/// all are sets and one of them depends on the state.
fn images(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    set: ExprId,
) -> Result<Option<Vec<(Bdd, Value)>>, Error> {
    let Some((element, bounds, env)) = mapped(cx, call, set)? else {
        return Ok(None);
    };
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
        by_value: true,
    };
    let mut found: Vec<(Bdd, Value)> = Vec::new();
    let mut sets = true;
    let mut open = false;
    dialect::bindings(
        cx,
        &binder,
        &env,
        call.assigned,
        &mut |cx, _keys, active, scope| {
            if !sets || cx.manager.is_false(&active) {
                return Ok(());
            }
            let value = eval::eval(cx, element, scope, call.assigned)?;
            let Value::Members(members) = &value else {
                sets = false;
                return Ok(());
            };
            open |= members
                .items
                .values()
                .any(|when| !cx.manager.is_true(when) && !cx.manager.is_false(when));
            found.push((active, value));
            Ok(())
        },
    )?;
    Ok((sets && open).then_some(found))
}

/// Whether `set` can be a set map with sets for values, by its form alone,
/// so that any other set is read only once.
fn candidate(cx: &Cx<'_>, set: ExprId) -> Result<bool, Error> {
    let mut expr = set;
    for _ in 0..DEPTH {
        expr = match &eval::node(cx.ir, expr)?.expr {
            Expr::SetMap { expr, .. } => return builds_set(cx, *expr),
            Expr::Let { body, .. } | Expr::Label { body, .. } | Expr::Selected(body) => *body,
            Expr::Def(def)
            | Expr::Apply {
                callee: OpRef::Def(def),
                ..
            } => match body(cx, *def) {
                Some(body) => body,
                None => return Ok(false),
            },
            _ => return Ok(false),
        };
    }
    Ok(false)
}

/// Whether `expr` is written as a set built from others.
fn builds_set(cx: &Cx<'_>, mut expr: ExprId) -> Result<bool, Error> {
    for _ in 0..DEPTH {
        expr = match &eval::node(cx.ir, expr)?.expr {
            Expr::SetEnum(_) | Expr::SetFilter { .. } | Expr::SetMap { .. } => return Ok(true),
            Expr::Builtin { op, .. } => {
                return Ok(matches!(
                    op,
                    BuiltinOp::Cup | BuiltinOp::Cap | BuiltinOp::SetMinus | BuiltinOp::BigUnion
                ));
            }
            Expr::If { then, .. } => *then,
            Expr::Let { body, .. } | Expr::Label { body, .. } | Expr::Selected(body) => *body,
            Expr::Def(def)
            | Expr::Apply {
                callee: OpRef::Def(def),
                ..
            } => match body(cx, *def) {
                Some(body) => body,
                None => return Ok(false),
            },
            _ => return Ok(false),
        };
    }
    Ok(false)
}

/// The body that stands for a use of `def`: none for a definition the
/// configuration replaces, a standard operator or a recursive definition.
fn body(cx: &Cx<'_>, def: DefId) -> Option<ExprId> {
    let found = cx.ir.defs().get(def.index())?;
    let own = found.std.is_none() && !found.recursive && !cx.model.overrides.contains_key(&def);
    own.then_some(found.body)
}

/// The element, the bounds and the scope of the set map that `set` stands
/// for, through the `LET`s, labels and definitions around it.
fn mapped<'a>(cx: &mut Cx<'a>, call: &Call<'_>, set: ExprId) -> Result<Option<Map<'a>>, Error> {
    let ir = cx.ir;
    let mut expr = set;
    let mut env = Rc::new(call.env.clone());
    for _ in 0..DEPTH {
        match &eval::node(ir, expr)?.expr {
            Expr::SetMap { expr, bounds } => return Ok(Some((*expr, bounds, env))),
            Expr::Let { defs, body } => {
                env = Rc::new(comprehension::let_scope(cx, defs, &env, call.assigned)?);
                expr = *body;
            }
            Expr::Label { body, .. } | Expr::Selected(body) => expr = *body,
            Expr::Def(def) => {
                let (body, frame) = core::call(cx, *def, &[], &env, call.assigned)?;
                (expr, env) = (body, Rc::new(frame));
            }
            Expr::Apply { callee, args } => {
                let (body, frame) = core::apply_call(cx, callee, args, &env, call.assigned)?;
                (expr, env) = (body, Rc::new(frame));
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}
