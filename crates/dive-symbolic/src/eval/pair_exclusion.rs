//! The pair-exclusion shortcut.
//!
//! `\A a, b \in S : ~(f[a] = "x" /\ g[b] = "y")` over a constant domain says
//! that no pair of independent matches exists. The Python engine answers it
//! with two scans of the domain instead of forming every pair: a rejected
//! pair exists exactly when each indexed match has a witness. So the
//! shortcut costs `2 * |S|` bindings where the general quantifier costs
//! `|S|^2`, and its limit is on the former.
//!
//! The shortcut changes cost only. When it does not apply the quantifier is
//! evaluated the general way and denotes the same function, or is refused
//! for its size.
//!
//! Ported from `scripts/symbolic/engine.py` (`indexed_literal_test`,
//! `pair_exclusion`). Where Python would fail by accident while matching
//! the shape (a state variable the layout types lack, a layout domain that
//! is not a keyed value), the port answers "does not apply" and the general
//! evaluation decides.

use dive_ir::{Bound, BuiltinOp, Expr, ExprId, JunctionKind, QuantKind, Slot, VarId};

use crate::dialect;
use crate::error::Error;
use crate::eval;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::pyrepr::Key;
use crate::value::Value;

/// The sole bound slot in an unprimed table entry compared with a literal:
/// `f[x] = "lit"` or `"lit" = f[x]` with `x` a local of the current frame.
/// The slot and the variable, or `None` when `term` has another shape.
///
/// # Errors
///
/// [`Error::Bug`] for an expression outside the specification.
pub fn indexed_literal_test(cx: &Cx<'_>, term: ExprId) -> Result<Option<(Slot, VarId)>, Error> {
    let ir = cx.ir;
    let Expr::Builtin {
        op: BuiltinOp::Eq,
        args,
    } = &eval::node(ir, term)?.expr
    else {
        return Ok(None);
    };
    // `left, right = op["args"]`: equality has two operands.
    let [left, right] = **args else {
        return Ok(None);
    };
    for (indexed, literal) in [(left, right), (right, left)] {
        let Expr::FcnApply { fcn, arg } = &eval::node(ir, indexed)?.expr else {
            continue;
        };
        if !matches!(eval::node(ir, literal)?.expr, Expr::Str(_) | Expr::Num(_)) {
            continue;
        }
        let target = &eval::node(ir, *fcn)?.expr;
        let index = &eval::node(ir, *arg)?.expr;
        if let (Expr::Var { var, primed: false }, Expr::Local(local)) = (target, index)
            && local.up == 0
        {
            return Ok(Some((local.slot, *var)));
        }
    }
    Ok(None)
}

/// Whether a keyed value has `key`: `key in value.keys()` for Python's
/// `dict` subclasses. `None` for a value without keys.
fn has_key(value: &Value, key: &Key) -> Option<bool> {
    match value {
        Value::Atom(atom) => Some(atom.0.contains_key(key)),
        Value::Members(members) => Some(members.items.contains_key(key)),
        Value::Function(function) => Some(function.0.contains_key(key)),
        _ => None,
    }
}

/// Whether the layout bounds `var` by a function space with a set codomain
/// whose domain includes every key of `domain`.
fn table_covers(cx: &Cx<'_>, var: VarId, domain: &[&Key]) -> bool {
    let Some(Value::FunctionSpace(space)) = cx.model.types.get(&var) else {
        return false;
    };
    matches!(space.codomain, Value::Members(_))
        && domain
            .iter()
            .all(|key| has_key(&space.domain, key) == Some(true))
}

/// The value of the quantifier when it has the pair-exclusion shape, `None`
/// otherwise.
///
/// The shape is `\A a, b \in C : ~(t1 /\ t2)` with `C` a declared constant,
/// `a` and `b` distinct, each `ti` an [`indexed_literal_test`] and the two
/// tests indexing by `a` and `b` between them. It applies when `C` is a
/// constant set and each test's table is bounded by a function space with a
/// set codomain over all of `C`.
///
/// # Errors
///
/// A refusal of more than 100000 bindings across the two scans, and the
/// refusals from evaluating the domain or the two tests.
pub fn pair_exclusion(
    cx: &mut Cx<'_>,
    kind: QuantKind,
    bounds: &[Bound],
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Value>, Error> {
    let ir = cx.ir;
    let (QuantKind::Forall, [bound]) = (kind, bounds) else {
        return Ok(None);
    };
    let Expr::Not(conjunction) = eval::node(ir, body)?.expr else {
        return Ok(None);
    };
    let (false, [first, second], Some(domain)) = (bound.tuple, &*bound.vars, bound.domain) else {
        return Ok(None);
    };
    if first == second || !matches!(eval::node(ir, domain)?.expr, Expr::Const(_)) {
        return Ok(None);
    }
    let Expr::Junction {
        kind: JunctionKind::And,
        items,
        ..
    } = &eval::node(ir, conjunction)?.expr
    else {
        return Ok(None);
    };
    let [left, right] = **items else {
        return Ok(None);
    };
    let (Some(left_test), Some(right_test)) = (
        indexed_literal_test(cx, left)?,
        indexed_literal_test(cx, right)?,
    ) else {
        return Ok(None);
    };
    let slots = [left_test.0, right_test.0];
    if !(slots.contains(first) && slots.contains(second)) {
        return Ok(None);
    }
    for (_, var) in [left_test, right_test] {
        if cx.model.names.get(var.index()).is_none() {
            return Err(Error::Bug(format!(
                "state variable {} is outside the specification",
                var.0
            )));
        }
    }
    let domain = eval::eval(cx, domain, env, assigned)?;
    let Value::Members(members) = &domain else {
        return Ok(None);
    };
    if !members.items.values().all(|when| cx.manager.is_true(when)) {
        return Ok(None);
    }
    let members: Vec<&Key> = members.items.keys().collect();
    if !table_covers(cx, left_test.1, &members) || !table_covers(cx, right_test.1, &members) {
        return Ok(None);
    }
    let size = u128::try_from(members.len()).unwrap_or(u128::MAX);
    cx.limits.bindings(size.saturating_mul(2))?;
    let mut matches = Vec::with_capacity(2);
    for (term, (slot, _)) in [(left, left_test), (right, right_test)] {
        let mut found = cx.manager.constant(false);
        for key in &members {
            let mut scope = env.clone();
            let value = ops::bound_value(cx, key)?;
            scope.locals.insert(slot, value);
            let value = eval::eval(cx, term, &scope, assigned)?;
            let value = dialect::boolean(cx, &value)?;
            found = cx.manager.or(&found, &value)?;
        }
        matches.push(found);
    }
    let [left_match, right_match] = matches.as_slice() else {
        return Err(Error::Bug("pair exclusion without two scans".to_owned()));
    };
    let both = cx.manager.and(left_match, right_match)?;
    Ok(Some(Value::Bool(cx.manager.not(&both)?)))
}
