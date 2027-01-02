//! `f' \in [D -> S]` with a later conjunct `\A j \in E : f'[j] = e`.
//!
//! TLC lists every function and drops those that differ from `e` at a key in
//! `E`. Here only the values at the other keys are listed: a key in `E` takes
//! `e` at once, and the `\A` is left with the test that each `e` is in `S`.
//! Each function that passes the `\A` is still one witness, so the counts are
//! those of the full list.
//!
//! The conjuncts in between are read before that test. So they may read `f'`
//! only at keys outside `E`, where the functions they see are the ones the full
//! list has. Any other form, and any refusal of reading ahead, takes the full
//! list.

use dive_ir::{Bound, BuiltinOp, Expr, ExprId, JunctionKind, Level, OpRef, QuantKind, VarId};

use super::{
    Call, evaluated, extended, in_action, junction, member_domain, named_variable, variable, within,
};
use crate::bdd::Bdd;
use crate::dialect::{self, Binder, EmitBranch};
use crate::error::Error;
use crate::eval::{self, comprehension::Checkpoint};
use crate::model::{Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Enumeration, Function, Value};

/// A `\A` that gives the function's values.
struct Forall<'a> {
    bounds: &'a [Bound],
    /// The key and the value of each element.
    key: ExprId,
    value: ExprId,
}

/// The values a `\A` gives, by key, each with the states it gives it in.
type Given = OrderedMap<Key, (Bdd, Value)>;

/// What the functions of one choice are made of.
struct Choices {
    /// The domain `D`, each key with its given value and where it has one.
    keys: Vec<(Key, Option<(Bdd, Value)>)>,
    /// The members of `S`, each with its condition.
    members: Vec<(Value, Bdd)>,
    /// Where every given value is in `S`.
    inside: Bdd,
}

/// Emits the witnesses of `item`, the first conjunct, and of `rest`, those
/// after it. `false`, and no witness, where the functions are to be listed.
///
/// # Errors
///
/// The refusals of the other conjuncts; a stop; `emit`'s error.
#[inline(never)]
pub(super) fn conjunction(
    cx: &mut Cx<'_>,
    item: &Call<'_>,
    rest: &[ExprId],
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    if item.init || cx.model.query > 0 || rest.is_empty() {
        return Ok(false);
    }
    let Expr::Builtin {
        op: BuiltinOp::In,
        args,
    } = &eval::node(cx.ir, item.expr)?.expr
    else {
        return Ok(false);
    };
    let [left, set] = args[..] else {
        return Ok(false);
    };
    let Some((var, true)) = variable(cx, left, item)? else {
        return Ok(false);
    };
    if item.assigned.contains_key(&var) || item.env.postpones() {
        return Ok(false);
    }
    let mut reads = Vec::new();
    let mut found = None;
    for (index, &conjunct) in rest.iter().enumerate() {
        if let Some(forall) = forall(cx, item, conjunct, var)? {
            found = Some((index, forall));
            break;
        }
        if !passes(cx, item, conjunct, var, &mut reads)? {
            return Ok(false);
        }
    }
    let Some((index, forall)) = found else {
        return Ok(false);
    };
    // Nothing is recorded: whatever could fail takes the full list.
    let deferring = cx.model.deferring.take();
    let enumerating = cx.model.enumerating;
    let checkpoint = Checkpoint::new(cx);
    let choices = checkpoint.read(cx, |cx| choices(cx, item, set, &forall, &reads));
    checkpoint.rewind_if_partial(cx, &choices);
    cx.model.enumerating = enumerating;
    cx.model.deferring = deferring;
    let choices = match choices {
        Ok(Some(choices)) => choices,
        Ok(None) => return Ok(false),
        Err(error) if error.is_unsupported() => return Ok(false),
        Err(error) => return Err(error),
    };
    let (between, after) = (&rest[..index], &rest[index + 1..]);
    functions(
        cx,
        &choices,
        0,
        item.guard.clone(),
        &Function::default(),
        &mut |cx, active, function| {
            let assigned = extended(item.assigned, var, function.clone().into());
            junction::conjunction(
                cx,
                item,
                between,
                item.action_conjunct,
                active,
                &assigned,
                &mut |cx, guard, values| {
                    let guard = cx.manager.and(&guard, &choices.inside)?;
                    junction::conjunction(
                        cx,
                        item,
                        after,
                        item.action_conjunct,
                        guard,
                        values,
                        emit,
                    )
                },
            )
        },
    )?;
    Ok(true)
}

/// `\A j \in E : var'[key] = value`, where `key` and `value` read no next
/// state.
fn forall<'a>(
    cx: &Cx<'a>,
    call: &Call<'_>,
    expr: ExprId,
    var: VarId,
) -> Result<Option<Forall<'a>>, Error> {
    let ir = cx.ir;
    let Expr::Quant {
        kind: QuantKind::Forall,
        bounds,
        body,
    } = &eval::node(ir, expr)?.expr
    else {
        return Ok(None);
    };
    for bound in bounds {
        let Some(domain) = bound.domain else {
            return Ok(None);
        };
        if !unprimed(cx, domain)? {
            return Ok(None);
        }
    }
    let Expr::Builtin {
        op: BuiltinOp::Eq,
        args,
    } = &eval::node(ir, *body)?.expr
    else {
        return Ok(None);
    };
    let [left, value] = args[..] else {
        return Ok(None);
    };
    let Expr::FcnApply { fcn, arg: key } = eval::node(ir, left)?.expr else {
        return Ok(None);
    };
    let given =
        variable(cx, fcn, call)? == Some((var, true)) && unprimed(cx, key)? && unprimed(cx, value)?;
    Ok(given.then_some(Forall { bounds, key, value }))
}

fn unprimed(cx: &Cx<'_>, expr: ExprId) -> Result<bool, Error> {
    let level = eval::node(cx.ir, expr)?.level;
    Ok(matches!(level, Level::Constant | Level::State))
}

/// Whether `expr` reads `var'` only as `var'[k]`, for a `k` that reads no next
/// state: each is added to `reads`.
fn passes(
    cx: &Cx<'_>,
    call: &Call<'_>,
    expr: ExprId,
    var: VarId,
    reads: &mut Vec<ExprId>,
) -> Result<bool, Error> {
    if unprimed(cx, expr)? {
        return Ok(true);
    }
    if let Some((other, _)) = variable(cx, expr, call)? {
        return Ok(other != var);
    }
    let parts: Vec<ExprId> = match &eval::node(cx.ir, expr)?.expr {
        Expr::FcnApply { fcn, arg } if variable(cx, *fcn, call)? == Some((var, true)) => {
            reads.push(*arg);
            return unprimed(cx, *arg);
        }
        Expr::FcnApply { fcn, arg } => vec![*fcn, *arg],
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => items.to_vec(),
        Expr::Not(operand) => vec![*operand],
        Expr::Unchanged(operand) => {
            let other = named_variable(cx, *operand, call.env)?;
            return Ok(other.is_some_and(|other| other != var));
        }
        Expr::Builtin { args, .. } => args.to_vec(),
        Expr::Apply {
            callee: OpRef::Std(_),
            args,
        } => {
            let mut parts = Vec::with_capacity(args.len());
            for arg in args {
                let dive_ir::Arg::Expr { expr, .. } = arg else {
                    return Ok(false);
                };
                parts.push(*expr);
            }
            parts
        }
        _ => return Ok(false),
    };
    for part in parts {
        if !passes(cx, call, part, var, reads)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Reads the set and the values of `forall` at the choice. `None` where the
/// functions are to be listed.
fn choices(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    set: ExprId,
    forall: &Forall<'_>,
    reads: &[ExprId],
) -> Result<Option<Choices>, Error> {
    cx.model.enumerating = true;
    let space = member_domain(cx, call, set);
    cx.model.enumerating = false;
    let Value::FunctionSpace(space) = space? else {
        return Ok(None);
    };
    let Value::Members(codomain) = &space.codomain else {
        return Ok(None);
    };
    // Without a function TLC reads no later conjunct.
    if codomain.enumeration == Enumeration::Unproved
        || !codomain.items.values().any(|when| cx.manager.is_true(when))
    {
        return Ok(None);
    }
    ops::comparable([codomain.items.keys()])?;
    let domain = dialect::static_set(cx, &space.domain)?;
    let Some(given) = given(cx, call, forall)? else {
        return Ok(None);
    };
    if !given.keys().all(|key| domain.contains(key)) {
        return Ok(None);
    }
    for &read in reads {
        let Value::Atom(at) = evaluated(cx, call, read)? else {
            return Ok(None);
        };
        for (key, when) in at.0.iter() {
            if let Some((holds, _)) = given.get(key) {
                let both = cx.manager.and(when, holds)?;
                if !cx.manager.is_false(&both) {
                    return Ok(None);
                }
            }
        }
    }
    let mut inside = cx.manager.constant(true);
    for (when, value) in given.values() {
        if let Value::Atom(atom) = value {
            ops::comparable([codomain.items.keys(), atom.0.keys()])?;
        }
        let member = ops::narrowed(cx, when, |cx| ops::contains(cx, value, &space.codomain))?;
        let absent = cx.manager.not(when)?;
        let member = cx.manager.or(&absent, &member)?;
        inside = cx.manager.and(&inside, &member)?;
    }
    let mut members = Vec::with_capacity(codomain.items.len());
    for (key, when) in codomain.items.iter() {
        members.push((ops::atom(cx, key)?, when.clone()));
    }
    let keys = domain
        .into_iter()
        .map(|key| {
            let given = given.get(&key).cloned();
            (key, given)
        })
        .collect();
    Ok(Some(Choices {
        keys,
        members,
        inside,
    }))
}

/// The value of each key that an element of the `\A` gives, and where, within
/// the branch guard. `None` when two elements give one key.
fn given(cx: &mut Cx<'_>, call: &Call<'_>, forall: &Forall<'_>) -> Result<Option<Given>, Error> {
    let binder = Binder {
        bounds: forall.bounds,
        multiple: true,
        known_domains: None,
        by_value: false,
    };
    let mut elements: Vec<(Bdd, Env)> = Vec::new();
    in_action(cx, call, |cx| {
        dialect::bindings(
            cx,
            &binder,
            call.env,
            call.assigned,
            &mut |_, _, when, scope| {
                elements.push((when, scope.clone()));
                Ok(())
            },
        )
    })?;
    let mut given = OrderedMap::new();
    for (when, scope) in &elements {
        cx.manager.check()?;
        let when = cx.manager.and(&call.guard, when)?;
        if cx.manager.is_false(&when) {
            continue;
        }
        let (key, value) = within(cx, call, |cx| {
            ops::narrowed(cx, &when, |cx| {
                let key = eval::eval(cx, forall.key, scope, call.assigned)?;
                let value = eval::eval(cx, forall.value, scope, call.assigned)?;
                Ok((key, value))
            })
        })?;
        let Value::Atom(key) = key else {
            return Ok(None);
        };
        let mut keys = key.0.keys();
        let (Some(key), None) = (keys.next(), keys.next()) else {
            return Ok(None);
        };
        if given.insert(key.clone(), (when, value)).is_some() {
            return Ok(None);
        }
    }
    Ok(Some(given))
}

/// The functions of `choices` from the key `at` on, each under its guard.
fn functions(
    cx: &mut Cx<'_>,
    choices: &Choices,
    at: usize,
    active: Bdd,
    function: &Function,
    emit: &mut dyn FnMut(&mut Cx<'_>, Bdd, &Function) -> Result<(), Error>,
) -> Result<(), Error> {
    if cx.manager.is_false(&active) {
        return Ok(());
    }
    let Some((key, given)) = choices.keys.get(at) else {
        return emit(cx, active, function);
    };
    let mut free = active.clone();
    if let Some((when, value)) = given {
        let taken = cx.manager.and(&active, when)?;
        let mut next = function.clone();
        next.0.insert(key.clone(), value.clone());
        functions(cx, choices, at + 1, taken, &next, emit)?;
        let absent = cx.manager.not(when)?;
        free = cx.manager.and(&active, &absent)?;
    }
    if cx.manager.is_false(&free) {
        return Ok(());
    }
    for (value, when) in &choices.members {
        let taken = cx.manager.and(&free, when)?;
        let mut next = function.clone();
        next.0.insert(key.clone(), value.clone());
        functions(cx, choices, at + 1, taken, &next, emit)?;
    }
    Ok(())
}
