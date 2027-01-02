//! The core expression tags.
//!
//! Literals, state and bound variables, constants, operator calls,
//! functions, set enumeration, `EXCEPT`, the Boolean connectives, `IF`, the
//! set builtins and quantifiers. [`call`] and [`bindings`] are shared with
//! the witness walk.
//!
//! Ported from `scripts/symbolic/engine.py` (`call`, `bindings`,
//! `set_enumeration` and the matching arms of `eval`). Refusals carry the
//! Python engine's text and come in its order, and subexpressions are
//! evaluated in its order: the operands of a builtin left to right, the
//! arguments of a call left to right before its body, an `EXCEPT` base before
//! its path, and every binding's body, also under a false guard.
//!
//! Where the Python engine fails by accident (a `KeyError`, an `IndexError`
//! or a `ValueError` it never worded), the port refuses by name instead:
//!
//! | Python | Refusal |
//! |---|---|
//! | `int(x)` of a base-prefixed numeral (`\hFF`) | none, IR lowering supplies its exact decimal digits |
//! | an operator passed as an argument (`a["Expr"]`) | `operator argument` |
//! | a primed variable read before it is assigned | `primed state read before assignment: <name>` |
//! | a state variable the layout does not hold | `state read outside the layout: <name>` |
//! | a local slot the environment does not bind | `unbound local` |
//! | a constant an orbit proof leaves unassigned, read by the base evaluator | `unbound constant` |
//! | `int(x)` of a decimal numeral over 4300 digits (`sys.int_max_str_digits`) | none: the exact value is used, and only a value outside the profile's range is refused |
//! | `RecursionError` past the interpreter's recursion limit | none below [`EVAL_DEPTH_LIMIT`] levels, then `expression nesting exceeds the depth limit` |
//!
//! The last two rows are declared differences
//! (`tests/fixtures/declared/K2.toml`): Rust answers where
//! Python fails by accident, and never refuses what Python accepts.
//!
//! [`EVAL_DEPTH_LIMIT`]: crate::limits::EVAL_DEPTH_LIMIT

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use dive_ir::{
    Arg, Bound, BuiltinOp, ConstId, DefId, DefScope, Effects, ExceptUpdate, Expr, ExprId, Ir,
    JunctionKind, Level, LocalRef, OpRef, QuantKind, Slot, StdOp, VarId,
};

use num_bigint::BigInt;

use crate::bdd::Bdd;
use crate::branches::{legal_codes, legal_steps, reads_next};
use crate::dialect::{self, Binder, EmitBinding};
use crate::error::{Error, require};
use crate::eval;
use crate::eval::comprehension::{Checkpoint, read_or_defer};
use crate::eval::families::recursion;
use crate::eval::families::sets::{align_sets, set_operand, subset_operand};
use crate::eval::functions;
use crate::eval::named_sets;
use crate::eval::queries::keeps_source;
use crate::input::Profile;
use crate::limits::{ALTERNATIVES, Held};
use crate::model::{
    Assigned, Closure, Cx, Env, Forced, LAZY_READINGS, LAZY_READINGS_REASON, Lazy, Reading,
    ReadingKey, Recorded, Scope, Unrolling,
};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Enumeration, Function, Members, Value};

/// The refusal of a table of values for a function whose domain may hold a
/// spare layout code.
pub(crate) const VARYING_KEYS: &str = "symbolic function domain";

/// The bindings one binder may enumerate at no cost. More draw on
/// [`Limits::large_values`](crate::Limits::large_values).
pub const BINDING_LIMIT: u128 = 100_000;

/// A number literal (`Num`).
///
/// # Errors
///
/// A refusal of a numeral that is not decimal and of an integer outside the
/// profile's range ([`ops::integer`]).
pub fn num(cx: &mut Cx<'_>, text: &str) -> Result<Value, Error> {
    // Reject malformed numerals in a supplied IR document.
    let value = if !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit()) {
        num_bigint::BigInt::parse_bytes(text.as_bytes(), 10)
    } else {
        None
    };
    let Some(value) = value else {
        return Err(Error::refusal(format!(
            "number literal outside decimal digits: {text}"
        )));
    };
    let key = ops::integer(&value, cx.model.doc.profile)?;
    ops::atom(cx, &key)
}

/// A string literal (`Str`).
///
/// # Errors
///
/// None; the signature of [`ops::atom`].
pub fn string(cx: &mut Cx<'_>, text: &str) -> Result<Value, Error> {
    ops::atom(cx, &Key::Str(text.to_owned()))
}

/// `TRUE` or `FALSE` (`Bool`).
///
/// # Errors
///
/// None; the evaluator's signature.
pub fn boolean(cx: &mut Cx<'_>, flag: bool) -> Result<Value, Error> {
    Ok(Value::Bool(cx.manager.constant(flag)))
}

/// A state variable, primed or not (`Var`). While `Init` or the layout is
/// read, only the unprimed variables assigned so far can be read.
///
/// # Errors
///
/// A refusal of a read the model cannot answer.
pub fn var(cx: &mut Cx<'_>, var: VarId, primed: bool, assigned: &Assigned) -> Result<Value, Error> {
    if !primed && !cx.model.priming {
        read_current(cx);
    }
    let Some(name) = cx.model.names.get(var.index()) else {
        return Err(Error::Bug(format!(
            "state variable {} is outside the specification",
            var.0
        )));
    };
    if cx.model.priming {
        require(!primed, "prime inside a primed expression")?;
        return assigned.get(&var).cloned().ok_or_else(|| {
            Error::FreePrime(format!("primed state read before assignment: {name}"))
        });
    }
    if cx.model.reading_init {
        let value = assigned.get(&var).filter(|_| !primed);
        return value
            .cloned()
            .ok_or_else(|| Error::refusal(format!("{UNBOUND}: {name}")));
    }
    if primed {
        assigned
            .get(&var)
            .cloned()
            .ok_or_else(|| Error::refusal(format!("primed state read before assignment: {name}")))
    } else {
        let mut value = cx.model.state.get(&var).cloned().ok_or_else(|| {
            Error::refusal(if cx.model.init_query {
                format!("{UNBOUND}: {name}")
            } else {
                format!("state read outside the layout: {name}")
            })
        })?;
        // A set operation that the action enumerates yields each member of a
        // state's set once. TLC can hold such a set unnormalized and count a
        // repeated successor, which dive does not (D-028).
        if cx.model.enumerating
            && let Value::Members(members) = &mut value
        {
            std::rc::Rc::make_mut(members).enumeration = Enumeration::Reducible;
        }
        Ok(value)
    }
}

/// `e'` (`Prime`): `e` read in the successor, each state variable as the
/// conjuncts to its left have assigned it, as TLC reads it.
///
/// # Errors
///
/// A refusal in `Init` or the layout, of a prime inside a primed
/// expression, of a variable not yet assigned, and the operand's refusals.
pub fn prime(
    cx: &mut Cx<'_>,
    operand: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    require(!cx.model.reading_init, INIT_PRIME)?;
    require(!cx.model.priming, "prime inside a primed expression")?;
    cx.model.priming = true;
    let result = eval::eval(cx, operand, env, assigned);
    cx.model.priming = false;
    result
}

/// What the refusal of a variable `Init` has not assigned yet says.
pub const UNBOUND: &str = "unbound state read in Init or layout";

/// The refusal of `e'` in `Init`, outside `ENABLED`.
pub const INIT_PRIME: &str = "prime in Init or layout";

/// What the refusal of a primed variable read before its assignment says.
pub const FREE_PRIME: &str = "primed state read before assignment";

/// The refusal of `e'` reading an operator argument, `LET` value or `@`
/// bound outside it to a value of the current state, where its expression
/// was not kept.
pub const STALE_PRIME: &str = "prime of an operator argument or LET value bound outside it";

/// The refusal of `@` in a `LET` operator or `LAMBDA` written inside one
/// `EXCEPT` update and applied under another, where TLC reads the caller's
/// `@` ([`crate::model::Scope::at_hidden`]).
pub const AT_HIDDEN: &str = "@ in a LET operator or LAMBDA applied under another EXCEPT update";

/// Whether a slot bound to `expr` here holds a current-state value that
/// `e'` must not read: `expr` is read outside `e'`, and it is above
/// constant level or its reading, which began when
/// [`Model::stale_reads`](crate::model::Model::stale_reads) was `before`,
/// read the current state or a stale binding. The level alone does not
/// settle it: the IR levels a parameter as constant, and also `x * 2`, since
/// SANY reads the module's `a*b == TRUE`. A lazy
/// `LET` value is marked by its first, eager reading in the same way, so
/// one forced inside `e'` is refused unless its definition is constant.
/// Bound variables range over constant members and are never stale.
#[must_use]
pub fn stale(cx: &Cx<'_>, expr: ExprId, before: u64) -> bool {
    !cx.model.priming
        && (cx.ir.node(expr).level > Level::Constant || cx.model.stale_reads != before)
}

/// Inside `e'`, the refusal of a binding made outside it to a value of the
/// current state; outside, a count of the read, so that a binding read from
/// it is stale too.
pub(crate) fn read_stale(cx: &mut Cx<'_>, stale: bool) -> Result<(), Error> {
    if stale {
        require(!cx.model.priming, STALE_PRIME)?;
        read_current(cx);
    }
    Ok(())
}

/// Counts a read of the current state, for [`stale`].
pub(crate) fn read_current(cx: &mut Cx<'_>) {
    cx.model.stale_reads = cx.model.stale_reads.wrapping_add(1);
}

/// A bound variable, operator argument or `LET` value (`Local`), of the
/// current frame or, for a `LET` operator or `LAMBDA`, of the frame it was
/// created in ([`Env::frame`]). A lazy `LET` value
/// ([`crate::model::Lazy`]) is read here, under this use's context and
/// assignments, in the frame that defines it. Inside `e'`, a slot bound
/// outside it to a value of the current state stands for its expression,
/// which is read in the successor: `a'` is `x'` where `a` is `x`.
///
/// # Errors
///
/// A refusal of a frame the environment does not enclose (`captured
/// local`) and of a slot the frame does not bind, inside `e'` of a slot
/// bound outside it to a value of the current state whose expression was not
/// kept ([`STALE_PRIME`]), and the refusals of the expression read.
#[inline(never)]
pub fn local(
    cx: &mut Cx<'_>,
    local: LocalRef,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let frame = env
        .frame(local.up)
        .ok_or_else(|| Error::refusal("captured local"))?;
    if cx.model.priming
        && frame.is_stale(local.slot)
        && let Some(lazy) = frame.expression(local.slot)
    {
        return cx.nested(|cx| force(cx, &lazy, assigned));
    }
    read_stale(cx, frame.is_stale(local.slot))?;
    if let Some(lazy) = frame.deferred(local.slot, cx.model.query) {
        return force(cx, &lazy, assigned);
    }
    frame
        .locals
        .get(&local.slot)
        .cloned()
        .ok_or_else(|| Error::refusal("unbound local"))
}

/// A lazy `LET` value read under the current context, or its earlier
/// reading under the same context with the partial operator states that
/// reading recorded joined again.
///
/// # Errors
///
/// The definition's refusals, and a stop.
fn force(cx: &mut Cx<'_>, lazy: &Lazy, assigned: &Assigned) -> Result<Value, Error> {
    let key = reading_key(cx);
    let initial = (cx.model.init_query || cx.model.moved).then(|| cx.model.state.clone());
    let earlier = lazy.memo.borrow().get(&key).and_then(|readings| {
        readings
            .iter()
            .find(|forced| forced.assigned == *assigned && forced.initial == initial)
            .cloned()
    });
    if let Some(forced) = earlier {
        return replay(cx, forced);
    }
    if lazy.readings.get() >= LAZY_READINGS {
        return Err(Error::refusal(LAZY_READINGS_REASON));
    }
    lazy.readings.set(lazy.readings.get() + 1);
    cx.model.partial_logs.push(OrderedMap::new());
    let before = cx.model.stale_reads;
    let value = eval::eval(cx, lazy.body, &lazy.env, assigned);
    let current = cx.model.stale_reads != before;
    let recorded = recorded(cx);
    let value = value?;
    lazy.memo.borrow_mut().entry(key).or_default().push(Forced {
        assigned: assigned.clone(),
        initial,
        value: value.clone(),
        current,
        recorded,
    });
    Ok(value)
}

/// The conditions a lazy reading is made under.
pub(crate) fn reading_key(cx: &Cx<'_>) -> ReadingKey {
    (
        cx.context.clone(),
        cx.model.choose_guard.clone(),
        cx.model.deferring,
        cx.action_formula,
        cx.model.reading_init,
        cx.model.priming,
    )
}

/// The value of an earlier reading, with the partial operator states it
/// recorded joined again and its read of the current state counted.
///
/// # Errors
///
/// A stop.
fn replay(cx: &mut Cx<'_>, forced: Forced) -> Result<Value, Error> {
    if forced.current {
        read_current(cx);
    }
    rejoin(cx, &forced.recorded)?;
    Ok(forced.value)
}

/// Joins again the partial operator states an earlier reading recorded.
///
/// # Errors
///
/// A stop.
pub(crate) fn rejoin(cx: &mut Cx<'_>, recorded: &[Recorded]) -> Result<(), Error> {
    for (deferred, reason, bad) in recorded {
        cx.model.partials_met += 1;
        ops::record(cx, *deferred, reason, bad)?;
    }
    Ok(())
}

/// What the innermost reading recorded, whose log ends here.
pub(crate) fn recorded(cx: &mut Cx<'_>) -> Vec<Recorded> {
    cx.model
        .partial_logs
        .pop()
        .unwrap_or_default()
        .iter()
        .map(|((deferred, reason), bad)| (*deferred, reason.clone(), bad.clone()))
        .collect()
}

/// A declared constant (`Const`).
///
/// # Errors
///
/// A refusal of a constant without a value.
pub fn constant(cx: &mut Cx<'_>, constant: ConstId) -> Result<Value, Error> {
    match cx.model.constants.get(constant.index()) {
        Some(Some(value)) => Ok(value.clone()),
        Some(None) => Err(Error::refusal("unbound constant")),
        None => Err(Error::Bug(format!(
            "constant {} is outside the document",
            constant.0
        ))),
    }
}

/// A definition without arguments (`Def`): its configured value when the
/// configuration overrides it, its body otherwise.
///
/// # Errors
///
/// The refusals of [`call`] and of the body.
pub fn def(cx: &mut Cx<'_>, def: DefId, env: &Env, assigned: &Assigned) -> Result<Value, Error> {
    if let Some(value) = cx.model.overrides.get(&def) {
        return Ok(value.clone());
    }
    let reading = if let Some(known) = cx.model.constant_defs.get(&def) {
        *known
    } else {
        let found = denotes_constant(cx, def);
        cx.model.constant_defs.insert(def, found);
        found
    };
    let Some(reading) = reading else {
        return read_def(cx, def, env, assigned);
    };
    let enumerated = cx.model.reading_init || cx.model.enumerating;
    let kept = (def, enumerated && reading == Reading::ByMode);
    if let Some(value) = cx.model.constant_sets.get(&kept) {
        return Ok(value.clone());
    }
    let met = cx.model.partials_met;
    let value = read_def(cx, def, env, assigned)?;
    if cx.model.partials_met == met && everywhere(cx, &value)? {
        cx.model.constant_sets.insert(kept, value.clone());
    }
    Ok(value)
}

fn read_def(cx: &mut Cx<'_>, def: DefId, env: &Env, assigned: &Assigned) -> Result<Value, Error> {
    let (body, frame) = call(cx, def, &[], env, assigned)?;
    eval::eval(cx, body, &frame, assigned)
}

/// Whether `value`, read here without meeting a partial operator, is a set
/// that every reader would read the same: its members do not depend on the
/// state, and this reading was in a context some state reaches. In a context
/// that no state reaches, a partial operator that fails goes unnoticed.
fn everywhere(cx: &mut Cx<'_>, value: &Value) -> Result<bool, Error> {
    let Value::Members(members) = value else {
        return Ok(false);
    };
    if !members
        .items
        .values()
        .all(|when| cx.manager.is_true(when) || cx.manager.is_false(when))
    {
        return Ok(false);
    }
    let mut reached = legal_codes(cx)?;
    for guard in [cx.context.clone(), cx.model.choose_guard.clone()]
        .into_iter()
        .flatten()
    {
        reached = cx.manager.and(&reached, &guard)?;
    }
    Ok(!cx.manager.is_false(&reached))
}

/// How to read `def` once, when it is a top-level definition without
/// parameters whose value depends on nothing but the constants. The
/// definitions it uses are read too, since a configuration can replace one by
/// a definition of a higher level than SANY recorded. One that the
/// configuration replaces by a value makes it ineligible, and so does one that
/// calls itself, as `B` does where the configuration has `S <- B` and `B`
/// uses `S`.
fn denotes_constant(cx: &Cx<'_>, def: DefId) -> Option<Reading> {
    let ir = cx.ir;
    let top = ir.defs().get(def.index())?;
    if !top.params.is_empty() || top.level != Level::Constant || top.scope != DefScope::TopLevel {
        return None;
    }
    let mut reading = Reading::Same;
    // Whether each definition met so far has been read to its end. One met
    // again before that calls itself.
    let mut finished = BTreeMap::new();
    let mut used = Vec::new();
    let mut pending = vec![(def, false)];
    while let Some((def, read)) = pending.pop() {
        if read {
            finished.insert(def, true);
            continue;
        }
        match finished.insert(def, false) {
            Some(true) => {
                finished.insert(def, true);
                continue;
            }
            Some(false) => return None,
            None => pending.push((def, true)),
        }
        if cx.model.overrides.get(&def).is_some() {
            return None;
        }
        let def = ir.defs().get(def.index())?;
        if def.recursive || changes(def.effects) {
            return None;
        }
        // Its body is documentation.
        if def.std.is_some() {
            continue;
        }
        let mut exprs = vec![def.body];
        while let Some(expr) = exprs.pop() {
            let node = ir.nodes().get(expr.index())?;
            if !reads_constants(&node.expr, node.effects, &mut used) {
                return None;
            }
            if enumerates_by_mode(ir, &node.expr) {
                reading = Reading::ByMode;
            }
            node.expr.for_each_child(|child| exprs.push(child));
        }
        pending.extend(used.drain(..).map(|def| (def, false)));
    }
    Some(reading)
}

/// Whether `expr` by itself is read differently where a set is enumerated:
/// a set operation, which only then works out its enumeration, and a product
/// of literals with an empty one, which `Init` takes as empty. A built-in
/// operator passed as an argument may be a set operation.
fn enumerates_by_mode(ir: &Ir, expr: &Expr) -> bool {
    let empty = |axis: ExprId| matches!(ir.expr(axis), Expr::SetEnum(items) if items.is_empty());
    match expr {
        Expr::Builtin { op, .. } => matches!(
            op,
            BuiltinOp::Cup | BuiltinOp::Cap | BuiltinOp::SetMinus | BuiltinOp::Times
        ),
        Expr::Cartesian(axes) => axes.iter().any(|&axis| empty(axis)),
        Expr::RecordSet(fields) => fields.iter().any(|field| empty(field.value)),
        Expr::Apply { callee, args } => {
            matches!(callee, OpRef::Builtin(_))
                || args.iter().any(|arg| {
                    matches!(
                        arg,
                        Arg::Op {
                            op: OpRef::Builtin(_),
                            ..
                        }
                    )
                })
        }
        _ => false,
    }
}

/// Whether evaluation does or reads something besides a constant value.
fn changes(effects: Effects) -> bool {
    effects.intersects(
        Effects::IMPURE
            .union(Effects::LIVE_TLCGET)
            .union(Effects::READS_LEVEL)
            .union(Effects::USES_ENABLED)
            .union(Effects::TEMPORAL),
    )
}

/// Whether an expression by itself, without its operands and the definitions
/// it adds to `defs`, reads only constants and its own bindings.
fn reads_constants(expr: &Expr, effects: Effects, defs: &mut Vec<DefId>) -> bool {
    if changes(effects) {
        return false;
    }
    let mut operator = |op: &OpRef| match op {
        OpRef::Def(def) => {
            defs.push(*def);
            true
        }
        OpRef::Param(_) | OpRef::Builtin(_) => true,
        OpRef::Std(op) => *op != StdOp::TlcJavaTime,
        OpRef::Const(_) | OpRef::Subst(_) | OpRef::Unbound(_) => false,
    };
    match expr {
        Expr::Bool(_)
        | Expr::Num(_)
        | Expr::Str(_)
        | Expr::Const(_)
        | Expr::Local(_)
        | Expr::Builtin { .. }
        | Expr::Junction { .. }
        | Expr::Not(_)
        | Expr::Implies(..)
        | Expr::Equiv(..)
        | Expr::If { .. }
        | Expr::Case { .. }
        | Expr::Quant { .. }
        | Expr::SetFilter { .. }
        | Expr::SetMap { .. }
        | Expr::FcnCons { .. }
        | Expr::SetEnum(_)
        | Expr::Tuple(_)
        | Expr::Record(_)
        | Expr::RecordSet(_)
        | Expr::FcnSet { .. }
        | Expr::Cartesian(_)
        | Expr::FcnApply { .. }
        | Expr::RecordSelect { .. }
        | Expr::Except { .. }
        | Expr::ExceptAt => true,
        Expr::Def(def) => operator(&OpRef::Def(*def)),
        Expr::Apply { callee, args } => {
            operator(callee)
                && args.iter().all(|arg| match arg {
                    Arg::Expr { .. } => true,
                    Arg::Op { op, .. } => operator(op),
                })
        }
        Expr::Let { defs: local, .. } => {
            defs.extend(local.iter().copied());
            true
        }
        _ => false,
    }
}

/// An application of a user operator (`Apply`), named directly or through
/// an operator parameter of the current frame.
///
/// # Errors
///
/// The refusals of [`apply_call`] and of the body.
pub fn apply(
    cx: &mut Cx<'_>,
    op: &OpRef,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    if let Some(comparison) = env.comparison(op) {
        return super::numeric::apply_std(cx, comparison, args, env, assigned);
    }
    let (bound, through) = callee(cx, op, env)?;
    // A configured value replaces the definition, also where it is applied
    // by name: the root module's `Nat` beside an `INSTANCE` copy of it.
    if args.is_empty()
        && let Some(value) = cx.model.overrides.get(&bound.def)
    {
        return Ok(value.clone());
    }
    // The method of the pinned `Bits.class` replaces the definition's body.
    let native = cx.ir.defs().get(bound.def.index()).and_then(|def| def.std);
    if native == Some(StdOp::BitsAnd) {
        let values = args
            .iter()
            .map(|arg| match arg {
                Arg::Expr { expr, .. } => eval::eval(cx, *expr, env, assigned),
                Arg::Op { .. } => Err(Error::refusal("operator argument")),
            })
            .collect::<Result<Vec<_>, _>>()?;
        return super::numeric::numeric(cx, StdOp::BitsAnd, &values);
    }
    recursion::called(cx, bound.def, |cx| {
        let (body, frame) = call_frame(cx, bound, args, env, assigned, through)?;
        let value = eval::eval(cx, body, &frame, assigned);
        named_recursion(cx, &frame, value)
    })
}

/// `result` of reading the body of `frame`'s operator, with a nesting refusal
/// inside a recursive definition naming it: nothing showed that its recursion
/// ends, and it is never cut short.
///
/// # Errors
///
/// `result`'s, renamed.
pub(crate) fn named_recursion<T>(
    cx: &Cx<'_>,
    frame: &Env,
    result: Result<T, Error>,
) -> Result<T, Error> {
    let (Some(unrolling), Err(Error::Refusal(reason))) = (frame.unrolling, &result) else {
        return result;
    };
    if !reason.starts_with(NESTING) {
        return result;
    }
    Err(Error::refusal(recursion_limit(cx, unrolling)))
}

fn recursion_limit(cx: &Cx<'_>, unrolling: Unrolling) -> String {
    let definition = match unrolling {
        Unrolling::Operator(def) => format!("RECURSIVE operator {}", cx.ir.def(def).name),
        Unrolling::Function(body) => format!("{ENDLESS_FUNCTION}{}", recursion::name(cx, body)),
    };
    format!("{definition}{ENDLESS}")
}

/// How the refusals of an expression nested too deeply begin.
const NESTING: &str = "expression nesting exceeds";
/// How such a refusal ends once [`named_recursion`] has named the recursion.
const ENDLESS: &str = " does not end within the depth limit";

/// How the name of a recursive function begins there.
const ENDLESS_FUNCTION: &str = "recursive function ";

/// Whether `error` refuses a recursive function that does not end.
pub(crate) fn endless_function(error: &Error) -> bool {
    matches!(error, Error::Refusal(reason)
        if reason.starts_with(ENDLESS_FUNCTION) && reason.ends_with(ENDLESS))
}

/// Whether `error` refuses an expression nested too deeply, named or not.
pub(crate) fn too_deep(error: &Error) -> bool {
    matches!(error, Error::Refusal(reason)
        if reason.starts_with(NESTING) || reason.ends_with(ENDLESS))
}

/// The operator an operator names, with the frame it encloses: a user
/// definition ([`closure`]), or the operator an operator parameter of this
/// frame or an enclosing one is bound to. The flag tells the second.
///
/// # Errors
///
/// A refusal of an enclosing frame the environment does not hold
/// (`captured local`), of an unbound parameter, of a standard, built-in,
/// constant or substituted operator, and the refusals of [`closure`].
fn callee(cx: &Cx<'_>, callee: &OpRef, env: &Env) -> Result<(Closure, bool), Error> {
    match callee {
        OpRef::Def(def) => Ok((closure(cx, *def, env)?, false)),
        OpRef::Param(local) => {
            let bound = env
                .frame(local.up)
                .ok_or_else(|| Error::refusal("captured local"))?
                .operator(local.slot)
                .cloned()
                .ok_or_else(|| Error::refusal("unbound operator parameter"))?;
            Ok((bound, true))
        }
        _ => Err(Error::refusal(
            "unsupported operator argument or dynamic callee",
        )),
    }
}

/// The definition `def` as an operator named from `env`, with the frame
/// its own frame is enclosed by: none for a top-level definition; for a
/// `LET` operator, the frame of its `LET` as it stood where the operator
/// was defined ([`Env::bind_closure`]); for a `LAMBDA`, the frame of its
/// use. The frame is found by the IR's frame depths, so it is the lexical
/// one, never the caller's.
///
/// # Errors
///
/// A refusal of a `LET` operator named outside the frames of its `LET`.
fn closure(cx: &Cx<'_>, def: DefId, env: &Env) -> Result<Closure, Error> {
    let Some(definition) = cx.ir.defs().get(def.index()) else {
        return Err(Error::Bug(format!(
            "definition {} is outside the specification",
            def.0
        )));
    };
    let outer = || {
        definition
            .depth
            .checked_sub(1)
            .and_then(|depth| env.depth().checked_sub(depth))
            .and_then(|up| env.frame(up))
    };
    let parent = match definition.scope {
        DefScope::Local { .. } => Some(outer().and_then(|frame| frame.closure(def)).ok_or_else(
            || Error::refusal(format!("LET operator outside its LET: {}", definition.name)),
        )?),
        DefScope::Inline { .. } => Some(Rc::new(
            outer()
                .ok_or_else(|| Error::refusal("captured local"))?
                .clone(),
        )),
        _ => None,
    };
    Ok(Closure { def, parent })
}

/// The body and frame of an application (`Apply`): [`call`] on the
/// definition `callee` names. A `LAMBDA` is called only through the
/// operator parameter it was passed to.
///
/// # Errors
///
/// The refusals of `callee` and of [`call`].
pub fn apply_call(
    cx: &mut Cx<'_>,
    op: &OpRef,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Result<(ExprId, Env), Error> {
    let (bound, through) = callee(cx, op, env)?;
    call_frame(cx, bound, args, env, assigned, through)
}

/// The value of the user operator `op` applied to `values`, already
/// evaluated, as a fold applies its operator argument.
///
/// # Errors
///
/// The refusals of [`apply_call`] and of the body.
pub(super) fn apply_values(
    cx: &mut Cx<'_>,
    op: &OpRef,
    values: Vec<Value>,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let (bound, _) = callee(cx, op, env)?;
    let count = values.len();
    // An operator argument, so a `LAMBDA` may be applied.
    let (body, frame) = open_frame(cx, bound, count, env, true, |_, frame, _| {
        for (slot, value) in (0_u32..).zip(values) {
            frame.locals.insert(Slot(slot), value);
        }
        Ok(())
    })?;
    let value = eval::eval(cx, body, &frame, assigned);
    named_recursion(cx, &frame, value)
}

/// The body of a user operator and the environment of its arguments:
/// the Python engine's `call`. The arguments are evaluated left to right in
/// the caller's environment; the frame binds slot `i` to argument `i` and
/// nothing else. An argument whose reading meets a partial operator is bound
/// [`Lazy`], as a `LET` value is, and read where the body uses it. An operator argument is bound by name in the frame's
/// operators.
///
/// # Errors
///
/// A refusal of a definition the configuration replaces by a value, of an
/// instantiated or standard operator or a local one other than a
/// `LET` operator with parameters, of a wrong number of arguments, of a
/// built-in, standard, constant or substituted operator passed as an
/// argument, and the arguments' refusals.
pub fn call(
    cx: &mut Cx<'_>,
    def: DefId,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Result<(ExprId, Env), Error> {
    let bound = closure(cx, def, env)?;
    call_frame(cx, bound, args, env, assigned, false)
}

/// [`call`] of `bound`, also admitting a `LAMBDA` when `through` says the
/// definition was reached through an operator parameter. A `LET` operator
/// or `LAMBDA` runs in its own frame, enclosed by the frame it was created
/// in, whose names its body reads. Kept out of line, as `call` was, so
/// that the action walker's frame stays small on long conjunctions.
#[inline(never)]
fn call_frame(
    cx: &mut Cx<'_>,
    bound: Closure,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
    through: bool,
) -> Result<(ExprId, Env), Error> {
    open_frame(
        cx,
        bound,
        args.len(),
        env,
        through,
        |cx, frame, operators| {
            for (index, arg) in args.iter().enumerate() {
                let slot = u32::try_from(index).map_err(|_| {
                    Error::Bug("an operator with more than 2^32 arguments".to_owned())
                })?;
                match arg {
                    Arg::Expr { expr, .. } => {
                        let before = cx.model.stale_reads;
                        // A recursive function stands for its definition.
                        if let Some(function) = recursion::named(cx, *expr, env)? {
                            frame.mark_stale(Slot(slot), stale(cx, *expr, before));
                            frame.bind_shared(Slot(slot), function);
                            continue;
                        }
                        let value = read_or_defer(cx, *expr, env, assigned)?;
                        let current = stale(cx, *expr, before);
                        frame.mark_stale(Slot(slot), current);
                        // Binding a value is not reading it.
                        cx.model.stale_reads = before;
                        match value {
                            Some(value) => {
                                if keeps_source(cx, *expr, env, current) {
                                    let source = Lazy::new(*expr, env.clone());
                                    frame.bind_source(Slot(slot), source, cx.model.query);
                                }
                                frame.locals.insert(Slot(slot), value);
                            }
                            // TLC reads an argument where the body uses it.
                            None => frame.bind_lazy(Slot(slot), Lazy::new(*expr, env.clone())),
                        }
                    }
                    Arg::Op { op, .. } => {
                        if let Some(comparison) = env.comparison(op) {
                            frame.bind_comparison(Slot(slot), comparison);
                        } else if matches!(op, OpRef::Def(_) | OpRef::Param(_)) {
                            let (bound, _) = callee(cx, op, env)?;
                            operators.insert(Slot(slot), bound);
                        } else {
                            return Err(Error::refusal("operator argument"));
                        }
                    }
                }
            }
            Ok(())
        },
    )
}

/// The frame of a call of `bound` with `count` arguments, which `fill` binds.
fn open_frame(
    cx: &mut Cx<'_>,
    bound: Closure,
    count: usize,
    env: &Env,
    through: bool,
    fill: impl FnOnce(&mut Cx<'_>, &mut Env, &mut OrderedMap<Slot, Closure>) -> Result<(), Error>,
) -> Result<(ExprId, Env), Error> {
    let Closure { def, parent } = bound;
    require(
        !cx.model.overrides.contains_key(&def),
        "operator or layout body replaced by a value",
    )?;
    let ir = cx.ir;
    let Some(definition) = ir.defs().get(def.index()) else {
        return Err(Error::Bug(format!(
            "definition {} is outside the specification",
            def.0
        )));
    };
    require(
        (matches!(
            definition.scope,
            DefScope::TopLevel | DefScope::Local { .. }
        ) || (through && matches!(definition.scope, DefScope::Inline { .. })))
            && definition.source.is_none()
            && definition.std.is_none(),
        &format!(
            "local, instantiated, recursive or standard operator: {}",
            definition.name
        ),
    )?;
    require(count == definition.params.len(), "operator arity")?;
    let mut frame = Env::default();
    frame.unrolling = definition.recursive.then_some(Unrolling::Operator(def));
    let mut operators = OrderedMap::new();
    fill(cx, &mut frame, &mut operators)?;
    // A body written inside an update and applied under another reads the
    // caller's `@` in TLC.
    let at_hidden = cx.model.doc.profile == Profile::Tlc
        && parent
            .as_ref()
            .and_then(|parent| parent.at_update())
            .is_some_and(|enclosing| env.at_update() != Some(enclosing));
    if parent.is_some() || !operators.is_empty() {
        frame.scope = Some(Rc::new(Scope {
            at_hidden,
            operators,
            parent,
            closures: OrderedMap::new(),
        }));
    }
    // Each frame is enclosed by its lexical parent, so that `up` counts
    // frames as the IR does.
    if frame.depth() != definition.depth {
        return Err(Error::Bug(format!(
            "the frame of {} is not at its depth",
            definition.name
        )));
    }
    Ok((definition.body, frame))
}

/// The next combination of `positions` below `sizes`, the last position
/// varying fastest: `itertools.product`'s order. `false` after the last.
fn advance(positions: &mut [usize], sizes: &[usize]) -> bool {
    for (position, size) in positions.iter_mut().zip(sizes).rev() {
        *position += 1;
        if *position < *size {
            return true;
        }
        *position = 0;
    }
    false
}

/// A binding or a set filter needs one key per member. Expand finite
/// sets of records and of functions on `1..n` here, leaving structural Init
/// and assignment choices to work with the individual fields.
pub(super) fn binder_domain(cx: &mut Cx<'_>, domain: Value) -> Result<Value, Error> {
    match domain {
        Value::PowerSet(power) => ops::subset_choices(cx, &power.domain),
        Value::RecordSpace(_) => Ok(super::records::record_choices(cx, &domain)?.unwrap_or(domain)),
        Value::FunctionSpace(space) => Ok(match super::records::function_choices(cx, &space)? {
            Some(tuples) => tuples.into(),
            None => Value::FunctionSpace(space),
        }),
        other => Ok(other),
    }
}

/// The bindings of a binder, in domain order. Base body of the
/// [`bindings`](crate::dialect::Dialect::bindings) hook.
///
/// The domains are read bound by bound, each before the next bound is
/// checked; then every combination of members is emitted with the last
/// variable varying fastest. A binding's environment is the caller's with
/// each slot bound to its member, and its guard is the conjunction of the
/// members' conditions. A tuple pattern `<<a, b>> \in S` takes one member
/// of `S` per binding, whose key is emitted, and binds each name to a
/// component of it; a member that is no tuple of that length is TLC's
/// error where its condition can hold.
///
/// # Errors
///
/// A refusal of an unbounded binder, of a domain that is not a set, of more
/// than one binding group where one is expected, of more than 100000
/// bindings, of a tuple pattern over a member of another shape, and the
/// domains' and `emit`'s refusals.
pub fn bindings(
    cx: &mut Cx<'_>,
    binder: &Binder<'_>,
    env: &Env,
    assigned: &Assigned,
    emit: &mut EmitBinding<'_>,
) -> Result<(), Error> {
    let groups = groups(cx, binder, env, assigned)?;
    require(
        !groups.is_empty() && (groups.len() == 1 || binder.multiple),
        "expected a single bound variable",
    )?;
    let sizes: Vec<usize> = groups
        .iter()
        .map(|group| group.members.items.len())
        .collect();
    // Python's `math.prod` is exact: an empty domain makes any product 0.
    let total = if sizes.contains(&0) {
        0
    } else {
        sizes.iter().fold(1_u128, |product, &size| {
            product.saturating_mul(u128::try_from(size).unwrap_or(u128::MAX))
        })
    };
    cx.limits.bindings(total)?;
    if total == 0 {
        return Ok(());
    }
    let mut positions = vec![0; groups.len()];
    loop {
        let mut keys = Vec::with_capacity(groups.len());
        let mut guards = Vec::with_capacity(groups.len());
        let mut scope = env.clone();
        for (group, &position) in groups.iter().zip(&positions) {
            let (key, when) = group.bind(cx, position, &mut scope)?;
            keys.push(key);
            guards.push(when);
        }
        let guard = cx.manager.conjunction(&guards)?;
        emit(cx, &keys, guard, &scope)?;
        if !advance(&mut positions, &sizes) {
            return Ok(());
        }
    }
}

/// A domain that a binder walks: for one name, or for the names of a tuple
/// pattern.
struct Group<'b> {
    slots: &'b [Slot],
    tuple: bool,
    members: Rc<Members>,
    /// The members' values, when they are functions without a key. Their keys
    /// in `members` then only order them.
    functions: Option<Rc<[Value]>>,
}

impl Group<'_> {
    /// Binds the member at `position` in `scope`. Gives its key and where it
    /// is a member.
    fn bind(&self, cx: &mut Cx<'_>, position: usize, scope: &mut Env) -> Result<(Key, Bdd), Error> {
        let outside = || Error::Bug("a binding outside its domain".to_owned());
        let (key, when) = self.members.items.get_index(position).ok_or_else(outside)?;
        let parts = match key {
            Key::Tuple(parts) if self.tuple => parts.as_slice(),
            _ => std::slice::from_ref(key),
        };
        for (slot, part) in self.slots.iter().zip(parts) {
            let value = match &self.functions {
                Some(values) => values.get(position).cloned().ok_or_else(outside)?,
                None => ops::bound_value(cx, part)?,
            };
            scope.locals.insert(*slot, value);
        }
        Ok((key.clone(), when.clone()))
    }
}

/// The domains of `binder`, each read before the next bound is checked.
fn groups<'b>(
    cx: &mut Cx<'_>,
    binder: &Binder<'b>,
    env: &Env,
    assigned: &Assigned,
) -> Result<Vec<Group<'b>>, Error> {
    let mut groups = Vec::new();
    for (index, bound) in binder.bounds.iter().enumerate() {
        let Bound {
            vars,
            tuple,
            domain: Some(expr),
        } = bound
        else {
            return Err(Error::refusal("unbounded binder"));
        };
        if *tuple {
            require(
                !vars.is_empty() && vars.iter().collect::<BTreeSet<_>>().len() == vars.len(),
                "expected distinct names in a bounded tuple pattern",
            )?;
        }
        let known = match binder.known_domains {
            None => None,
            Some(known) => Some(known.get(index).cloned().ok_or_else(|| {
                Error::Bug("a binder with fewer known domains than bounds".to_owned())
            })?),
        };
        let (members, functions) =
            walked(cx, *expr, known, binder.by_value && !*tuple, env, assigned)?;
        if *tuple {
            groups.push(Group {
                slots: vars,
                tuple: true,
                members: tuples_of(cx, &members, vars.len())?,
                functions: None,
            });
        } else {
            groups.extend(vars.chunks(1).map(|slot| Group {
                slots: slot,
                tuple: false,
                members: Rc::clone(&members),
                functions: functions.clone(),
            }));
        }
    }
    Ok(groups)
}

/// The members of a domain, and [`Group::functions`].
type Walked = (Rc<Members>, Option<Rc<[Value]>>);

/// The members of the domain `expr`, whose value is `known` when the caller
/// has read it. Those of a set of functions that have no keys are given with
/// their values when `by_value` allows it.
fn walked(
    cx: &mut Cx<'_>,
    expr: ExprId,
    known: Option<Value>,
    by_value: bool,
    env: &Env,
    assigned: &Assigned,
) -> Result<Walked, Error> {
    let domain = match known {
        Some(domain) => domain,
        None => dialect::member_domain(cx, expr, env, assigned)?,
    };
    match binder_domain(cx, domain)? {
        Value::Members(members) => Ok((members, None)),
        Value::Functions(listed) if by_value => {
            let (members, values) = functions::split(&listed);
            Ok((members, Some(values)))
        }
        Value::FunctionSpace(space) if by_value => match functions::listed(cx, &space)? {
            Some(members) => {
                let (members, values) = functions::split(&members);
                Ok((members, Some(values)))
            }
            None => Err(Error::refusal("binder over a non-atomic set")),
        },
        _ => Err(Error::refusal("binder over a non-atomic set")),
    }
}

/// The members of `set` that a tuple pattern of `arity` names binds: those
/// that can be there and are tuples of that length. Any other member that
/// can be there is TLC's error where it is read.
fn tuples_of(cx: &mut Cx<'_>, set: &Members, arity: usize) -> Result<Rc<Members>, Error> {
    let mut items = OrderedMap::new();
    for (key, when) in set.items.iter() {
        if cx.manager.is_false(when) {
            continue;
        }
        match key {
            Key::Tuple(parts) if parts.len() == arity => {
                items.insert(key.clone(), when.clone());
            }
            // A spare code of a layout field is no value.
            _ if key.is_padding() => {
                let legal = legal_codes(cx)?;
                let valid = cx.manager.and(when, &legal)?;
                ops::partial(cx, &valid, TUPLE_ARITY)?;
            }
            _ => ops::partial(cx, when, TUPLE_ARITY)?,
        }
    }
    Ok(Rc::new(Members::new(items, set.enumeration)))
}

/// The refusal of a tuple pattern over a member of another shape.
const TUPLE_ARITY: &str = "tuple binder arity differs from domain element";

/// `[domain -> range]` (`FcnSet`).
///
/// # Errors
///
/// The operands' refusals.
pub fn fcn_set(
    cx: &mut Cx<'_>,
    domain: ExprId,
    range: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let domain = eval::eval(cx, domain, env, assigned)?;
    let range = eval::eval(cx, range, env, assigned)?;
    Ok(Value::function_space(domain, range))
}

/// Whether every state a search reaches binds `key`, which is no integer: a
/// spare layout code can make `guard` false although no state holds it.
pub(super) fn always_bound(cx: &mut Cx<'_>, key: &Key, guard: &Bdd) -> Result<bool, Error> {
    if matches!(key, Key::Int(_)) || cx.manager.is_false(guard) {
        return Ok(false);
    }
    let legal = legal_codes(cx)?;
    let absent = cx.manager.not(guard)?;
    let reached = cx.manager.and(&absent, &legal)?;
    Ok(cx.manager.is_false(&reached))
}

/// `[x \in S |-> e]` (`FcnCons`).
///
/// # Errors
///
/// A refusal of a spare layout code as a key, a nonscalar element of a
/// sequence with changing length, and the
/// binder's and the body's refusals.
pub fn fcn_cons(
    cx: &mut Cx<'_>,
    bounds: &[Bound],
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
        by_value: false,
    };
    let mut out = OrderedMap::new();
    let mut conditional = OrderedMap::new();
    dialect::bindings(cx, &binder, env, assigned, &mut |cx, keys, guard, scope| {
        // Several variables make a function of tuples.
        let key = match keys {
            [key] => key.clone(),
            _ => Key::Tuple(keys.to_vec()),
        };
        // A spare code is not a key. Only discard it after proving
        // that the binding cannot hold on a legal state.
        if key.holds_padding() {
            let legal = legal_codes(cx)?;
            let reached = cx.manager.and(&guard, &legal)?;
            require(cx.manager.is_false(&reached), VARYING_KEYS)?;
            return Ok(());
        }
        let value = if cx.manager.is_true(&guard) || always_bound(cx, &key, &guard)? {
            eval::eval(cx, body, scope, assigned)?
        } else {
            // A difference can retain keys from its right operand with
            // a false guard, including a spare code of a state field.
            // They are never bound, so they impose no key type.
            if cx.manager.is_false(&guard) {
                return Ok(());
            }
            let value = ops::narrowed(cx, &guard, |cx| eval::eval(cx, body, scope, assigned))?;
            conditional.insert(key.clone(), guard);
            value
        };
        out.insert(key, value);
        Ok(())
    })?;
    with_domain(cx, out, &conditional)
}

/// `[x \in S |-> 1]`, which is `SetToBag(S)`, for the members of `S`.
pub(super) fn ones(cx: &mut Cx<'_>, set: &Members) -> Result<Value, Error> {
    let one: Value = Atom::from_iter([(Key::Int(1), cx.manager.constant(true))]).into();
    let mut out = OrderedMap::new();
    let mut conditional = OrderedMap::new();
    for (key, guard) in super::records::without_spares(cx, set)?.items.iter() {
        if cx.manager.is_false(guard) {
            continue;
        }
        if !cx.manager.is_true(guard) && !always_bound(cx, key, guard)? {
            conditional.insert(key.clone(), guard.clone());
        }
        out.insert(key.clone(), one.clone());
    }
    with_domain(cx, out, &conditional)
}

/// The function with the entries `out`, each there where `conditional` says,
/// and always when it says nothing.
fn with_domain(
    cx: &mut Cx<'_>,
    out: OrderedMap<Key, Value>,
    conditional: &OrderedMap<Key, Bdd>,
) -> Result<Value, Error> {
    if conditional.is_empty() {
        return Ok(Function(out).into());
    }
    if let Some(sequence) = super::structural::from_positions(cx, &out, conditional)? {
        return Ok(sequence.into());
    }
    // Deleting a key can leave holes. Preserve each position's guard
    // so the remaining results stay at their original indices.
    let mut sparse = crate::value::SparseFunction::default();
    ops::comparable([out.keys()])?;
    for (key, value) in out {
        let present = conditional
            .get(&key)
            .cloned()
            .unwrap_or_else(|| cx.manager.constant(true));
        sparse.0.insert(key, (present, value));
    }
    Ok(Value::Sparse(std::rc::Rc::new(sparse)))
}

/// `\A` or `\E` over finite domains (`Quant`). The body is evaluated under
/// every binding, also one whose guard is false; its partial operators count
/// only where TLC reads it.
///
/// # Errors
///
/// [`choose`](super::choose::choose)'s refusals for `CHOOSE`, and the
/// binder's and the body's refusals.
pub fn quant(
    cx: &mut Cx<'_>,
    kind: QuantKind,
    bounds: &[Bound],
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    // The Python engine checks the kind before it starts the bindings'
    // generator, so before any domain is read.
    let forall = match kind {
        QuantKind::Forall => true,
        QuantKind::Exists => false,
        QuantKind::Choose => return super::choose::choose(cx, bounds, body, env, assigned),
    };
    if bounds.iter().any(|bound| bound.domain.is_none()) {
        super::choose::unbounded(cx, "unbounded binder")?;
        return Ok(Value::Bool(cx.manager.constant(false)));
    }
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
        by_value: true,
    };
    // TLC stops at the first binding that decides the quantifier, so a
    // partial operator in a later one is not read there. Only when a reading
    // meets a partial operator is the walk repeated, each body then read in
    // TLC's order where the earlier bindings have not decided. Partial-free
    // walks keep their contexts, and so the readings of lazy values. Where
    // that order is not known here, the eager reading stands. It also stands
    // for `\E` in action position: TLC walks the body at every binding, as it
    // walks every disjunct, whether or not one has decided.
    let checkpoint = Checkpoint::new(cx);
    let mut ordered = forall || !cx.action_formula;
    let walked = checkpoint.read(cx, |cx| {
        quant_walk(cx, forall, &binder, body, env, assigned, &mut ordered)
    });
    let result = if ordered && checkpoint.rewind_if_partial(cx, &walked) {
        stopping_walk(cx, forall, &binder, body, env, assigned)?
    } else {
        walked?
    };
    Ok(Value::Bool(result))
}

/// Where `key` comes among its kind in TLC's order of a set's members.
/// `None` for kinds whose order is not known from the key: TLC orders
/// strings and model values by their first appearance in the module.
fn order_of(key: &Key) -> Option<(u8, BigInt)> {
    match key {
        Key::Bool(value) => Some((0, BigInt::from(u8::from(*value)))),
        Key::Int(value) => Some((1, BigInt::from(*value))),
        Key::BigInt(value) => Some((1, value.clone())),
        _ => None,
    }
}

/// The conjunction (`forall`) or disjunction of the body over the bindings,
/// every body read. `ordered` is cleared by a binding without an
/// [`order_of`] its keys.
fn quant_walk(
    cx: &mut Cx<'_>,
    forall: bool,
    binder: &Binder<'_>,
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
    ordered: &mut bool,
) -> Result<Bdd, Error> {
    let mut result = cx.manager.constant(forall);
    dialect::bindings(cx, binder, env, assigned, &mut |cx, keys, guard, scope| {
        *ordered &= keys.iter().all(|key| order_of(key).is_some());
        let value = ops::narrowed(cx, &guard, |cx| eval::eval(cx, body, scope, assigned))?;
        let value = dialect::boolean(cx, &value)?;
        result = fold(cx, forall, &result, &guard, &value)?;
        Ok(())
    })?;
    Ok(result)
}

/// The bindings with their guards in TLC's order: the members ascending, the
/// first bound variable varying fastest. False when a member has no
/// [`order_of`].
pub(crate) fn ordered_bindings(
    cx: &mut Cx<'_>,
    binder: &Binder<'_>,
    env: &Env,
    assigned: &Assigned,
) -> Result<(Vec<(Bdd, Env)>, bool), Error> {
    let mut all = Vec::new();
    dialect::bindings(cx, binder, env, assigned, &mut |_cx, keys, guard, scope| {
        let order: Vec<_> = keys.iter().rev().map(order_of).collect();
        all.push((order, guard, scope.clone()));
        Ok(())
    })?;
    let ordered = all
        .iter()
        .all(|(order, ..)| order.iter().all(Option::is_some));
    if ordered {
        all.sort_by(|left, right| left.0.cmp(&right.0));
    }
    let all = all.into_iter().map(|(_, guard, scope)| (guard, scope));
    Ok((all.collect(), ordered))
}

/// [`quant_walk`] with each body read only where no earlier binding has
/// decided the result, the bindings taken in TLC's order
/// ([`ordered_bindings`]).
fn stopping_walk(
    cx: &mut Cx<'_>,
    forall: bool,
    binder: &Binder<'_>,
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let (all, _) = ordered_bindings(cx, binder, env, assigned)?;
    let mut result = cx.manager.constant(forall);
    for (guard, scope) in all {
        let undecided = if forall {
            result.clone()
        } else {
            cx.manager.not(&result)?
        };
        let read = cx.manager.and(&guard, &undecided)?;
        let value = ops::narrowed(cx, &read, |cx| eval::eval(cx, body, &scope, assigned))?;
        let value = dialect::boolean(cx, &value)?;
        result = fold(cx, forall, &result, &guard, &value)?;
    }
    Ok(result)
}

/// `result` with the body `value` of the binding under `guard` taken in.
fn fold(
    cx: &mut Cx<'_>,
    forall: bool,
    result: &Bdd,
    guard: &Bdd,
    value: &Bdd,
) -> Result<Bdd, Error> {
    Ok(if forall {
        let outside = cx.manager.not(guard)?;
        let term = cx.manager.or(&outside, value)?;
        cx.manager.and(result, &term)?
    } else {
        let term = cx.manager.and(guard, value)?;
        cx.manager.or(result, &term)?
    })
}

/// `f[x]` (`FcnApply`). The function is evaluated and checked before the
/// argument. An argument whose value depends on the state, such as
/// `who_is_on_bank[bank_of_boat]`, selects `f[k]` under the condition of
/// each live alternative `k` ([`ops::live_alternatives`]), for a function,
/// a tuple or a sequence alike.
///
/// # Errors
///
/// A refusal of a value that is not a function, of an argument that is not
/// a scalar, of an alternative outside the domain, of a spare layout code
/// in a legal state, and the refusals of [`ops::select`].
pub fn fcn_apply(
    cx: &mut Cx<'_>,
    fcn: ExprId,
    arg: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    if let Some(function) = recursion::named(cx, fcn, env)? {
        let argument = eval::eval(cx, arg, env, assigned)?;
        return recursion::apply(cx, &function, &argument, assigned);
    }
    let function = eval::eval(cx, fcn, env, assigned)?;
    if !matches!(
        function,
        Value::Function(_) | Value::Sparse(_) | Value::Atom(_) | Value::Sequence(_)
    ) {
        return Err(Error::refusal("function application"));
    }
    let argument = eval::eval(cx, arg, env, assigned)?;
    apply_value(cx, function, &argument)
}

/// [`fcn_apply`] of an evaluated function and argument.
///
/// # Errors
///
/// Those of [`fcn_apply`].
pub fn apply_value(cx: &mut Cx<'_>, function: Value, argument: &Value) -> Result<Value, Error> {
    let truth;
    let argument = if let Value::Bool(holds) = argument {
        truth = ops::boolean_atom(cx, holds)?;
        &truth
    } else {
        argument
    };
    if let Value::Atom(atom) = argument
        && atom.0.values().all(|when| cx.manager.is_false(when))
    {
        // The argument has no value: a partial operator inside it failed
        // everywhere, which was refused or recorded where it is reached.
        let truth = cx.manager.constant(true);
        ops::partial(cx, &truth, "symbolic function index or binder element")?;
        return Ok(any_of(match &function {
            Value::Function(function) => function.0.values().next(),
            Value::Sparse(map) => map.0.values().next().map(|(_, result)| result),
            _ => None,
        }));
    }
    // A message with set fields is stored as a function on field names, and
    // a function on messages uses the keys of a set of them.
    let written;
    let argument = if matches!(argument, Value::Function(_)) {
        written = super::records::index(cx, argument.clone())?;
        &written
    } else {
        argument
    };
    let function = match function {
        Value::Function(function) => function,
        Value::Sparse(map) => {
            return by_index(cx, argument, |cx, key| super::sparse::read(cx, &map, key));
        }
        Value::Atom(tuples) => {
            return by_index(cx, argument, |cx, key| {
                super::records::component(cx, &tuples, key)
            });
        }
        Value::Sequence(sequence) => {
            return by_index(cx, argument, |cx, key| {
                super::structural::apply(cx, &sequence, key)
            });
        }
        _ => return Err(Error::refusal("function application")),
    };
    if let Some(value) = state_index(cx, &function, argument)? {
        return Ok(value);
    }
    let key = ops::key(cx, argument)?;
    if let Some(member) = function.0.get(&key) {
        return Ok(member.clone());
    }
    let truth = cx.manager.constant(true);
    ops::partial(cx, &truth, "index outside finite function domain")?;
    Ok(any_of(function.0.values().next()))
}

/// A value for an application that TLC never makes. Any value will do, and
/// `result`, one of the function's, has the kind its reader expects.
pub(super) fn any_of(result: Option<&Value>) -> Value {
    result.cloned().unwrap_or_else(|| Atom::default().into())
}

/// The refusal of a function index live on a spare layout code.
pub(crate) const SPARE_INDEX: &str = "function index on a spare layout code";

/// `read(k)` under the condition of each live alternative `k` of a
/// state-dependent index, the last one standing for the rest; `read` of
/// the key of a ground index. `read` records or refuses its own partial
/// operators under the narrowed context.
fn by_index(
    cx: &mut Cx<'_>,
    argument: &Value,
    read: impl Fn(&mut Cx<'_>, &Key) -> Result<Value, Error>,
) -> Result<Value, Error> {
    let Some(alternatives) = ops::live_alternatives(cx, argument, SPARE_INDEX)? else {
        let key = ops::key(cx, argument)?;
        return read(cx, &key);
    };
    // Python reads every alternative before it selects.
    let mut values = Vec::with_capacity(alternatives.len());
    for (key, when) in &alternatives {
        let value = ops::narrowed(cx, when, |cx| read(cx, key))?;
        values.push((when, value));
    }
    let Some((_, mut value)) = values.pop() else {
        // Only spare codes no legal state holds: any value will do.
        return Ok(Atom::default().into());
    };
    let among = index_size(&alternatives);
    for (when, chosen) in values.iter().rev() {
        value = ops::select_among(cx, among, when, chosen, &value)?;
    }
    Ok(value)
}

/// The number of alternatives of an index that is a tuple or a record. One
/// that is a plain scalar counts for nothing, whatever its size.
fn index_size(alternatives: &[(Key, Bdd)]) -> usize {
    match alternatives.first() {
        Some((Key::Tuple(_) | Key::Record(_), _)) => alternatives.len(),
        _ => 0,
    }
}

/// `f[x]` for a scalar `x` with more than one live alternative, or one
/// that is not certain: `f[k]` under the condition of each alternative `k`
/// in turn, the last one standing for the rest. An alternative outside the
/// domain is a partial operator, recorded or refused where TLC applies `f`
/// there ([`ops::partial`]), and left out. `None` when `x` is a set or a
/// ground scalar, which [`ops::key`] reads.
fn state_index(
    cx: &mut Cx<'_>,
    function: &Function,
    argument: &Value,
) -> Result<Option<Value>, Error> {
    let Some(live) = ops::live_alternatives(cx, argument, SPARE_INDEX)? else {
        return Ok(None);
    };
    // Python checks every alternative before it selects.
    let mut members = Vec::with_capacity(live.len());
    for (key, when) in &live {
        match function.0.get(key) {
            Some(member) => members.push((when, member.clone())),
            None => ops::partial(cx, when, "index outside finite function domain")?,
        }
    }
    let Some((_, mut value)) = members.pop() else {
        // Every alternative was recorded, or only spare codes no legal
        // state holds are live.
        return Ok(Some(any_of(function.0.values().next())));
    };
    let among = index_size(&live);
    for (when, chosen) in members.iter().rev() {
        value = ops::select_among(cx, among, when, chosen, &value)?;
    }
    Ok(Some(value))
}

/// Read one element of a set literal, including all construction errors.
fn literal_item(
    cx: &mut Cx<'_>,
    item: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let member = eval::eval(cx, item, env, assigned)?;
    // A function on `1..n` is the tuple of its values.
    let member = super::records::tuple_element(cx, member)?;
    let mut member = super::structural::whole(cx, &member)?;
    if let Value::Bool(function) = &member {
        member = ops::boolean_atom(cx, function)?;
    }
    ops::element(cx, member)
}

/// A membership test on a literal reads every element, then compares in
/// source order until a match. A typed model value may match before an
/// element outside its family, including at a position inside a tuple.
fn typed_literal(
    cx: &mut Cx<'_>,
    value: &Value,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Bdd>, Error> {
    let Expr::SetEnum(items) = &eval::node(cx.ir, set)?.expr else {
        return Ok(None);
    };
    if items.len() < 2 || !matches!(value, Value::Atom(atom) if atom.0.keys().any(ops::typed_model))
    {
        return Ok(None);
    }
    cx.nested(|cx| {
        let members = items
            .iter()
            .map(|&item| literal_item(cx, item, env, assigned))
            .collect::<Result<Vec<_>, _>>()?;
        let mut found = cx.manager.constant(false);
        for member in &members {
            if cx.manager.is_true(&found) {
                break;
            }
            let needed = cx.manager.not(&found)?;
            let equal = ops::narrowed(cx, &needed, |cx| dialect::same(cx, value, member))?;
            found = cx.manager.or(&found, &equal)?;
        }
        Ok(Some(found))
    })
}

/// `{a, b}` (`SetEnum`). A Boolean member becomes a Boolean-valued scalar
/// and a set member the scalar of its [`ops::set_key`]; the set is a
/// literal, so its enumeration is reducible.
///
/// # Errors
///
/// A refusal of a member that is not a scalar and of members of different
/// kinds.
pub fn set_enum(
    cx: &mut Cx<'_>,
    items: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let out = literal_items(cx, items, env, assigned)?;
    ops::comparable_elements(&[&out])?;
    Ok(Members::new(out, Enumeration::Reducible).into())
}

/// A graph product with an empty factor needs no member comparisons.
pub(super) fn literal_members(
    cx: &mut Cx<'_>,
    items: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Members, Error> {
    Ok(Members::new(
        literal_items(cx, items, env, assigned)?,
        Enumeration::Reducible,
    ))
}

/// Evaluate every member before a consumer checks comparability. A
/// cardinality operator can check only the members present in each state.
pub(super) fn literal_items(
    cx: &mut Cx<'_>,
    items: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<OrderedMap<Key, Bdd>, Error> {
    let mut out: OrderedMap<Key, Bdd> = OrderedMap::new();
    for &item in items {
        let Value::Atom(atom) = literal_item(cx, item, env, assigned)? else {
            return Err(Error::refusal("set of nonscalars"));
        };
        for (key, when) in atom.0.iter() {
            let merged = match out.get(key) {
                Some(seen) => cx.manager.or(seen, when)?,
                None => when.clone(),
            };
            out.insert(key.clone(), merged);
        }
    }
    Ok(out)
}

/// A literal term without a call or partial operation.
pub(super) fn immediate(cx: &Cx<'_>, item: ExprId) -> Result<bool, Error> {
    Ok(matches!(
        eval::node(cx.ir, item)?.expr,
        Expr::Bool(_) | Expr::Str(_) | Expr::Num(_) | Expr::Var { primed: false, .. }
    ))
}

/// Only immediate values may be read again without the memoized
/// evaluation of a call or of a nested LET definition.
pub(super) fn simple_literal(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Members>, Error> {
    if cx.model.doc.profile == Profile::Default
        && cx.model.deferring == Some(crate::model::Deferred::Invariants)
        && let Expr::SetEnum(items) = &eval::node(cx.ir, set)?.expr
        && items.len() >= 2
    {
        for &item in items {
            if !immediate(cx, item)? {
                return Ok(None);
            }
        }
        let items = cx.nested(|cx| literal_items(cx, items, env, assigned))?;
        return Ok(Some(Members::new(items, Enumeration::Reducible)));
    }
    Ok(None)
}

/// Read a proved finite product size under the same stale-binding
/// check as a normal local read. All other consumers read the value.
pub(super) fn local_product(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<super::comprehension::ProductSize>, Error> {
    if cx.model.deferring == Some(crate::model::Deferred::Invariants)
        && let Expr::Local(local) = &eval::node(cx.ir, set)?.expr
        && let Some(frame) = env.frame(local.up)
        && !frame.locals.contains_key(&local.slot)
        && let Some(binding) = frame.lazy(local.slot)
        && matches!(eval::node(cx.ir, binding.body)?.expr, Expr::Cartesian(_))
    {
        read_stale(cx, frame.is_stale(local.slot))?;
        return cx.nested(|cx| {
            super::comprehension::product_size(cx, binding.body, &binding.env, assigned)
        });
    }
    Ok(None)
}

/// Recover a local literal in its binding frame, without comparing its
/// members until the consumer needs to distinguish them.
pub(super) fn local_literal(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Members>, Error> {
    if let Expr::Local(local) = &eval::node(cx.ir, set)?.expr
        && let Some(frame) = env.frame(local.up)
        && !frame.locals.contains_key(&local.slot)
        && let Some(binding) = frame.lazy(local.slot)
        && matches!(eval::node(cx.ir, binding.body)?.expr, Expr::SetEnum(_))
    {
        read_stale(cx, frame.is_stale(local.slot))?;
        return simple_literal(cx, binding.body, &binding.env, assigned);
    }
    Ok(None)
}

/// A direct literal may contain the value itself even when comparison
/// between two different elements is undecided (D-062).
fn literal_membership(
    cx: &mut Cx<'_>,
    value: &Value,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Bdd>, Error> {
    if let Some(result) = typed_literal(cx, value, set, env, assigned)? {
        return Ok(Some(result));
    }
    let members = if let Some(members) = local_literal(cx, set, env, assigned)? {
        members
    } else if cx.model.doc.profile == Profile::Default
        && let Expr::SetEnum(items) = &eval::node(cx.ir, set)?.expr
        && items.len() >= 2
    {
        let items = cx.nested(|cx| literal_items(cx, items, env, assigned))?;
        Members::new(items, Enumeration::Reducible)
    } else {
        return Ok(None);
    };
    let tuple;
    let value = if matches!(value, Value::Function(_))
        && members.items.keys().any(|key| matches!(key, Key::Tuple(_)))
    {
        tuple = super::records::tuple_element(cx, value.clone())?;
        &tuple
    } else {
        value
    };
    if let Err(error) = ops::comparable_elements(&[&members.items]) {
        if ops::literal_covers(cx, value, &members)? {
            return Ok(Some(cx.manager.constant(true)));
        }
        return Err(error);
    }
    let space = members.into();
    let result = ops::contains(cx, value, &space);
    ops::source_comparison(cx, result, value, &space, true).map(Some)
}

/// `@` inside an `EXCEPT` update (`ExceptAt`): the `@` of the frame that
/// binds one, this one inside an update or, for a `LET` operator or
/// `LAMBDA` written inside one, the frame of that update. A frame entered
/// by a call of any other operator binds no `@`, and its parents are
/// lexical, so an update around a call never reaches the callee's body.
///
/// # Errors
///
/// A refusal outside an update and inside an operator the update calls
/// that was not written inside it, through the frame of an operator
/// applied under another update in the TLC profile ([`AT_HIDDEN`]), and inside `e'` of an `@`
/// bound outside it ([`STALE_PRIME`]).
pub fn except_at(cx: &mut Cx<'_>, env: &Env) -> Result<Value, Error> {
    let mut frame = env;
    while frame.at.is_none() {
        require(!frame.at_hidden(), AT_HIDDEN)?;
        frame = frame
            .parent()
            .ok_or_else(|| Error::refusal("@ outside the frame of its EXCEPT update"))?;
    }
    let at = frame
        .at
        .as_ref()
        .map(|at| at.value.clone())
        .ok_or_else(|| Error::Bug("@ vanished".to_owned()))?;
    read_stale(cx, frame.at_stale())?;
    Ok(at)
}

/// The value of `value` with the member at `path[depth..]` replaced by the
/// update, `@` standing for the member replaced.
fn replace(
    cx: &mut Cx<'_>,
    value: Value,
    path: &[Key],
    update: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let Some((key, rest)) = path.split_first() else {
        let mut scope = env.clone();
        cx.model.updates += 1;
        scope.set_at(value, cx.model.updates, !cx.model.priming);
        return eval::eval(cx, update, &scope, assigned);
    };
    if let Value::Sparse(map) = &value {
        // An EXCEPT clause updates an existing result only. The guard
        // also applies to a nested path and every use of @ in its body.
        let Some((present, member)) = map.0.get(key) else {
            // TLA+ leaves open whether a key of another kind is there.
            require(
                ops::comparable([map.0.keys().chain([key])]).is_ok()
                    || cx.model.doc.profile == Profile::Default && untyped_model(key),
                "EXCEPT index outside finite function domain",
            )?;
            return Ok(value);
        };
        let replaced = ops::narrowed(cx, present, |cx| {
            replace(cx, member.clone(), rest, update, env, assigned)
        })?;
        let mut copy = (**map).clone();
        copy.0.insert(key.clone(), (present.clone(), replaced));
        return Ok(Value::Sparse(std::rc::Rc::new(copy)));
    }
    if let Value::Sequence(sequence) = &value {
        // A key that is no integer is refused, as `s[key]` is.
        if !matches!(key, Key::Int(_) | Key::BigInt(_)) {
            // An untyped model value is no position (ADR 0172; D-070).
            if !(cx.model.doc.profile == Profile::Default && untyped_model(key)) {
                super::structural::position(cx, sequence, key)?;
            }
            return Ok(value);
        }
        // `s` itself where the index is past its length, without reading
        // `e` there.
        let Some((position, inside)) = super::structural::reaching(cx, sequence, key)? else {
            return Ok(value);
        };
        let Some(member) = sequence.slots.get(position) else {
            return Ok(value);
        };
        let replaced = ops::narrowed(cx, &inside, |cx| {
            replace(cx, member.clone(), rest, update, env, assigned)
        })?;
        let mut replaced = Value::Atom(super::structural::component(cx, &replaced)?);
        // A position past the length keeps its one encoding.
        if !cx.manager.is_true(&inside) {
            replaced = ops::select(cx, &inside, &replaced, member)?;
        }
        let mut copy = (**sequence).clone();
        copy.slots[position] = replaced;
        return Ok(copy.into());
    }
    let function = match value {
        Value::Function(function) => function,
        Value::Atom(records) => {
            return replace_component(cx, &records, key, rest, update, env, assigned);
        }
        _ => return Err(Error::refusal("EXCEPT through a nonfunction")),
    };
    let Some(member) = function.0.get(key) else {
        // `[f EXCEPT ![k] = e]` is `[x \in DOMAIN f |-> IF x = k THEN e ELSE
        // f[x]]`: `f` itself for `k` outside its domain, as Core and TLC
        // give, without reading `e`. Where TLA+ does not say whether `k` is
        // in the domain, as for a string against integers, TLC errors.
        // TLC takes no model value on an interval domain (D-070), and a
        // function value does not say how its domain was written.
        let profile = cx.model.doc.profile;
        let as_interval = profile == Profile::Tlc
            && matches!(key, Key::Model(_))
            && consecutive(function.0.keys());
        if as_interval
            || !function
                .0
                .keys()
                .all(|member| distinct(key, member, profile))
        {
            let truth = cx.manager.constant(true);
            ops::partial(cx, &truth, "EXCEPT index outside finite function domain")?;
        }
        return Ok(Value::Function(function));
    };
    let replaced = replace(cx, member.clone(), rest, update, env, assigned)?;
    let mut copy = (*function).clone();
    copy.0.insert(key.clone(), replaced);
    Ok(copy.into())
}

/// Whether `key` is certainly not the key `member`, a different one: what
/// TLA+ determines in the default profile ([`differ`]), and what TLC
/// compares without an error in its profile ([`tlc_differ`]).
fn distinct(key: &Key, member: &Key, profile: Profile) -> bool {
    match profile {
        Profile::Default => differ(key, member),
        Profile::Tlc => tlc_differ(key, member),
    }
}

/// Whether `keys`, distinct, are the integers of an interval, as of `a..b`.
fn consecutive<'a>(keys: impl Iterator<Item = &'a Key>) -> bool {
    let integers: Option<Vec<i64>> = keys
        .map(|key| match key {
            Key::Int(value) => Some(*value),
            _ => None,
        })
        .collect();
    integers.is_some_and(
        |integers| match (integers.iter().min(), integers.iter().max()) {
            (Some(&low), Some(&high)) => {
                u128::from(high.abs_diff(low)) + 1 == integers.len() as u128
            }
            _ => true,
        },
    )
}

/// A model value with no type, which is unequal to every other value.
fn untyped_model(key: &Key) -> bool {
    matches!(key, Key::Model(name) if ops::model_type(name).is_none())
}

/// Whether two unequal scalars are different values; `None` for a pair that
/// holds a compound value.
fn scalars_differ(left: &Key, right: &Key) -> Option<bool> {
    // A typed model value, `a_x`, compares only within its type.
    let compound = |key: &Key| matches!(key, Key::Tuple(_) | Key::Record(_) | Key::Subset(_));
    Some(match (left, right) {
        (Key::Str(_), Key::Str(_))
        | (Key::Int(_) | Key::BigInt(_), Key::Int(_) | Key::BigInt(_))
        | (Key::Bool(_), Key::Bool(_)) => left != right,
        (Key::Model(a), Key::Model(b)) => {
            let (left, right) = (ops::model_type(a), ops::model_type(b));
            a != b && (left.is_none() || right.is_none() || left == right)
        }
        (Key::Model(name), _) | (_, Key::Model(name)) => ops::model_type(name).is_none(),
        _ if compound(left) || compound(right) => return None,
        _ => false,
    })
}

/// Whether TLA+ determines that `left` and `right` are different (ADR 0172):
/// scalars of one kind, an untyped model value against anything, functions
/// with domains of different sizes (a string is a tuple of its characters),
/// records with other fields, tuples and records with a component that
/// differs, and sets with a member that differs from every member of the
/// other.
fn differ(left: &Key, right: &Key) -> bool {
    if let Some(answer) = scalars_differ(left, right) {
        return answer;
    }
    let missing = |a: &[Key], b: &[Key]| a.iter().any(|a| b.iter().all(|b| differ(a, b)));
    match (left, right) {
        (Key::Str(text), Key::Tuple(members)) | (Key::Tuple(members), Key::Str(text)) => {
            text.chars().count() != members.len()
        }
        (Key::Tuple(members), Key::Record(entries))
        | (Key::Record(entries), Key::Tuple(members)) => members.len() != entries.len(),
        (Key::Tuple(a), Key::Tuple(b)) => {
            a.len() != b.len() || a.iter().zip(b).any(|(a, b)| differ(a, b))
        }
        (Key::Record(a), Key::Record(b)) => {
            a.len() != b.len()
                || a.iter().zip(b).any(|((f, _), (g, _))| f != g)
                || a.iter().zip(b).any(|((_, a), (_, b))| differ(a, b))
        }
        (Key::Subset(a), Key::Subset(b)) => missing(a, b) || missing(b, a),
        _ => false,
    }
}

/// Whether TLC compares `left` and `right` as unequal without an error: it
/// orders tuples by length and then by their first unequal components, and
/// sets by size. Where its order of record fields or set members decides
/// which components it meets, every pair it could meet has to compare.
fn tlc_differ(left: &Key, right: &Key) -> bool {
    if let Some(answer) = scalars_differ(left, right) {
        return answer;
    }
    let compares = |a: &Key, b: &Key| a == b || tlc_differ(a, b);
    match (left, right) {
        (Key::Tuple(a), Key::Tuple(b)) => {
            a.len() != b.len()
                || a.iter()
                    .zip(b)
                    .find(|(a, b)| a != b)
                    .is_some_and(|(a, b)| tlc_differ(a, b))
        }
        (Key::Record(a), Key::Record(b)) => {
            a.len() != b.len()
                || (left != right
                    && a.iter().all(|(field, a)| {
                        b.iter().all(|(other, b)| field != other || compares(a, b))
                    }))
        }
        (Key::Subset(a), Key::Subset(b)) => {
            a.len() != b.len()
                || (left != right && a.iter().all(|a| b.iter().all(|b| compares(a, b))))
        }
        _ => false,
    }
}

/// Records and tuples held as whole values, with the component `key` of each
/// alternative replaced through `rest`: `@` is the component's value, read as
/// `r.f` or `t[i]` reads it, and each alternative of the new value joins each
/// alternative under both conditions. An alternative whose domain lacks a
/// `key` of its own kind, a field name or a position, is unchanged, and `e`
/// is not read for it, as for a record and a tuple of another length than each
/// field name (D-068). Another key of another kind is refused, as TLC errors.
/// Padding alternatives are skipped, as in `r.f`.
fn replace_component(
    cx: &mut Cx<'_>,
    wholes: &Atom,
    key: &Key,
    rest: &[Key],
    update: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let mut old: OrderedMap<Key, Bdd> = OrderedMap::new();
    let mut live: Vec<Live<'_>> = Vec::new();
    let mut out: OrderedMap<Key, Bdd> = OrderedMap::new();
    for (whole, guard) in wholes.0.iter() {
        if whole.is_padding() {
            continue;
        }
        let chosen = match (whole, key) {
            // Python's `dict(record[1])[field]`: the last entry wins.
            (Key::Record(entries), Key::Str(name)) => entries
                .iter()
                .rposition(|(field, _)| field == name)
                .map(|at| (at, &entries[at].1)),
            (Key::Tuple(components), Key::Int(position)) => usize::try_from(*position)
                .ok()
                .and_then(|position| position.checked_sub(1))
                .and_then(|at| components.get(at).map(|member| (at, member))),
            (Key::Tuple(_), Key::BigInt(_)) => None,
            // A tuple that is no field name, as a string of another length
            // is not (D-068).
            (Key::Record(entries), Key::Tuple(_))
                if entries.iter().all(|(field, _)| {
                    distinct(key, &Key::Str(field.clone()), cx.model.doc.profile)
                }) =>
            {
                None
            }
            // An untyped model value is no field name or position (D-070).
            (Key::Record(_) | Key::Tuple(_), _)
                if cx.model.doc.profile == Profile::Default && untyped_model(key) =>
            {
                None
            }
            (Key::Record(_) | Key::Tuple(_), _) => {
                return Err(Error::refusal(
                    "EXCEPT index outside finite function domain",
                ));
            }
            // A slot can start at a sentinel and receive a record later.
            // Keep the failure on the exact guard that tries to update
            // the sentinel. No replacement is read on that alternative.
            (Key::Model(_) | Key::Int(_) | Key::BigInt(_), _) => {
                ops::partial(cx, guard, "EXCEPT through a nonfunction")?;
                None
            }
            _ => return Err(Error::refusal("EXCEPT through a nonfunction")),
        };
        let Some((at, member)) = chosen else {
            join(cx, &mut out, whole.clone(), guard)?;
            continue;
        };
        join(cx, &mut old, member.clone(), guard)?;
        live.push((whole, at, guard, member));
    }
    if live.is_empty() {
        return Ok(Atom(out).into());
    }
    let guards: Vec<Bdd> = live
        .iter()
        .map(|(_, _, guard, _)| (*guard).clone())
        .collect();
    let reached = cx.manager.any(&guards)?;
    let mut replaced = ops::narrowed(cx, &reached, |cx| {
        replace(cx, Atom(old.clone()).into(), rest, update, env, assigned)
    })?;
    if let Value::Bool(function) = &replaced {
        replaced = ops::boolean_atom(cx, function)?;
    }
    let replaced = super::structural::whole(cx, &replaced)?;
    let Value::Atom(values) = replaced else {
        return Err(Error::refusal(
            "record fields must have finite scalar values",
        ));
    };
    rejoin_component(cx, &live, &old, &values, &mut out)?;
    Ok(Atom(out).into())
}

/// One alternative [`replace_component`] updates: the whole value, the
/// position of the component in it, its condition and the component.
type Live<'v> = (&'v Key, usize, &'v Bdd, &'v Key);

/// Adds to `out` each alternative of `live` with each of the `values` it can
/// meet in place of its component. `old` holds the components.
fn rejoin_component(
    cx: &mut Cx<'_>,
    live: &[Live<'_>],
    old: &OrderedMap<Key, Bdd>,
    values: &Atom,
    out: &mut OrderedMap<Key, Bdd>,
) -> Result<(), Error> {
    let limits = cx.limits;
    let too_many = super::records::RECORD_SIZE;
    // The new values most often depend on the old one, so among many
    // alternatives each old value first finds the new ones it can meet.
    let mut meets: HashMap<&Key, Vec<(&Key, &Bdd)>> = HashMap::new();
    let large = live.len().saturating_mul(values.0.len()) > ALTERNATIVES;
    if large {
        for (member, guard) in old {
            let mut met = Vec::new();
            for (value, condition) in &values.0 {
                limits.large_value(1, too_many)?;
                let both = cx.manager.and(guard, condition)?;
                if !cx.manager.is_false(&both) {
                    met.push((value, condition));
                }
            }
            meets.insert(member, met);
        }
    }
    let all: Vec<(&Key, &Bdd)> = values.0.iter().collect();
    let mut held = if large {
        Held::large()
    } else {
        Held::default()
    };
    for &(whole, at, guard, member) in live {
        let others = whole.components().saturating_sub(member.components());
        for (value, condition) in meets.get(member).unwrap_or(&all) {
            if large {
                limits.large_value(1, too_many)?;
            }
            let both = cx.manager.and(guard, condition)?;
            if cx.manager.is_false(&both) {
                continue;
            }
            let mut next = whole.clone();
            match &mut next {
                Key::Record(entries) => entries[at].1 = (*value).clone(),
                Key::Tuple(components) => components[at] = (*value).clone(),
                _ => return Err(Error::Bug("a component of a scalar".to_owned())),
            }
            // Alternatives that become equal are kept once.
            let size = others.saturating_add(value.components());
            if !out.contains_key(&next) {
                limits.keep(&mut held, size, too_many)?;
            } else if large {
                limits.large_value(size, too_many)?;
            }
            join(cx, out, next, &both)?;
        }
    }
    Ok(())
}

/// Adds `guard` to the condition of `key` in `out`.
fn join(
    cx: &mut Cx<'_>,
    out: &mut OrderedMap<Key, Bdd>,
    key: Key,
    guard: &Bdd,
) -> Result<(), Error> {
    let joined = match out.get(&key) {
        Some(before) => cx.manager.or(before, guard)?,
        None => guard.clone(),
    };
    out.insert(key, joined);
    Ok(())
}

/// `[f EXCEPT ![a] = e, ![b] = d]` (`Except`). The base is evaluated
/// first; then each clause in turn, its path left to right and then its
/// value, applies to the result of the clauses before it, as
/// `[[f EXCEPT ![a] = e] EXCEPT ![b] = d]` does. A path step into a record
/// replaces its field. A path index that depends on the state updates `f`
/// at each of its alternatives under that alternative's condition.
///
/// # Errors
///
/// A refusal of a path through a value that is not a function or record or
/// outside its domain, and the operands' refusals.
pub fn except(
    cx: &mut Cx<'_>,
    base: ExprId,
    updates: &[ExceptUpdate],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let mut value = eval::eval(cx, base, env, assigned)?;
    for update in updates {
        let mut steps = Vec::with_capacity(update.path.len());
        for &step in &update.path {
            // A record must address the same member as a read through the
            // corresponding message key.
            let index = eval::eval(cx, step, env, assigned)?;
            let mut index = super::records::index(cx, index)?;
            if let Value::Bool(holds) = &index {
                index = ops::boolean_atom(cx, holds)?;
            }
            if matches!(&index, Value::Atom(atom) if atom.0.is_empty()) {
                // A partial read such as CHOOSE can produce no value in any
                // state. Record that the update cannot be evaluated wherever
                // it is demanded. The base is only a placeholder for states
                // that the evaluator or the search rules out.
                let legal = crate::branches::legal_codes(cx)?;
                ops::partial(cx, &legal, "EXCEPT index has no value")?;
                return Ok(value);
            }
            let alternatives =
                ops::live_alternatives(cx, &index, "EXCEPT index on a spare layout code")?;
            steps.push(match alternatives {
                Some(alternatives) => alternatives,
                None => vec![(ops::key(cx, &index)?, cx.manager.constant(true))],
            });
        }
        let mut paths: Vec<(Vec<Key>, Bdd)> = vec![(Vec::new(), cx.manager.constant(true))];
        for step in &steps {
            if step.len() > ALTERNATIVES {
                cx.limits
                    .reread(paths.len().saturating_mul(step.len()), EXCEPT_PATHS)?;
            }
            let mut longer = Vec::new();
            for (path, when) in &paths {
                for (key, condition) in step {
                    let both = cx.manager.and(when, condition)?;
                    if cx.manager.is_false(&both) {
                        continue;
                    }
                    let mut extended = path.clone();
                    extended.push(key.clone());
                    longer.push((extended, both));
                }
            }
            require(longer.len() <= EXCEPT_PATH_LIMIT, EXCEPT_PATHS)?;
            paths = longer;
        }
        value = replace_paths(cx, value, &paths, update.value, env, assigned)?;
    }
    Ok(value)
}

/// The most index combinations one `EXCEPT` clause may take.
const EXCEPT_PATH_LIMIT: usize = 16_384;

/// The refusal of an `EXCEPT` clause with more.
const EXCEPT_PATHS: &str = "EXCEPT path exceeds 16384 alternatives";

/// `value` with one `EXCEPT` clause applied along each path, each under
/// its condition: `[f EXCEPT ![k] = e]` is
/// `[x \in DOMAIN f |-> IF x = k THEN e ELSE f[x]]`, so a state-dependent
/// index `k` selects, for each of its alternatives, `f` updated there, with
/// `@` that alternative's member and `e` read under its condition.
fn replace_paths(
    cx: &mut Cx<'_>,
    value: Value,
    paths: &[(Vec<Key>, Bdd)],
    update: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    if let [(path, when)] = paths
        && cx.manager.is_true(when)
    {
        return replace(cx, value, path, update, env, assigned);
    }
    let mut results = Vec::with_capacity(paths.len());
    for (path, when) in paths {
        let replaced = ops::narrowed(cx, when, |cx| {
            replace(cx, value.clone(), path, update, env, assigned)
        })?;
        results.push((when.clone(), replaced));
    }
    let Some((_, mut chosen)) = results.pop() else {
        return Ok(value);
    };
    for (when, replaced) in results.iter().rev() {
        chosen = ops::select(cx, when, replaced, &chosen)?;
    }
    Ok(chosen)
}

/// Stop unrolling a recursive operator when no legal state in this
/// context can demand the operand. An action disjunction still walks
/// every arm to count its witnesses.
fn skip_recursive_operand(cx: &mut Cx<'_>, env: &Env, needed: &Bdd) -> Result<bool, Error> {
    Ok(env.unrolling.is_some()
        && (cx.manager.is_false(needed) || decided(cx, env, needed)? == Some(false)))
}

/// Inferred layouts can contain no value for a guarded read yet. For
/// instance, in `i=0 \/ f[i-1]` the first trial can have an empty map
/// and just the value zero for i. Only spare codes need the right arm.
/// Keep the ordinary read, including all its partial-operator guards,
/// and prove that no legal state needs a result before ignoring a refusal.
fn guarded_operand(
    cx: &mut Cx<'_>,
    needed: &Bdd,
    item: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let read = ops::narrowed(cx, needed, |cx| eval::eval(cx, item, env, assigned));
    let missing = match &read {
        Ok(Value::Atom(atom)) => !atom.0.keys().any(|key| matches!(key, Key::Bool(_))),
        Err(Error::Refusal(_)) => true,
        _ => false,
    };
    if missing && !cx.action_formula && cx.model.deferring.is_some() && !cx.manager.is_true(needed)
    {
        let live = match cx.context.clone() {
            Some(guard) => cx.manager.and(&guard, needed)?,
            None => needed.clone(),
        };
        let legal = legal_codes(cx)?;
        let demanded = cx.manager.and(&live, &legal)?;
        if cx.manager.is_false(&demanded) {
            return Ok(Value::Bool(cx.manager.constant(false)));
        }
    }
    read
}

/// A conjunction or disjunction list (`Junction`). A recursive expression
/// only unfolds operands still needed in the current context.
///
/// # Errors
///
/// The items' refusals.
pub fn junction(
    cx: &mut Cx<'_>,
    kind: JunctionKind,
    items: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let conjunction = matches!(kind, JunctionKind::And);
    let mut result = cx.manager.constant(conjunction);
    for &item in items {
        // TLC reads a conjunct only where those to its left hold. In an
        // expression it reads a disjunct only where those to its left fail;
        // in action position it explores every disjunct.
        let before = if conjunction {
            result.clone()
        } else if cx.action_formula {
            cx.manager.constant(true)
        } else {
            cx.manager.not(&result)?
        };
        if (conjunction || !cx.action_formula) && skip_recursive_operand(cx, env, &before)? {
            break;
        }
        let value = guarded_operand(cx, &before, item, env, assigned)?;
        let value = match dialect::boolean(cx, &value) {
            // A non-Boolean scalar in an expression fails exactly where
            // this operand is read. An IF arm may comprise only such
            // states, none of them reachable. Give it no scalar choices
            // there, so selecting the other arm cannot introduce a
            // spurious Boolean into an integer assignment.
            Err(Error::Refusal(reason))
                if !cx.action_formula
                    && cx.model.deferring.is_some()
                    && cx.context.is_some()
                    && let Value::Atom(atom) = &value
                    && !atom.0.is_empty()
                    && atom.0.keys().all(|key| !matches!(key, Key::Bool(_))) =>
            {
                ops::partial(cx, &before, &reason)?;
                if cx.manager.is_true(&before) {
                    return Ok(Atom::default().into());
                }
                // Where the earlier items short-circuit, the result is
                // already determined. All other rows carry the failure.
                return Ok(Value::Bool(result));
            }
            read => read?,
        };
        result = if conjunction {
            cx.manager.and(&result, &value)?
        } else {
            cx.manager.or(&result, &value)?
        };
    }
    Ok(Value::Bool(result))
}

/// `expr` as TLC evaluates it where a value is needed, also inside an action:
/// a disjunction or `\E` there stops at the first operand that decides it.
#[inline(never)]
fn as_value(cx: &mut Cx<'_>, expr: ExprId, env: &Env, assigned: &Assigned) -> Result<Value, Error> {
    let action = std::mem::take(&mut cx.action_formula);
    let value = eval::eval(cx, expr, env, assigned);
    cx.action_formula = action;
    value
}

/// `~e` (`Not`).
///
/// # Errors
///
/// The operand's refusal.
pub fn not(
    cx: &mut Cx<'_>,
    operand: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let value = as_value(cx, operand, env, assigned)?;
    let value = dialect::boolean(cx, &value)?;
    Ok(Value::Bool(cx.manager.not(&value)?))
}

/// `a => b` (`Implies`). A false premise can terminate recursion.
///
/// # Errors
///
/// The operands' refusals.
pub fn implies(
    cx: &mut Cx<'_>,
    premise: ExprId,
    conclusion: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let premise = as_value(cx, premise, env, assigned)?;
    let premise = dialect::boolean(cx, &premise)?;
    let holds = premise.clone();
    let premise = cx.manager.not(&premise)?;
    if skip_recursive_operand(cx, env, &holds)? {
        return Ok(Value::Bool(premise));
    }
    let conclusion = guarded_operand(cx, &holds, conclusion, env, assigned)?;
    let conclusion = dialect::boolean(cx, &conclusion)?;
    Ok(Value::Bool(cx.manager.or(&premise, &conclusion)?))
}

/// `a <=> b` (`Equiv`). Both operands are evaluated, left first, as TLC
/// does.
///
/// # Errors
///
/// The operands' refusals.
// Out of line, so that `eval::base`, which nests on deep expressions, keeps
// its frame.
#[inline(never)]
pub fn equiv(
    cx: &mut Cx<'_>,
    left: ExprId,
    right: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let left = as_value(cx, left, env, assigned)?;
    let left = dialect::boolean(cx, &left)?;
    let right = as_value(cx, right, env, assigned)?;
    let right = dialect::boolean(cx, &right)?;
    Ok(Value::Bool(cx.manager.equiv(&left, &right)?))
}

/// Inside a `RECURSIVE` operator, the value `condition` has in every state or
/// step a search can reach where the evaluation context holds, if it has one. The
/// branch it rules out is not read, so a recursion over a finite set ends once
/// the context leaves no member, and one over a sequence where only a padding
/// code would go on.
///
/// # Errors
///
/// A stop.
pub(crate) fn decided(cx: &mut Cx<'_>, env: &Env, condition: &Bdd) -> Result<Option<bool>, Error> {
    if env.unrolling.is_none() {
        return Ok(None);
    }
    // No search reaches a padding code, and no member stands for one.
    if let Some(context) = cx.context.clone() {
        let legal = legal_codes(cx)?;
        let context = cx.manager.and(&context, &legal)?;
        let value = settled(cx, &context, condition)?;
        if value.is_some() || !reads_next(cx, &[&context, condition])? {
            return Ok(value);
        }
    } else if !reads_next(cx, &[condition])? {
        return Ok(None);
    }
    // Nor does one reach a padding code of the successor.
    let legal = legal_steps(cx)?;
    let context = match cx.context.clone() {
        Some(context) => cx.manager.and(&context, &legal)?,
        None => legal,
    };
    settled(cx, &context, condition)
}

/// The value `condition` has wherever `context` holds, if it has one.
fn settled(cx: &mut Cx<'_>, context: &Bdd, condition: &Bdd) -> Result<Option<bool>, Error> {
    let holds = cx.manager.and(context, condition)?;
    if cx.manager.is_false(&holds) {
        return Ok(Some(false));
    }
    let not = cx.manager.not(condition)?;
    let fails = cx.manager.and(context, &not)?;
    Ok(cx.manager.is_false(&fails).then_some(true))
}

/// `IF c THEN a ELSE b` (`If`). A constant condition evaluates one branch;
/// any other evaluates both and selects between them.
///
/// # Errors
///
/// The operands' refusals and those of [`ops::select`].
pub fn if_then_else(
    cx: &mut Cx<'_>,
    cond: ExprId,
    then: ExprId,
    other: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let condition = as_value(cx, cond, env, assigned)?;
    let condition = dialect::boolean(cx, &condition)?;
    if cx.manager.is_true(&condition) {
        return eval::eval(cx, then, env, assigned);
    }
    if cx.manager.is_false(&condition) {
        return eval::eval(cx, other, env, assigned);
    }
    match decided(cx, env, &condition)? {
        Some(true) => return eval::eval(cx, then, env, assigned),
        Some(false) => return eval::eval(cx, other, env, assigned),
        None => {}
    }
    let then = ops::narrowed(cx, &condition, |cx| eval::eval(cx, then, env, assigned))?;
    let otherwise = cx.manager.not(&condition)?;
    let other = ops::narrowed(cx, &otherwise, |cx| {
        let result = eval::eval(cx, other, env, assigned);
        // A recursive descent can loop on a graph allowed by the layout
        // but never reached. Give an unresolved call no scalar alternatives.
        // Its entire guard remains a refusal if reached, even when the
        // surrounding operation would discard the result.
        if let Err(Error::Refusal(reason)) = &result
            && cx.model.deferring.is_some()
            && matches!(then, Value::Atom(_))
            && let Expr::Apply {
                callee: OpRef::Def(def),
                ..
            } = cx.ir.expr(other)
            && Some(Unrolling::Operator(*def)) == env.unrolling
            && *reason == recursion_limit(cx, Unrolling::Operator(*def))
        {
            let reached = cx.manager.constant(true);
            ops::partial(cx, &reached, reason)?;
            return Ok(Atom::default().into());
        }
        result
    })?;
    let mut branches =
        ops::valued_branches(cx, vec![(condition.clone(), then), (otherwise, other)])?;
    let (Some((_, other)), then) = (branches.pop(), branches.pop()) else {
        return Err(Error::Bug("an IF without branches".to_owned()));
    };
    let Some((_, then)) = then else {
        return Ok(other);
    };
    let (then, other) = align_sets(cx, then, other)?;
    ops::select_branch(cx, &condition, &then, &other)
}

/// The enumeration of a set operation's result while `Init` is read.
///
/// TLC's `Tool.getInitStates` walks `elements()`, which can repeat members:
/// a lazy union concatenates its operands, and a filter or difference walks
/// its source. Earlier normalization can remove any repetition.
///
/// # Errors
///
/// A stop.
pub fn set_enumeration(
    cx: &mut Cx<'_>,
    op: BuiltinOp,
    left: &Members,
    right: &Members,
) -> Result<Enumeration, Error> {
    let (a, b) = (left.enumeration, right.enumeration);
    match op {
        BuiltinOp::SetMinus => return Ok(a),
        BuiltinOp::Cap => {
            return Ok(
                if a == Enumeration::Reducible || b == Enumeration::Reducible {
                    Enumeration::Reducible
                } else {
                    a
                },
            );
        }
        _ => {}
    }
    if a == Enumeration::Reducible && b == Enumeration::Reducible {
        return Ok(Enumeration::Reducible);
    }
    if a == Enumeration::Unproved || b == Enumeration::Unproved {
        return Ok(Enumeration::Unproved);
    }
    for (key, when) in left.items.iter() {
        if let Some(other) = right.items.get(key) {
            let both = cx.manager.and(when, other)?;
            if !cx.manager.is_false(&both) {
                return Ok(Enumeration::Unproved);
            }
        }
    }
    Ok(Enumeration::Unique)
}

/// The name the Python engine's IR gives a builtin: the variant's name.
fn builtin_name(op: BuiltinOp) -> String {
    format!("{op:?}")
}

/// The value the configuration gives the uses that name `op`, as in
/// `Nat = {0, 1}`. A value on the root module's definition does not reach the
/// uses of an `INSTANCE` copy (`I!Nat`), which keep the standard set.
pub(crate) fn configured_std<'a>(cx: &'a Cx<'_>, op: StdOp) -> Option<&'a Value> {
    cx.model
        .overrides
        .iter()
        .find(|(def, _)| cx.ir.def(**def).std == Some(op) && cx.ir.reaches_std_uses(**def))
        .map(|(_, value)| value)
}

/// Whether `set` is `Nat` (`Some(false)`) or `Int` (`Some(true)`), which
/// have no finite value but whose membership is decided.
pub(super) fn integer_set(cx: &Cx<'_>, set: ExprId) -> Result<Option<bool>, Error> {
    Ok(match &eval::node(cx.ir, set)?.expr {
        Expr::Apply {
            callee: OpRef::Std(op @ (StdOp::NaturalsNat | StdOp::IntegersNat | StdOp::IntegersInt)),
            args,
        } if args.is_empty() && configured_std(cx, *op).is_none() => {
            Some(*op == StdOp::IntegersInt)
        }
        _ => None,
    })
}

/// The refusal of a value that is not a choice among integers where `Nat`
/// or `Int` membership is decided.
const INTEGER_ALTERNATIVES: &str = "integer membership requires finite integer alternatives";

/// Whether `key` may be compared with an integer set: an integer, or a model
/// value without a type, which TLC finds in neither `Nat` nor `Int`. It
/// stops at a typed one, as at a string.
pub(crate) fn integer_or_model(key: &Key) -> bool {
    match key {
        Key::Int(_) => true,
        Key::Model(name) => ops::model_type(name).is_none(),
        _ => false,
    }
}

/// The alternatives of `value` other than padding, after checking that each
/// is an [integer or an untyped model value](integer_or_model). Padding codes
/// are no value of the state, as `r.f` skips them.
fn integer_alternatives(value: &Value) -> Result<Vec<(&Key, &Bdd)>, Error> {
    let Value::Atom(atom) = value else {
        return Err(Error::refusal(INTEGER_ALTERNATIVES));
    };
    let keys: Vec<(&Key, &Bdd)> = atom.0.iter().filter(|(key, _)| !key.is_padding()).collect();
    require(
        keys.iter().all(|(key, _)| integer_or_model(key)),
        INTEGER_ALTERNATIVES,
    )?;
    Ok(keys)
}

/// Whether `key` is in `Int` (`signed`) or `Nat`.
fn in_integers(key: &Key, signed: bool) -> bool {
    matches!(key, Key::Int(value) if signed || *value >= 0)
}

/// Whether `value`, a choice among integers and untyped model values, is in
/// `Int` (`signed`) or `Nat`.
fn integer_present(cx: &mut Cx<'_>, value: &Value, signed: bool) -> Result<Bdd, Error> {
    let terms: Vec<Bdd> = integer_alternatives(value)?
        .into_iter()
        .filter(|(key, _)| in_integers(key, signed))
        .map(|(_, when)| when.clone())
        .collect();
    cx.manager.any(&terms)
}

/// Direct membership in Nat, Int or STRING does not enumerate the set.
fn infinite_membership(
    cx: &mut Cx<'_>,
    op: BuiltinOp,
    value: &Value,
    set: ExprId,
) -> Result<Option<Value>, Error> {
    let present = if let Some(signed) = integer_set(cx, set)? {
        integer_present(cx, value, signed)?
    } else if matches!(
        eval::node(cx.ir, set)?.expr,
        Expr::Builtin {
            op: BuiltinOp::String,
            ..
        }
    ) {
        super::sequences::string_member(cx, value)?
    } else {
        return Ok(None);
    };
    Ok(Some(Value::Bool(if op == BuiltinOp::NotIn {
        cx.manager.not(&present)?
    } else {
        present
    })))
}

/// The `S` of `set` when it is `Seq(S)` and the configuration keeps `Seq`
/// (`Seq <- BoundedSeq` replaces it with a finite set).
pub(super) fn seq_range(cx: &Cx<'_>, set: ExprId) -> Result<Option<ExprId>, Error> {
    let replaced = cx
        .model
        .overrides
        .keys()
        .any(|def| cx.ir.def(*def).std == Some(StdOp::SequencesSeq));
    if replaced {
        return Ok(None);
    }
    Ok(match &eval::node(cx.ir, set)?.expr {
        Expr::Apply {
            callee: OpRef::Std(StdOp::SequencesSeq),
            args,
        } => match &**args {
            [Arg::Expr { expr, .. }] => Some(*expr),
            _ => None,
        },
        _ => None,
    })
}

/// Evaluates the operands of `set`, a set that membership reads point by
/// point, so an operand that fails does so where TLC, which evaluates the
/// whole set expression first, reports it: also when the value has no
/// element to test (`<<>> \in Seq(Seq({1 \div 0}))`).
fn evaluate_operands(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<(), Error> {
    if let Some((body, frame)) = named_sets::follow(cx, set, env, assigned)? {
        return cx.nested(|cx| evaluate_operands(cx, body, &frame, assigned));
    }
    if integer_set(cx, set)?.is_some() {
        return Ok(());
    }
    if let Some(range) = seq_range(cx, set)? {
        return cx.nested(|cx| evaluate_operands(cx, range, env, assigned));
    }
    if !pointwise_set(cx, set, Some(env))? {
        eval::eval(cx, set, env, assigned)?;
        return Ok(());
    }
    if let Some(only) = only_set(cx, set)? {
        return cx.nested(|cx| evaluate_operands(cx, only, env, assigned));
    }
    match &eval::node(cx.ir, set)?.expr {
        Expr::FcnSet { domain, range } => {
            let (domain, range) = (*domain, *range);
            eval::eval(cx, domain, env, assigned)?;
            cx.nested(|cx| evaluate_operands(cx, range, env, assigned))
        }
        Expr::RecordSet(fields) => {
            for field in &**fields {
                cx.nested(|cx| evaluate_operands(cx, field.value, env, assigned))?;
            }
            Ok(())
        }
        Expr::Cartesian(items) => {
            for &factor in &**items {
                cx.nested(|cx| evaluate_operands(cx, factor, env, assigned))?;
            }
            Ok(())
        }
        Expr::Builtin { args, .. } => {
            for &operand in &**args {
                cx.nested(|cx| evaluate_operands(cx, operand, env, assigned))?;
            }
            Ok(())
        }
        // A filter over `Nat` or `Int` evaluates its predicate by member.
        _ => Ok(()),
    }
}

/// Whether `set` is `Nat`, `Int` or a set read point by point.
///
/// # Errors
///
/// A malformed specification.
pub fn by_member(cx: &Cx<'_>, set: ExprId, env: Option<&Env>) -> Result<bool, Error> {
    Ok(integer_set(cx, set)?.is_some() || pointwise_set(cx, set, env)?)
}

/// The `S` of `UNION {S}`, which has the members of `S`. TLC, too, asks `S`
/// alone. A second set in the braces is compared with the first one there.
fn only_set(cx: &Cx<'_>, set: ExprId) -> Result<Option<ExprId>, Error> {
    if let Expr::Builtin {
        op: BuiltinOp::BigUnion,
        args,
    } = &eval::node(cx.ir, set)?.expr
        && let [sets] = &**args
        && let Expr::SetEnum(items) = &eval::node(cx.ir, *sets)?.expr
        && let [only] = &**items
    {
        return Ok(Some(*only));
    }
    Ok(None)
}

/// A powerset whose base is tested by membership. Keep finite powersets
/// on the usual route so their enumeration and selection are unchanged.
fn powerset_base(cx: &Cx<'_>, set: ExprId, env: Option<&Env>) -> Result<Option<ExprId>, Error> {
    if let Expr::Builtin {
        op: BuiltinOp::PowerSet,
        args,
    } = &eval::node(cx.ir, set)?.expr
        && let [base] = &**args
        && by_member(cx, *base, env)?
    {
        return Ok(Some(*base));
    }
    Ok(None)
}

/// Whether membership in `set` is decided point by point, without
/// evaluating it: a function set whose codomain is `Nat`, `Int` or such a
/// set again (`[S -> Nat]`, `[S -> [T -> Int]]`), or a filter over `Nat` or
/// `Int` with one bound name (`{n \in Nat : P}`), or a difference whose left
/// operand is one of these or `Nat` or `Int` (`Nat \ {0}`), alone or as such a
/// codomain; `Seq(S)`; a union or a set of records with such a part; and a
/// powerset or a `UNION {S}` of such a set. This also covers names ([`named_sets`]) and products
/// (`Nat \X Nat`). Bare `Nat` and `Int` are decided
/// by [`infinite_membership`].
fn pointwise_set(cx: &Cx<'_>, set: ExprId, env: Option<&Env>) -> Result<bool, Error> {
    if let Some(only) = only_set(cx, set)? {
        return by_member(cx, only, env);
    }
    match &eval::node(cx.ir, set)?.expr {
        Expr::FcnSet { range, .. } => by_member(cx, *range, env),
        Expr::Builtin {
            op: BuiltinOp::Cup,
            args,
        } => {
            for &operand in &**args {
                if by_member(cx, operand, env)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Expr::Builtin {
            op: BuiltinOp::PowerSet,
            ..
        } => Ok(powerset_base(cx, set, env)?.is_some()),
        Expr::RecordSet(fields) => {
            for field in &**fields {
                if by_member(cx, field.value, env)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Expr::Cartesian(items) => {
            for &factor in &**items {
                if by_member(cx, factor, env)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Expr::Def(_)
        | Expr::Local(_)
        | Expr::Let { .. }
        | Expr::Apply {
            callee: OpRef::Def(_),
            ..
        } => named_sets::named_by_member(cx, set, env),
        Expr::SetFilter { bound, .. } => Ok(!bound.tuple
            && bound.vars.len() == 1
            && match bound.domain {
                Some(domain) => integer_set(cx, domain)?.is_some(),
                None => false,
            }),
        Expr::Builtin {
            op: BuiltinOp::SetMinus,
            args,
        } => match args.first() {
            Some(&left) => by_member(cx, left, env),
            None => Ok(false),
        },
        _ => Ok(seq_range(cx, set)?.is_some()),
    }
}

/// Whether `value` is in the difference of `args`. The right operand is read
/// only for a member of the left one; TLC evaluates the operand set first,
/// so it can fail where this does not (D-062).
fn difference_membership(
    cx: &mut Cx<'_>,
    value: &Value,
    args: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let &[left, right] = args else {
        return Err(Error::Bug("a difference without two operands".to_owned()));
    };
    let inside = cx.nested(|cx| pointwise_membership(cx, value, left, env, assigned))?;
    if cx.manager.is_false(&inside) {
        return Ok(inside);
    }
    let removed = ops::narrowed(cx, &inside, |cx| {
        cx.nested(|cx| pointwise_membership(cx, value, right, env, assigned))
    })?;
    let kept = cx.manager.not(&removed)?;
    cx.manager.and(&inside, &kept)
}

/// Whether `value` is in the union `set` of `args`. As TLC does, the right
/// operand is read only for a value that is not in the left one.
fn union_membership(
    cx: &mut Cx<'_>,
    value: &Value,
    set: ExprId,
    args: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let &[left, right] = args else {
        return Err(Error::Bug("a union without two operands".to_owned()));
    };
    evaluate_operands(cx, set, env, assigned)?;
    let first = cx.nested(|cx| pointwise_membership(cx, value, left, env, assigned))?;
    let rest = cx.manager.not(&first)?;
    if cx.manager.is_false(&rest) {
        return Ok(first);
    }
    let second = ops::narrowed(cx, &rest, |cx| {
        cx.nested(|cx| pointwise_membership(cx, value, right, env, assigned))
    })?;
    cx.manager.or(&first, &second)
}

/// A map with a changing domain contributes only its present results
/// to the codomain check.
fn changing_domain_member(
    cx: &mut Cx<'_>,
    value: &Value,
    domain: &Value,
    range: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let map = super::sparse::entries(cx, value)?;
    // An empty map still constructs both operands.
    let codomain = if by_member(cx, range, Some(env))? {
        evaluate_operands(cx, range, env, assigned)?;
        None
    } else {
        Some(eval::eval(cx, range, env, assigned)?)
    };
    super::sparse::test(cx, &map, domain, |cx, _, member| match &codomain {
        None => pointwise_membership(cx, member, range, env, assigned),
        Some(set) => ops::contains(cx, member, set),
    })
}

/// Sequence membership checks the range operands even for the empty tuple.
fn sequence_membership(
    cx: &mut Cx<'_>,
    value: &Value,
    range: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    // `Seq(Nat)` and the like stay point by point; a finite `S` is
    // evaluated once.
    let space = if by_member(cx, range, Some(env))? {
        evaluate_operands(cx, range, env, assigned)?;
        None
    } else {
        Some(eval::eval(cx, range, env, assigned)?)
    };
    super::sequences::membership(cx, value, None, &mut |cx, _, item| match &space {
        None => cx.nested(|cx| pointwise_membership(cx, item, range, env, assigned)),
        Some(space) => cx.nested(|cx| ops::contains(cx, item, space)),
    })
}

/// Whether `value` is in `set`, decided point by point and never by
/// enumerating `Nat` or `Int`. A function is in `[S -> T]` when its domain
/// equals `S` and each of its values is in `T`; an integer is in `{n \in
/// Nat : P}` when it is a natural and `P` holds of it, `P` being evaluated
/// only for the alternatives in the source set, as TLC tests the source set
/// first. A finite codomain is evaluated once and read by `contains`.
///
/// # Errors
///
/// The refusals `function-space element kind` (a value that is not a
/// function where a function set expects one) and
/// [`INTEGER_ALTERNATIVES`], and those of the domains, codomains and
/// predicates.
pub(crate) fn pointwise_membership(
    cx: &mut Cx<'_>,
    value: &Value,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    if let Some((body, frame)) = named_sets::follow(cx, set, env, assigned)? {
        return cx.nested(|cx| pointwise_membership(cx, value, body, &frame, assigned));
    }
    if let Some(signed) = integer_set(cx, set)? {
        return integer_present(cx, value, signed);
    }
    // The subset test also evaluates the base's operands for an empty value.
    if let Some(base) = powerset_base(cx, set, Some(env))? {
        return cx.nested(|cx| subset_by_member(cx, value, base, env, assigned));
    }
    if let Some(range) = seq_range(cx, set)? {
        return sequence_membership(cx, value, range, env, assigned);
    }
    if let Some(only) = only_set(cx, set)? {
        return cx.nested(|cx| pointwise_membership(cx, value, only, env, assigned));
    }
    match &eval::node(cx.ir, set)?.expr {
        Expr::FcnSet { domain, range } => {
            let (domain, range) = (*domain, *range);
            let domain = eval::eval(cx, domain, env, assigned)?;
            if matches!(value, Value::Sparse(_) | Value::Sequence(_)) {
                return changing_domain_member(cx, value, &domain, range, env, assigned);
            }
            let Value::Function(function) = value else {
                return Err(Error::refusal("function-space element kind"));
            };
            let truth = cx.manager.constant(true);
            let keys: Members = function
                .0
                .keys()
                .map(|key| (key.clone(), truth.clone()))
                .collect();
            let mut inside = dialect::same(cx, &Value::from(keys), &domain)?;
            let codomain = if by_member(cx, range, Some(env))? {
                None
            } else {
                Some(eval::eval(cx, range, env, assigned)?)
            };
            for member in function.0.values() {
                let term = match &codomain {
                    None => {
                        cx.nested(|cx| pointwise_membership(cx, member, range, env, assigned))?
                    }
                    Some(codomain) => cx.nested(|cx| ops::contains(cx, member, codomain))?,
                };
                inside = cx.manager.and(&inside, &term)?;
            }
            Ok(inside)
        }
        Expr::SetFilter { bound, pred } if pointwise_set(cx, set, Some(env))? => {
            let (pred, slot) = (*pred, bound.vars[0]);
            let signed = match bound.domain {
                Some(domain) => integer_set(cx, domain)? == Some(true),
                None => false,
            };
            let alternatives: Vec<(Key, Bdd)> = integer_alternatives(value)?
                .into_iter()
                .filter(|(key, when)| in_integers(key, signed) && !cx.manager.is_false(when))
                .map(|(key, when)| (key.clone(), when.clone()))
                .collect();
            let mut found = cx.manager.constant(false);
            for (key, when) in alternatives {
                let mut scope = env.clone();
                let element = ops::bound_value(cx, &key)?;
                scope.locals.insert(slot, element);
                let holds = eval::eval(cx, pred, &scope, assigned)?;
                let holds = dialect::boolean(cx, &holds)?;
                let term = cx.manager.and(&when, &holds)?;
                found = cx.manager.or(&found, &term)?;
            }
            Ok(found)
        }
        Expr::Cartesian(items) if pointwise_set(cx, set, Some(env))? => {
            product_membership(cx, value, set, items, env, assigned)
        }
        Expr::Builtin {
            op: BuiltinOp::SetMinus,
            args,
        } if pointwise_set(cx, set, Some(env))? => {
            difference_membership(cx, value, args, env, assigned)
        }
        Expr::Builtin {
            op: BuiltinOp::Cup,
            args,
        } if pointwise_set(cx, set, Some(env))? => {
            union_membership(cx, value, set, args, env, assigned)
        }
        Expr::RecordSet(fields) if pointwise_set(cx, set, Some(env))? => {
            evaluate_operands(cx, set, env, assigned)?;
            named_sets::record_membership(cx, value, fields, &mut |cx, item, part| {
                cx.nested(|cx| pointwise_membership(cx, item, part, env, assigned))
            })
        }
        _ => {
            let space = eval::eval(cx, set, env, assigned)?;
            ops::contains(cx, value, &space)
        }
    }
}

/// Whether `value`, already evaluated, is in `set`, which is not one that
/// membership reads point by point ([`by_member`]).
///
/// # Errors
///
/// Those of `set` and of the comparison helpers.
pub(crate) fn member(
    cx: &mut Cx<'_>,
    value: &Value,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    if let Some(inside) = literal_membership(cx, value, set, env, assigned)? {
        return Ok(inside);
    }
    let space = eval::eval(cx, set, env, assigned)?;
    finite_member(cx, value.clone(), space, set, env, assigned)
}

/// Whether `value` is in `space`, the value of `set`.
fn finite_member(
    cx: &mut Cx<'_>,
    value: Value,
    space: Value,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let space = set_operand(cx, space)?;
    let value = if matches!(space, Value::PowerSet(_)) {
        set_operand(cx, value)?
    } else {
        value
    };
    let inside = finite_membership(cx, &value, &space, set, env, assigned);
    ops::source_comparison(cx, inside, &value, &space, true)
}

/// A function on 1..n is a tuple when the candidates are tuples.
/// In the TLC profile even an empty product may first compare a
/// component against an earlier factor. Check those in order, or
/// keep the ordinary refusal if the factors are no longer available.
fn finite_membership(
    cx: &mut Cx<'_>,
    value: &Value,
    space: &Value,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    if let (Value::Function(_), Value::Members(set)) = (value, space)
        && set
            .items
            .keys()
            .all(|k| matches!(k, Key::Tuple(_) | Key::Padding(_)))
    {
        if set.tuple_required.is_some() && set.items.is_empty() {
            if let Expr::Cartesian(factors) = &eval::node(cx.ir, expr)?.expr {
                return product_membership(cx, value, expr, factors, env, assigned);
            }
        } else {
            let tuple = super::records::tuple_element(cx, value.clone())?;
            if let Value::Atom(atom) = &tuple
                && let Expr::Cartesian(axes) = &eval::node(cx.ir, expr)?.expr
                && let Err(Error::Refusal(reason)) =
                    ops::comparable([atom.0.keys(), set.items.keys()])
            {
                if set.tuple_required.is_some() {
                    return ordered_components(cx, &tuple, axes, env, assigned);
                }
                // In the default profile an empty product has no members,
                // even if comparing a component would be unspecified.
                let present = cx.manager.any(set.items.values())?;
                ops::partial(cx, &present, &reason)?;
                return Ok(cx.manager.constant(false));
            }
            return ops::contains(cx, &tuple, space);
        }
    }
    ops::contains(cx, value, space)
}

/// TLC compares each component only after the earlier ones matched.
/// The product itself has already been constructed, so even a skipped
/// axis has incurred its construction checks.
fn ordered_components(
    cx: &mut Cx<'_>,
    tuple: &Value,
    operands: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let factors = operands
        .iter()
        .map(|&axis| eval::eval(cx, axis, env, assigned))
        .collect::<Result<Vec<_>, _>>()?;
    super::sequences::membership(cx, tuple, Some(factors.len()), &mut |cx, index, item| {
        let axis = factors
            .get(index)
            .ok_or_else(|| Error::Bug("a component past the product".to_owned()))?;
        if let (Value::Atom(atom), Value::Members(set)) = (item, axis)
            && let Err(Error::Refusal(reason)) = ops::comparable([atom.0.keys(), set.items.keys()])
        {
            let bad = cx.manager.constant(true);
            ops::partial(cx, &bad, &reason)?;
            return Ok(cx.manager.constant(false));
        }
        ops::contains(cx, item, axis)
    })
}

/// Whether `value` is a tuple of one component from each of `factors`, the
/// operands of the product `set`.
fn product_membership(
    cx: &mut Cx<'_>,
    value: &Value,
    set: ExprId,
    factors: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    evaluate_operands(cx, set, env, assigned)?;
    super::sequences::membership(cx, value, Some(factors.len()), &mut |cx, index, item| {
        let Some(&factor) = factors.get(index) else {
            return Err(Error::Bug("a component past the product".to_owned()));
        };
        cx.nested(|cx| pointwise_membership(cx, item, factor, env, assigned))
    })
}

/// `value \subseteq set` for a `set` decided point by point: every member of
/// `value` is in it.
fn subset_by_member(
    cx: &mut Cx<'_>,
    value: &Value,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let Value::Members(members) = value else {
        return Err(Error::refusal("subset of non-set"));
    };
    evaluate_operands(cx, set, env, assigned)?;
    let mut inside = cx.manager.constant(true);
    for (key, when) in members.items.iter() {
        if key.is_padding() || cx.manager.is_false(when) {
            continue;
        }
        let item = ops::bound_value(cx, key)?;
        let term = ops::narrowed(cx, when, |cx| {
            pointwise_membership(cx, &item, set, env, assigned)
        })?;
        let outside = cx.manager.not(when)?;
        let term = cx.manager.or(&outside, &term)?;
        inside = cx.manager.and(&inside, &term)?;
    }
    Ok(inside)
}

/// `a = b` of two evaluated operands.
pub(super) fn equal(cx: &mut Cx<'_>, a: Value, b: Value) -> Result<Bdd, Error> {
    let (a, b) = align_sets(cx, a, b)?;
    let result = equal_values(cx, &a, &b);
    ops::source_comparison(cx, result, &a, &b, false)
}

/// Nonempty domains and ranges can both be recovered from a function
/// set. Every member has the given domain, and each range element occurs
/// in a constant function. Neither inference is valid in general for an
/// empty operand, so require nonemptiness in every valuation.
fn equal_values(cx: &mut Cx<'_>, a: &Value, b: &Value) -> Result<Bdd, Error> {
    let (Value::FunctionSpace(left), Value::FunctionSpace(right)) = (a, b) else {
        return dialect::same(cx, a, b);
    };
    for set in [&left.domain, &left.codomain, &right.domain, &right.codomain] {
        let Value::Members(members) = set else {
            return Err(Error::refusal(
                "function set equality needs explicit member sets",
            ));
        };
        let present = cx.manager.any(members.items.values())?;
        require(
            cx.manager.is_true(&present),
            "function set equality needs nonempty domains and ranges",
        )?;
    }
    let domains = dialect::same(cx, &left.domain, &right.domain)?;
    let ranges = dialect::same(cx, &left.codomain, &right.codomain)?;
    cx.manager.and(&domains, &ranges)
}

/// `BOOLEAN`, `=`, `/=`, `\in`, `\notin`, `\subseteq`, `\cup`, `\cap`, `\`,
/// `SUBSET` and `DOMAIN` (`Builtin`). The first operand is evaluated before the
/// arity of the operator is checked, the second after. Membership in `Nat`
/// and `Int`, and in function sets and filters drawn from them
/// (`pointwise_set`), is decided without evaluating `Nat` or `Int`.
///
/// # Errors
///
/// A refusal of any other builtin, of set operations on values that are not
/// sets, and the operands' refusals and those of the comparison helpers.
pub fn builtin(
    cx: &mut Cx<'_>,
    op: BuiltinOp,
    args: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    if op == BuiltinOp::Boolean && args.is_empty() {
        // `{FALSE, TRUE}`, a literal set.
        let truth = cx.manager.constant(true);
        return Ok(Members::new(
            [(Key::Bool(false), truth.clone()), (Key::Bool(true), truth)],
            Enumeration::Reducible,
        )
        .into());
    }
    let Some((&first, rest)) = args.split_first() else {
        return Err(Error::refusal(format!(
            "unsupported nullary builtin {}",
            builtin_name(op)
        )));
    };
    // Both sides of a comparison are values. Even in an action guard,
    // a disjunction there short-circuits, including through a lazy LET
    // or operator argument. Restore the action context on errors too.
    let read = |cx: &mut Cx<'_>, expr| {
        if !cx.action_formula || !matches!(op, BuiltinOp::Eq | BuiltinOp::Neq) {
            return eval::eval(cx, expr, env, assigned);
        }
        cx.action_formula = false;
        let result = eval::eval(cx, expr, env, assigned);
        cx.action_formula = true;
        result
    };
    let a = read(cx, first)?;
    if op == BuiltinOp::PowerSet {
        return Ok(Value::powerset(set_operand(cx, a)?));
    }
    if op == BuiltinOp::Domain && rest.is_empty() {
        return super::domain::domain(cx, &a);
    }
    let &[second] = rest else {
        return Err(Error::refusal(format!(
            "unsupported builtin {}",
            builtin_name(op)
        )));
    };
    if matches!(op, BuiltinOp::In | BuiltinOp::NotIn)
        && let Some(result) = infinite_membership(cx, op, &a, second)?
    {
        return Ok(result);
    }
    if matches!(op, BuiltinOp::In | BuiltinOp::NotIn) {
        let inside = if pointwise_set(cx, second, Some(env))? {
            Some(pointwise_membership(cx, &a, second, env, assigned)?)
        } else {
            literal_membership(cx, &a, second, env, assigned)?
        };
        if let Some(inside) = inside {
            return Ok(Value::Bool(if op == BuiltinOp::NotIn {
                cx.manager.not(&inside)?
            } else {
                inside
            }));
        }
    }
    if op == BuiltinOp::Subseteq && by_member(cx, second, Some(env))? {
        let a = subset_operand(cx, &a)?;
        return subset_by_member(cx, &a, second, env, assigned).map(Value::Bool);
    }
    let b = read(cx, second)?;
    match op {
        BuiltinOp::Eq | BuiltinOp::Neq => {
            let equal = equal(cx, a, b)?;
            if op == BuiltinOp::Eq {
                Ok(Value::Bool(equal))
            } else {
                Ok(Value::Bool(cx.manager.not(&equal)?))
            }
        }
        BuiltinOp::In | BuiltinOp::NotIn => {
            let inside = finite_member(cx, a, b, second, env, assigned)?;
            if op == BuiltinOp::In {
                Ok(Value::Bool(inside))
            } else {
                Ok(Value::Bool(cx.manager.not(&inside)?))
            }
        }
        BuiltinOp::Subseteq => {
            let a = subset_operand(cx, &a)?;
            let b = if matches!(b, Value::PowerSet(_)) {
                b
            } else {
                subset_operand(cx, &b)?
            };
            Ok(Value::Bool(ops::subset(cx, &a, &b)?))
        }
        BuiltinOp::Cup | BuiltinOp::Cap | BuiltinOp::SetMinus => set_operation(cx, op, &a, &b),
        _ => Err(Error::refusal(format!("IR builtin {}", builtin_name(op)))),
    }
}

/// Intersection and difference can test the members of a literal against
/// a product before normalizing the result. Check the original domains
/// while the element types are still visible.
fn typed_operands(op: BuiltinOp, left: &Members, right: &Members) -> Result<(), Error> {
    if op != BuiltinOp::Cup {
        ops::typed_domain(&left.items, right)?;
        if op == BuiltinOp::Cap {
            ops::typed_domain(&right.items, left)?;
        }
    }
    Ok(())
}

/// Combine two sets pointwise, preserving their enumeration where needed.
fn set_operation(cx: &mut Cx<'_>, op: BuiltinOp, a: &Value, b: &Value) -> Result<Value, Error> {
    let (a, b) = (subset_operand(cx, a)?, subset_operand(cx, b)?);
    let (Value::Members(left), Value::Members(right)) =
        (binder_domain(cx, a)?, binder_domain(cx, b)?)
    else {
        return Err(Error::refusal("set operation kind"));
    };
    typed_operands(op, &left, &right)?;
    ops::check_members(cx, &left, &right, false)?;
    if op != BuiltinOp::Cup {
        super::records::check_empty_product_members(cx, &left, &right)?;
    }
    let absent = cx.manager.constant(false);
    let mut items = OrderedMap::new();
    for key in ops::merged_keys(&left.items, &right.items) {
        let u = left.items.get(key).unwrap_or(&absent);
        let v = right.items.get(key).unwrap_or(&absent);
        let when = match op {
            BuiltinOp::Cup => cx.manager.or(u, v)?,
            BuiltinOp::Cap => cx.manager.and(u, v)?,
            _ => {
                let outside = cx.manager.not(v)?;
                cx.manager.and(u, &outside)?
            }
        };
        items.insert(key.clone(), when);
    }
    let enumeration = if cx.model.reading_init || cx.model.enumerating {
        set_enumeration(cx, op, &left, &right)?
    } else if left.enumeration == Enumeration::Reducible
        && right.enumeration == Enumeration::Reducible
        && items.keys().any(ops::typed_model)
    {
        // Both operands expose all member kinds in their keys.
        // A typed model value can be checked against the result.
        Enumeration::Reducible
    } else {
        Enumeration::Unproved
    };
    Ok(Members::new(items, enumeration).into())
}
