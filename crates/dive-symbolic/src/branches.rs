//! Witness enumeration.
//!
//! The walk over `Init` or `Next` that yields one witness per way the
//! formula can be satisfied: its guard and the variables it assigns. It
//! follows TLC's enumeration, so the generated count is TLC's.
//!
//! The walk is the Python generator `branches`, turned inside out: each
//! witness goes to `emit` as soon as it is found, in the generator's order,
//! and an error from `emit` stops the walk where Python's consumer would
//! have stopped the generator. Every recursive step goes through
//! [`dialect::branches`], as Python's `self.branches` does, so a dialect
//! that overrides the walk sees each sub-formula.
//!
//! The arms, in the order they are tried:
//!
//! | Formula | Witnesses |
//! |---|---|
//! | `LET` | the body's, under the `LET` values |
//! | `a <= b` and friends of `Naturals` | one, guarded by the comparison |
//! | an operator call | the body's, under the arguments |
//! | a state-level disjunction in an action | one per arm when arms overlap inside an action conjunction that still assigns, else one |
//! | another disjunction | each arm's, every one of which must assign |
//! | a conjunction | the product of the items', left to right |
//! | `\E` | each binding's body, every witness of which must assign |
//! | `IF` or `CASE` | the first arm's whose condition holds, each under its condition and the earlier ones' negation |
//! | `UNCHANGED` | one, assigning the current values |
//! | `x \in S` in `Init` | one per member of `S`, or per function of a function set `[D -> T]` |
//! | `x' \in S` in an action, `x'` not yet assigned | one per member of `S` |
//! | `x' = e` (`x = e` in `Init`) | one, assigning `e` |
//! | a guard: a test, or a state-level formula TLC follows along one path (`one_path`) | one, guarded by it |
//!
//! A false guard ends a branch before its formula is read; a witness whose
//! guard became false on the last step is still yielded, so the generated
//! count stays TLC's.
//!
//! Ported from `scripts/symbolic/engine.py` (`branches`, `initial_choices`,
//! `action_alternatives`).

use dive_ir::{Arg, BuiltinOp, Expr, ExprId, JunctionKind, Level, OpRef, QuantKind, StdOp};

use crate::bdd::{self as dive_bdd_bit, Bdd};
use crate::bind::WITNESS_LIMIT;
use crate::dialect::{self, Binder, EmitBranch, EmitChoice};
use crate::error::{Error, require};
use crate::eval::{self, comprehension, core};
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::value::{Enumeration, Value};

/// The arguments of one `branches` call.
#[derive(Clone, Debug)]
pub struct Call<'a> {
    /// The formula.
    pub expr: ExprId,
    /// The bindings it is read under.
    pub env: &'a Env,
    /// Whether this is `Init`.
    pub init: bool,
    /// The condition accumulated so far.
    pub guard: Bdd,
    /// The variables assigned so far.
    pub assigned: &'a Assigned,
    /// Whether the formula is a conjunct of an action-level conjunction.
    pub action_conjunct: bool,
}

/// The builtins a guard may apply: `=`, `/=`, `\in`, `\notin` and
/// `\subseteq`.
fn guard_builtin(op: BuiltinOp) -> bool {
    matches!(
        op,
        BuiltinOp::Eq | BuiltinOp::Neq | BuiltinOp::In | BuiltinOp::NotIn | BuiltinOp::Subseteq
    )
}

/// Refuses `node` unless it is an action conjunct read as one Boolean
/// guard. Kept out of line so that the witness walk's frame stays small on
/// long conjunctions.
///
/// # Errors
///
/// The refusal `unsupported action guard: <tag>`.
#[inline(never)]
fn admit_guard(ir: &dive_ir::Ir, node: &dive_ir::Node) -> Result<(), Error> {
    let admitted = match &node.expr {
        Expr::Bool(_)
        | Expr::Not(_)
        | Expr::Equiv(..)
        | Expr::Const(_)
        | Expr::Var { primed: false, .. } => true,
        // TLC walks the conclusion of `A => B` as an action where A holds,
        // so B could count several witnesses; a single test counts one.
        Expr::Implies(_, conclusion) => {
            let conclusion = eval::node(ir, *conclusion)?;
            match &conclusion.expr {
                Expr::Bool(_)
                | Expr::Const(_)
                | Expr::Var { .. }
                | Expr::Not(_)
                | Expr::Equiv(..) => true,
                Expr::Builtin { op, .. } => guard_builtin(*op),
                _ => one_path(ir, conclusion, 0)?,
            }
        }
        Expr::Quant {
            kind: QuantKind::Forall,
            body,
            ..
        } => {
            matches!(node.level, Level::Constant | Level::State)
                && one_path(ir, eval::node(ir, *body)?, 0)?
        }
        Expr::Builtin { op, .. } => guard_builtin(*op),
        _ => one_path(ir, node, 0)?,
    };
    require(
        admitted,
        &format!("unsupported action guard: {}", node.expr.tag()),
    )
}

/// Whether `node` is a formula over the current state that TLC's successor
/// walk, and Core's, follows along one path, so that one witness guarded
/// by its value is exact. Its leaves are `TRUE`, constants, unprimed
/// variables, function applications and field selections rooted at a state
/// variable, `~`, `<=>` and
/// the tests of [`guard_builtin`], joined by `/\`, by `=>` (TLC walks the
/// conclusion where the premise holds) and by bounded `\A` (walked as the
/// conjunction of its instances). A
/// disjunction, `\E`, `IF`, `CASE` or an operator call may branch and is
/// not one path; nor is a formula nested deeper than [`ONE_PATH_DEPTH`].
fn one_path(ir: &dive_ir::Ir, node: &dive_ir::Node, depth: usize) -> Result<bool, Error> {
    if depth > ONE_PATH_DEPTH || !matches!(node.level, Level::Constant | Level::State) {
        return Ok(false);
    }
    Ok(match &node.expr {
        Expr::Bool(_)
        | Expr::Const(_)
        | Expr::Not(_)
        | Expr::Equiv(..)
        | Expr::Var { primed: false, .. } => true,
        // A stored value can be read through any chain of fields and indices.
        // A constructed function can branch when TLC walks its body as an action.
        Expr::FcnApply { fcn: receiver, .. }
        | Expr::RecordSelect {
            record: receiver, ..
        } => {
            let receiver = eval::node(ir, *receiver)?;
            matches!(
                receiver.expr,
                Expr::Var { .. } | Expr::FcnApply { .. } | Expr::RecordSelect { .. }
            ) && one_path(ir, receiver, depth + 1)?
        }
        Expr::Builtin { op, .. } => guard_builtin(*op),
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for &item in items {
                if !one_path(ir, eval::node(ir, item)?, depth + 1)? {
                    return Ok(false);
                }
            }
            true
        }
        Expr::Implies(_, conclusion) => one_path(ir, eval::node(ir, *conclusion)?, depth + 1)?,
        Expr::Quant {
            kind: QuantKind::Forall,
            bounds,
            body,
        } => {
            bounds.iter().all(|bound| bound.domain.is_some())
                && one_path(ir, eval::node(ir, *body)?, depth + 1)?
        }
        _ => false,
    })
}

/// The deepest nesting [`one_path`] reads.
const ONE_PATH_DEPTH: usize = 64;

/// Whether TLC reads `expr` as one Boolean wherever it stands: a constant,
/// a negation, a comparison, or a conjunction of such guards. A disjunct of
/// this shape gives one witness where it holds.
fn plain_guard(ir: &dive_ir::Ir, expr: ExprId) -> Result<bool, Error> {
    Ok(match &eval::node(ir, expr)?.expr {
        Expr::Const(_) | Expr::Bool(_) | Expr::Not(_) => true,
        Expr::Builtin { op, .. } => guard_builtin(*op),
        Expr::Apply {
            callee: OpRef::Std(op),
            ..
        } => matches!(
            op,
            StdOp::NaturalsLeq
                | StdOp::NaturalsGeq
                | StdOp::NaturalsLt
                | StdOp::NaturalsGt
                | StdOp::IntegersLeq
                | StdOp::IntegersGeq
                | StdOp::IntegersLt
                | StdOp::IntegersGt
        ),
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for &item in items {
                if !plain_guard(ir, item)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    })
}

/// The state variable `expr` reads and whether it is primed, when it is one.
fn variable(cx: &Cx<'_>, expr: ExprId) -> Result<Option<(dive_ir::VarId, bool)>, Error> {
    Ok(match &eval::node(cx.ir, expr)?.expr {
        Expr::Var { var, primed } => Some((*var, *primed)),
        _ => None,
    })
}

/// The name of state variable `var`.
fn name<'c>(cx: &'c Cx<'_>, var: dive_ir::VarId) -> Result<&'c str, Error> {
    cx.model
        .names
        .get(var.index())
        .map(String::as_str)
        .ok_or_else(|| {
            Error::Bug(format!(
                "state variable {} is outside the specification",
                var.0
            ))
        })
}

/// `assigned` with `var` set to `value`, appended after the others.
fn extended(assigned: &Assigned, var: dive_ir::VarId, value: Value) -> Assigned {
    let mut result = assigned.clone();
    result.insert(var, value);
    result
}

/// Runs one step of a flat conjunction's walk, refusing by name once the
/// walk has used the stack the evaluator may (the measure
/// [`Cx::nested`](crate::model::Cx::nested) applies, without its depth
/// count: a conjunction is one level of nesting however many items it has).
///
/// The walk follows Python's lazy generators, which reach the next item
/// under each witness before the item's next witness, so it recurses per
/// item rather than iterating; collecting an item's witnesses first would
/// move its refusals and probe events ahead of the earlier witnesses'
/// subtrees.
fn stacked<T>(body: impl FnOnce() -> Result<T, Error>) -> Result<T, Error> {
    let outermost = crate::limits::enter_stack()?;
    let result = body();
    crate::limits::leave_stack(outermost);
    result
}

/// `self.branches(...)` on a sub-formula with the caller's bindings, one
/// level of [`Cx::nested`](crate::model::Cx::nested) deeper.
fn recurse(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    expr: ExprId,
    env: &Env,
    action_conjunct: bool,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let next = Call {
        expr,
        env,
        init: call.init,
        guard: call.guard.clone(),
        assigned: call.assigned,
        action_conjunct,
    };
    cx.nested(|cx| dialect::branches(cx, &next, emit))
}

/// The witnesses of `call`. Base body of the
/// [`branches`](crate::dialect::Dialect::branches) hook.
///
/// # Errors
///
/// The refusals of the formulas the walk does not admit (`unsupported
/// action guard: <tag>`, `UNCHANGED in Init`, `UNCHANGED of non-variable`, `duplicate assignment
/// <name>`, `choice without assignment in action guard`, `unsupported action
/// guard: overlapping boolean alternatives`, `CASE with no conditions
/// true`), the evaluator's refusals, a
/// stop, or `emit`'s error.
#[allow(
    clippy::too_many_lines,
    reason = "one arm per formula, in the order of the Python generator"
)]
pub fn base(cx: &mut Cx<'_>, call: &Call<'_>, emit: &mut EmitBranch<'_>) -> Result<(), Error> {
    if cx.manager.is_false(&call.guard) {
        return Ok(());
    }
    let ir = cx.ir;
    let node = eval::node(ir, call.expr)?;
    let assigned = call.assigned;
    let guard = &call.guard;
    match &node.expr {
        Expr::Let { defs, body } => {
            let scope = let_scope(cx, call, defs)?;
            return recurse(cx, call, *body, &scope, call.action_conjunct, emit);
        }
        // TLC calls a standard operator's Java method on the values of its
        // arguments, never walking a definition, so the conjunct is one
        // test: one witness under its truth. Assignments, `UNCHANGED`,
        // `ENABLED` and the action operators are other nodes, taken below.
        // The evaluator refuses an operator it does not implement by name,
        // a value that is not Boolean, and a next-state value not assigned.
        Expr::Apply {
            callee: OpRef::Std(_),
            ..
        } => {
            return yield_guard(cx, call, emit);
        }
        // TLC evaluates a constant-level module definition without
        // arguments once, before the search (`processConstantDefns`), and
        // reads its value wherever it stands: one test, one witness, however
        // many of its disjuncts hold. A `LET` definition is walked.
        Expr::Def(_) if node.level == Level::Constant => {
            return yield_guard(cx, call, emit);
        }
        Expr::Def(def) if !cx.model.overrides.contains_key(def) => {
            let (body, frame) = called(cx, call, *def, &[])?;
            return recurse(cx, call, body, &frame, call.action_conjunct, emit);
        }
        // A lazy `LET` value stands where its use does, as an operator body
        // does: TLC walks its definition there.
        Expr::Local(local)
            if call.env.frame(local.up).is_some_and(|frame| {
                !frame.locals.contains_key(&local.slot) && frame.lazy(local.slot).is_some()
            }) =>
        {
            let Some(lazy) = call
                .env
                .frame(local.up)
                .and_then(|frame| frame.lazy(local.slot))
            else {
                return Err(Error::Bug("a lazy LET value vanished".to_owned()));
            };
            return recurse(cx, call, lazy.body, &lazy.env, call.action_conjunct, emit);
        }
        Expr::Apply { callee, args } => {
            let args: &[Arg] = args;
            let (body, frame) = applied(cx, call, callee, args)?;
            return recurse(cx, call, body, &frame, call.action_conjunct, emit);
        }
        Expr::Junction { kind, items, .. } => {
            return junction(cx, call, node.level, *kind, items, emit);
        }
        // Out of line, so that this recursive walk keeps a small frame.
        Expr::Quant { kind, bounds, body } if !call.init && node.level == Level::State => {
            let forall = matches!(kind, QuantKind::Forall);
            return state_quantifier(cx, call, forall, bounds, *body, emit);
        }
        Expr::Quant {
            kind: QuantKind::Exists,
            bounds,
            body,
        } => return exists(cx, call, bounds, *body, emit),
        Expr::If { cond, then, other } => {
            return selected(cx, call, [(*cond, *then)], Some(*other), emit);
        }
        Expr::Case { arms, other } => {
            let arms = arms.iter().map(|arm| (arm.guard, arm.value));
            return selected(cx, call, arms, *other, emit);
        }
        Expr::Unchanged(operand) => return unchanged(cx, call, *operand, emit),
        Expr::Builtin {
            op: BuiltinOp::In,
            args,
        } if call.init => {
            if let [left, right] = &args[..]
                && let Some((var, false)) = variable(cx, *left)?
                && !assigned.contains_key(&var)
            {
                let domain = member_domain(cx, call, *right)?;
                return dialect::initial_choices(cx, &domain, &mut |cx, included, value| {
                    let active = cx.manager.and(guard, &included)?;
                    emit(cx, active, &extended(assigned, var, value))
                });
            }
        }
        Expr::Builtin {
            op: BuiltinOp::In,
            args,
        } => {
            if primed_choice(cx, call, args, emit)? {
                return Ok(());
            }
        }
        Expr::Builtin {
            op: BuiltinOp::Eq,
            args,
        } => {
            if let [left, right] = &args[..]
                && let Some((var, primed)) = variable(cx, *left)?
                && primed != call.init
            {
                require(
                    !assigned.contains_key(&var),
                    &format!("duplicate assignment {}", name(cx, var)?),
                )?;
                // The path condition of this assignment: the conjuncts to
                // its left, the enclosing IF and CASE arms and `\E`
                // bindings, never a sibling disjunct.
                let outer = cx.model.choose_guard.replace(guard.clone());
                let value = evaluated(cx, call, *right);
                cx.model.choose_guard = outer;
                return emit(cx, guard.clone(), &extended(assigned, var, value?));
            }
        }
        _ => {}
    }
    admit_guard(ir, node)?;
    yield_guard(cx, call, emit)
}

/// Runs `body`, an evaluation within the walk, under the branch guard:
/// what TLC has evaluated to TRUE before reaching it ([`Cx::context`]).
/// Never wrap an `emit`, whose continuation sets its own.
///
/// # Errors
///
/// `body`'s errors; a stop.
pub fn within<'a, T>(
    cx: &mut Cx<'a>,
    call: &Call<'_>,
    body: impl FnOnce(&mut Cx<'a>) -> Result<T, Error>,
) -> Result<T, Error> {
    ops::narrowed(cx, &call.guard, body)
}

// The evaluations of the walk, each under the branch guard. They are
// functions of their own so that the frames of the walk, which stay on the
// stack across `emit`, do not grow (a conjunction recurses once per item).

/// `expr` under the branch guard.
#[inline(never)]
fn evaluated(cx: &mut Cx<'_>, call: &Call<'_>, expr: ExprId) -> Result<Value, Error> {
    within(cx, call, |cx| eval::eval(cx, expr, call.env, call.assigned))
}

/// `body` under the branch guard, in action position.
fn in_action<'a, T>(
    cx: &mut Cx<'a>,
    call: &Call<'_>,
    body: impl FnOnce(&mut Cx<'a>) -> Result<T, Error>,
) -> Result<T, Error> {
    let saved = std::mem::replace(&mut cx.action_formula, true);
    let result = within(cx, call, body);
    cx.action_formula = saved;
    result
}

/// The body and frame of a call of `def` under the branch guard. TLC reads
/// an argument where the body uses it, which may be action position, so the
/// arguments are read there.
#[inline(never)]
fn called(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    def: dive_ir::DefId,
    args: &[Arg],
) -> Result<(ExprId, Env), Error> {
    in_action(cx, call, |cx| {
        core::call(cx, def, args, call.env, call.assigned)
    })
}

/// The body and frame of `callee(args)`, where the callee may be an
/// operator parameter bound to the definition passed, under the branch
/// guard as [`called`].
#[inline(never)]
fn applied(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    callee: &OpRef,
    args: &[Arg],
) -> Result<(ExprId, Env), Error> {
    in_action(cx, call, |cx| {
        core::apply_call(cx, callee, args, call.env, call.assigned)
    })
}

/// The scope of a `LET` under the branch guard. TLC reads a definition
/// where the body uses it, which may be action position, so the
/// definitions are read there.
#[inline(never)]
fn let_scope(cx: &mut Cx<'_>, call: &Call<'_>, defs: &[dive_ir::DefId]) -> Result<Env, Error> {
    in_action(cx, call, |cx| {
        comprehension::let_scope(cx, defs, call.env, call.assigned)
    })
}

/// The set `x \in expr` ranges over, under the branch guard.
#[inline(never)]
fn member_domain(cx: &mut Cx<'_>, call: &Call<'_>, expr: ExprId) -> Result<Value, Error> {
    within(cx, call, |cx| {
        dialect::member_domain(cx, expr, call.env, call.assigned)
    })
}

/// The witnesses of `\E bounds : body`. The domains are read under the
/// branch guard; each arm's walk sets its own.
#[inline(never)]
fn exists(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    bounds: &[dive_ir::Bound],
    body: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    if !call.init && crate::choice::enabled(cx) && chosen(cx, call, bounds, body, emit)? {
        return Ok(());
    }
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
    };
    let outer = cx.context.clone();
    within(cx, call, |cx| {
        dialect::bindings(
            cx,
            &binder,
            call.env,
            call.assigned,
            &mut |cx, _, when, scope| {
                let active = cx.manager.and(&call.guard, &when)?;
                let arm = Call {
                    expr: body,
                    env: scope,
                    init: call.init,
                    guard: active,
                    assigned: call.assigned,
                    action_conjunct: false,
                };
                let inside = std::mem::replace(&mut cx.context, outer.clone());
                let result = cx.nested(|cx| action_alternatives(cx, &arm, emit));
                cx.context = inside;
                result
            },
        )
    })
}

/// Spike: whether `expr` holds `x' = r` or `x' = [x EXCEPT ... = r]` for the
/// bound `slot`: only then do the choice bits sit beside the state bits.
fn assigned_directly(cx: &Cx<'_>, expr: ExprId, slot: dive_ir::Slot) -> Result<bool, Error> {
    let bound = |id: ExprId| -> Result<bool, Error> {
        Ok(matches!(&eval::node(cx.ir, id)?.expr,
            Expr::Local(local) if local.up == 0 && local.slot == slot))
    };
    let mut pending = vec![expr];
    while let Some(id) = pending.pop() {
        let node = eval::node(cx.ir, id)?;
        if let Expr::Builtin { op: BuiltinOp::Eq, args } = &node.expr
            && let [left, right] = &args[..]
            && matches!(&eval::node(cx.ir, *left)?.expr, Expr::Var { primed: true, .. })
        {
            if bound(*right)? {
                return Ok(true);
            }
            if let Expr::Except { updates, .. } = &eval::node(cx.ir, *right)?.expr {
                for update in updates {
                    if bound(update.value)? {
                        return Ok(true);
                    }
                }
            }
        }
        node.expr.for_each_child(|child| pending.push(child));
    }
    Ok(false)
}

/// Spike: `\E r \in SUBSET S` as one arm over choice bits.
#[inline(never)]
fn chosen(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    bounds: &[dive_ir::Bound],
    body: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    let [dive_ir::Bound { vars, tuple: false, domain: Some(domain) }] = bounds else {
        return Ok(false);
    };
    let [slot] = &vars[..] else { return Ok(false) };
    if !assigned_directly(cx, body, *slot)? {
        return Ok(false);
    }
    let Value::PowerSet(power) = member_domain(cx, call, *domain)? else {
        return Ok(false);
    };
    let Some((value, valid, bits)) = crate::choice::subset(cx, &power.domain)? else {
        return Ok(false);
    };
    let mut scope = call.env.clone();
    scope.locals.insert(*slot, value);
    let arm = Call {
        expr: body,
        env: &scope,
        init: false,
        guard: cx.manager.and(&call.guard, &valid)?,
        assigned: call.assigned,
        action_conjunct: false,
    };
    let base = cx.model.choices.len();
    cx.model.choices.extend(bits);
    let result = cx.nested(|cx| action_alternatives(cx, &arm, emit));
    cx.model.choices.truncate(base);
    result.map(|()| true)
}

/// The witnesses of `IF` or `CASE`: each arm's formula, walked where its
/// condition holds and no earlier one does, then `other` where none holds.
///
/// TLC's `getNextStates` (`OPCODE_ite`, `OPCODE_case`) evaluates the
/// conditions in order in each state and walks only the first arm whose
/// condition is true, so the arms' guards are disjoint and each state's
/// witnesses are its arm's. Once every state has taken an arm, no later
/// condition is read. A `CASE` without `OTHER` that can fall through in the
/// layout is an evaluation error in TLC, refused here by name.
///
/// Kept out of [`base`] so its frame does not grow the walk's recursion.
#[inline(never)]
fn selected(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    arms: impl IntoIterator<Item = (ExprId, ExprId)>,
    other: Option<ExprId>,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let mut rest = call.guard.clone();
    for (condition, formula) in arms {
        if cx.manager.is_false(&rest) {
            return Ok(());
        }
        // TLC reads a condition only where no earlier one holds.
        let value = ops::narrowed(cx, &rest, |cx| {
            eval::eval(cx, condition, call.env, call.assigned)
        })?;
        let holds = dialect::boolean(cx, &value)?;
        let taken = cx.manager.and(&rest, &holds)?;
        walk_arm(cx, call, formula, taken, emit)?;
        let fails = cx.manager.not(&holds)?;
        rest = cx.manager.and(&rest, &fails)?;
    }
    if let Some(formula) = other {
        return walk_arm(cx, call, formula, rest, emit);
    }
    if !cx.manager.is_false(&rest) {
        let legal = legal_codes(cx)?;
        rest = cx.manager.and(&rest, &legal)?;
    }
    require(cx.manager.is_false(&rest), "CASE with no conditions true")
}

/// The states in which no field takes one of its padding codes: the only
/// states a search can reach.
pub(crate) fn legal_codes(cx: &mut Cx<'_>) -> Result<Bdd, Error> {
    let mut terms = Vec::new();
    let leaves: Vec<_> = cx
        .model
        .layout
        .values()
        .filter_map(|leaf| Some((leaf.bits.clone(), leaf.choices.clone()?)))
        .collect();
    for (bits, choices) in leaves {
        let currents = bits
            .iter()
            .map(|&bit| cx.manager.current(bit))
            .collect::<Result<Vec<_>, _>>()?;
        for (code, key) in choices.iter().enumerate() {
            if key.is_padding() {
                let code = u64::try_from(code)
                    .map_err(|_| Error::Bug("a layout code beyond 2^64".to_owned()))?;
                let spare = cx.manager.encoding(&currents, code)?;
                terms.push(cx.manager.not(&spare)?);
            }
        }
    }
    cx.manager.conjunction(&terms)
}

/// `self.branches(...)` on one arm of `IF` or `CASE` under `guard`, one
/// level of [`Cx::nested`](crate::model::Cx::nested) deeper.
///
/// A `FALSE` arm (`IF c THEN A ELSE FALSE`, also through definitions
/// without arguments such as `ELSE Stop` with `Stop == FALSE`) has no
/// witnesses: TLC takes no step from a state that selects it, so it is not
/// walked, as an empty witness of a whole `Next` would not encode.
fn walk_arm(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    formula: ExprId,
    guard: Bdd,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    if false_arm(cx, call, formula)? {
        return Ok(());
    }
    // TLC walks the selected arm in the IF's or CASE's own position.
    let arm = Call {
        expr: formula,
        env: call.env,
        init: call.init,
        guard,
        assigned: call.assigned,
        action_conjunct: call.action_conjunct,
    };
    cx.nested(|cx| dialect::branches(cx, &arm, emit))
}

/// Whether `formula` is the literal `FALSE`, through at most
/// [`FALSE_ARM_DEPTH`] definitions without arguments that the configuration
/// does not replace. Anything else, a deeper chain included, is walked.
fn false_arm(cx: &mut Cx<'_>, call: &Call<'_>, formula: ExprId) -> Result<bool, Error> {
    let mut target = formula;
    for _ in 0..FALSE_ARM_DEPTH {
        match &eval::node(cx.ir, target)?.expr {
            Expr::Bool(false) => return Ok(true),
            Expr::Def(def) if !cx.model.overrides.contains_key(def) => {
                target = core::call(cx, *def, &[], call.env, call.assigned)?.0;
            }
            _ => return Ok(false),
        }
    }
    Ok(false)
}

/// The most definitions [`false_arm`] follows.
const FALSE_ARM_DEPTH: usize = 64;

/// `call.expr`, a formula in action position, under the branch guard.
/// TLC's `getNextStates` explores every disjunct of such a formula, so its
/// disjunctions do not narrow ([`Cx::action_formula`]).
///
/// # Errors
///
/// The evaluator's refusals; a stop.
#[inline(never)]
pub fn formula(cx: &mut Cx<'_>, call: &Call<'_>) -> Result<Value, Error> {
    in_action(cx, call, |cx| {
        eval::eval(cx, call.expr, call.env, call.assigned)
    })
}

/// A state-level `\A` or `\E` in an action (a constant-level one keeps
/// its refusal). While a variable is
/// unassigned, TLC's `getNextStates` walks it: `\E` as one arm per element,
/// as it walks `\/`, and `\A` as the conjunction of its bodies, so a
/// disjunction in a body is split there as anywhere else. Once every
/// variable is assigned it is one Boolean. The domain is read under the
/// branch guard; an element outside a state-dependent domain leaves `\A`
/// unconstrained.
#[inline(never)]
fn state_quantifier(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    forall: bool,
    bounds: &[dive_ir::Bound],
    body: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    // A `\A` over one test, and either quantifier once every variable is
    // assigned, is one Boolean.
    let single = forall
        && matches!(
            &eval::node(cx.ir, body)?.expr,
            Expr::Builtin { op, .. } if guard_builtin(*op)
        );
    if single || call.assigned.len() >= cx.model.names.len() {
        return yield_guard(cx, call, emit);
    }
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
    };
    let mut arms: Vec<(Bdd, Env)> = Vec::new();
    in_action(cx, call, |cx| {
        dialect::bindings(
            cx,
            &binder,
            call.env,
            call.assigned,
            &mut |_, _, when, scope| {
                arms.push((when, scope.clone()));
                Ok(())
            },
        )
    })?;
    if forall {
        return every(
            cx,
            call,
            body,
            &arms,
            call.guard.clone(),
            call.assigned,
            emit,
        );
    }
    for (when, scope) in &arms {
        let arm = Call {
            expr: body,
            env: scope,
            init: false,
            guard: cx.manager.and(&call.guard, when)?,
            assigned: call.assigned,
            action_conjunct: call.action_conjunct,
        };
        cx.nested(|cx| dialect::branches(cx, &arm, emit))?;
    }
    Ok(())
}

/// The witnesses of `\A`'s bodies at `arms`: every combination of one
/// witness of each body, or of its absence outside a state-dependent
/// domain, in order. A state-level body assigns nothing, so each body is
/// walked once, under what the bodies before it have made TRUE, and the
/// combinations are built element by element; the nesting depth does not
/// grow with the number of elements.
fn every(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    body: ExprId,
    arms: &[(Bdd, Env)],
    active: Bdd,
    assigned: &Assigned,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let base = cx.model.choices.len();
    let merging = crate::choice::enabled(cx);
    let mut held: Vec<dive_bdd_bit::Bit> = Vec::new();
    let mut partials = vec![active];
    for (when, scope) in arms {
        let mut prior = cx.manager.constant(false);
        for partial in &partials {
            prior = cx.manager.or(&prior, partial)?;
        }
        let arm = Call {
            expr: body,
            env: scope,
            init: false,
            guard: cx.manager.and(&prior, when)?,
            assigned,
            action_conjunct: call.action_conjunct,
        };
        let mut factors = Vec::new();
        let mut used: Vec<Vec<dive_bdd_bit::Bit>> = Vec::new();
        cx.nested(|cx| {
            dialect::branches(cx, &arm, &mut |cx, guard, values| {
                if values.len() != assigned.len() {
                    return Err(Error::Bug(
                        "a state-level universal body that assigns".to_owned(),
                    ));
                }
                factors.push(guard);
                used.push(cx.model.choices[base..].to_vec());
                Ok(())
            })
        })?;
        factors.push(cx.manager.not(when)?);
        used.push(Vec::new());
        if merging {
            let mut live = Vec::new();
            let mut own = Vec::new();
            for (factor, bits) in factors.into_iter().zip(used) {
                if !cx.manager.is_false(&factor) {
                    live.push(factor);
                    own.push(bits);
                }
            }
            factors = live;
            held.extend(crate::choice::pad(cx, &mut factors, &own)?);
            if factors.len() > 1 && partials.len() * factors.len() > 64 {
                let (merged, bits) = crate::choice::indexed(cx, &factors)?;
                factors = vec![merged];
                held.extend(bits);
            }
        }
        let mut next = Vec::new();
        for partial in &partials {
            for factor in &factors {
                let both = cx.manager.and(partial, factor)?;
                if cx.manager.is_false(&both) {
                    continue;
                }
                require(
                    next.len() < WITNESS_LIMIT,
                    "transition exceeds 100000 expanded action witnesses",
                )?;
                next.push(both);
            }
        }
        partials = next;
    }
    cx.model.choices.extend(held);
    let mut result = Ok(());
    for partial in partials {
        result = emit(cx, partial, assigned);
        if result.is_err() {
            break;
        }
    }
    cx.model.choices.truncate(base);
    result
}

/// One witness that assigns nothing, guarded by the formula's value.
fn yield_guard(cx: &mut Cx<'_>, call: &Call<'_>, emit: &mut EmitBranch<'_>) -> Result<(), Error> {
    let value = formula(cx, call)?;
    let holds = dialect::boolean(cx, &value)?;
    let active = cx.manager.and(&call.guard, &holds)?;
    emit(cx, active, call.assigned)
}

/// The witnesses of a conjunction or disjunction.
fn junction(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    level: Level,
    kind: JunctionKind,
    items: &[ExprId],
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    match kind {
        JunctionKind::Or if !call.init && matches!(level, Level::State | Level::Constant) => {
            boolean_alternatives(cx, call, level, items, emit)
        }
        JunctionKind::Or => {
            for &item in items {
                let arm = Call {
                    expr: item,
                    env: call.env,
                    init: call.init,
                    guard: call.guard.clone(),
                    assigned: call.assigned,
                    action_conjunct: false,
                };
                action_alternatives(cx, &arm, emit)?;
            }
            Ok(())
        }
        // TLC walks a conjunction conjunct by conjunct whatever its level,
        // so a state-level one keeps the action position.
        JunctionKind::And => conjunction(
            cx,
            call,
            items,
            call.action_conjunct || level == Level::Action,
            call.guard.clone(),
            call.assigned,
            emit,
        ),
    }
}

/// The witnesses of `items` from the first, each item's walked under every
/// witness of the ones before it.
fn conjunction(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    items: &[ExprId],
    action_conjunct: bool,
    active: Bdd,
    values: &Assigned,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let Some((&first, rest)) = items.split_first() else {
        return emit(cx, active, values);
    };
    let item = Call {
        expr: first,
        env: call.env,
        init: call.init,
        guard: active,
        assigned: values,
        action_conjunct,
    };
    stacked(|| {
        dialect::branches(cx, &item, &mut |cx, guard, assigned| {
            conjunction(cx, call, rest, action_conjunct, guard, assigned, emit)
        })
    })
}

/// The arms of a disjunction, with nested disjunctions read as their arms,
/// as TLC walks them: SANY parses `A \/ B \/ C` as `(A \/ B) \/ C`.
fn disjuncts(ir: &dive_ir::Ir, items: &[ExprId]) -> Result<Vec<ExprId>, Error> {
    let mut out = Vec::with_capacity(items.len());
    let mut stack: Vec<ExprId> = items.iter().rev().copied().collect();
    while let Some(item) = stack.pop() {
        match &eval::node(ir, item)?.expr {
            Expr::Junction {
                kind: JunctionKind::Or,
                items,
                ..
            } => stack.extend(items.iter().rev().copied()),
            _ => out.push(item),
        }
    }
    Ok(out)
}

/// A state-level disjunction inside an action: the arms are read as Boolean
/// guards. Arms that overlap under the guard are enumerated one witness each,
/// which only an action conjunction that still has variables to assign
/// admits; otherwise their union is one witness.
fn boolean_alternatives(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    level: Level,
    items: &[ExprId],
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    // A literal disjunction inside an action conjunction enumerates its arms
    // until all variables are bound. A completed assignment can instead
    // evaluate a pending state predicate as one Boolean. A constant-level
    // disjunction, as in an operator body over its parameters such as
    // `IsSafe(S) == \/ S \subseteq C \/ ...`, is walked the same way; only a
    // constant definition without arguments is read as one value, before
    // its body is reached.
    let can_count_arms = call.action_conjunct
        && call.assigned.len() < cx.model.names.len()
        && matches!(level, Level::State | Level::Constant);
    let mut alternatives = Vec::with_capacity(items.len());
    let mut overlapping = false;
    let mut combined = cx.manager.constant(false);
    for item in disjuncts(cx.ir, items)? {
        let node = eval::node(cx.ir, item)?;
        let admitted = match &node.expr {
            Expr::Const(_) | Expr::Bool(_) => true,
            _ => plain_guard(cx.ir, item)? || one_path(cx.ir, node, 0)?,
        };
        require(
            admitted,
            &format!("unsupported action guard: {}", node.expr.tag()),
        )?;
        let value = evaluated(cx, call, item)?;
        let alternative = dialect::boolean(cx, &value)?;
        let shared = cx.manager.and(&alternative, &combined)?;
        let shared = cx.manager.and(&shared, &call.guard)?;
        if !cx.manager.is_false(&shared) {
            require(
                can_count_arms,
                "unsupported action guard: overlapping boolean alternatives",
            )?;
            overlapping = true;
        }
        combined = cx.manager.or(&combined, &alternative)?;
        alternatives.push(alternative);
    }
    if overlapping {
        for alternative in &alternatives {
            let active = cx.manager.and(&call.guard, alternative)?;
            if !cx.manager.is_false(&active) {
                emit(cx, active, call.assigned)?;
            }
        }
        Ok(())
    } else {
        let active = cx.manager.and(&call.guard, &combined)?;
        emit(cx, active, call.assigned)
    }
}

/// The leaves of `UNCHANGED` operand `expr`, in order: definitions that are
/// not replaced by a value are expanded and tuples flattened at every depth,
/// since `<<a, <<b, c>>>>' = <<a, <<b, c>>>>` holds exactly when each of `a`,
/// `b` and `c` is unchanged.
fn unchanged_items(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    expr: ExprId,
    items: &mut Vec<ExprId>,
) -> Result<(), Error> {
    let ir = cx.ir;
    match &eval::node(ir, expr)?.expr {
        Expr::Def(def) if !cx.model.overrides.contains_key(def) => {
            let body = core::call(cx, *def, &[], call.env, call.assigned)?.0;
            cx.nested(|cx| unchanged_items(cx, call, body, items))
        }
        Expr::Tuple(elements) => {
            for &element in elements {
                unchanged_items(cx, call, element, items)?;
            }
            Ok(())
        }
        _ => {
            items.push(expr);
            Ok(())
        }
    }
}

/// `UNCHANGED v`: one witness that assigns each variable of `v` its current
/// value, the very value the layout holds, so the encoding skips it.
fn unchanged(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    operand: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    require(!call.init, "UNCHANGED in Init")?;
    let mut items = Vec::new();
    unchanged_items(cx, call, operand, &mut items)?;
    let mut result = call.assigned.clone();
    for item in items {
        let Some((var, false)) = variable(cx, item)? else {
            return Err(Error::refusal("UNCHANGED of non-variable"));
        };
        require(
            !result.contains_key(&var),
            &format!("duplicate assignment {}", name(cx, var)?),
        )?;
        let current = cx.model.state.get(&var).cloned().ok_or_else(|| {
            Error::Bug(format!(
                "state variable {} has no layout value",
                name(cx, var).unwrap_or("?")
            ))
        })?;
        result.insert(var, current);
    }
    emit(cx, call.guard.clone(), &result)
}

/// The values `x \in domain` offers in `Init`. Base body of the
/// [`initial_choices`](crate::dialect::Dialect::initial_choices) hook.
///
/// # Errors
///
/// The refusals `Init choice over a non-atomic set` and `Init membership may
/// enumerate duplicate witnesses in a lazy set`, a refusal of members of
/// kinds TLC cannot compare, or `emit`'s error.
pub fn initial_choices(
    cx: &mut Cx<'_>,
    domain: &Value,
    emit: &mut EmitChoice<'_>,
) -> Result<(), Error> {
    if let Value::FunctionSpace(space) = domain {
        return initial_functions(cx, space, emit);
    }
    if let Value::RecordSpace(space) = domain {
        return initial_records(cx, space, emit);
    }
    let Value::Members(members) = domain else {
        return Err(Error::refusal("Init choice over a non-atomic set"));
    };
    require(
        members.enumeration != Enumeration::Unproved,
        "Init membership may enumerate duplicate witnesses in a lazy set",
    )?;
    ops::comparable([members.items.keys()])?;
    for (key, included) in members.items.iter() {
        let value = ops::atom(cx, key)?;
        emit(cx, included.clone(), value)?;
    }
    Ok(())
}

/// The values `x \in [S -> T]` offers in `Init`, for a constant domain `S`
/// and a set `T` of scalars: every function, one witness each, the first
/// domain element varying slowest.
///
/// TLC enumerates the function set once per function, so the generated
/// count is `|T|` to the power `|S|` under the members' conditions. A
/// codomain of other kinds, or one whose enumeration may repeat members,
/// is refused by name.
fn initial_functions(
    cx: &mut Cx<'_>,
    space: &crate::value::FunctionSpace,
    emit: &mut EmitChoice<'_>,
) -> Result<(), Error> {
    let keys = dialect::static_set(cx, &space.domain)?;
    let Value::Members(codomain) = &space.codomain else {
        return Err(Error::refusal(
            "Init choice over a function set with a non-atomic codomain",
        ));
    };
    require(
        codomain.enumeration != Enumeration::Unproved,
        "Init membership may enumerate duplicate witnesses in a lazy set",
    )?;
    ops::comparable([codomain.items.keys()])?;
    let mut choices = Vec::with_capacity(codomain.items.len());
    for (key, included) in codomain.items.iter() {
        choices.push((ops::atom(cx, key)?, included.clone()));
    }
    if choices.is_empty() && !keys.is_empty() {
        return Ok(());
    }
    let mut digits = vec![0_usize; keys.len()];
    loop {
        let mut function = crate::value::Function::default();
        let mut included = cx.manager.constant(true);
        for (key, &digit) in keys.iter().zip(&digits) {
            let (value, when) = &choices[digit];
            function.0.insert(key.clone(), value.clone());
            included = cx.manager.and(&included, when)?;
        }
        emit(cx, included, function.into())?;
        // The next function: the last domain element varies fastest.
        let mut position = digits.len();
        loop {
            if position == 0 {
                return Ok(());
            }
            position -= 1;
            digits[position] += 1;
            if digits[position] < choices.len() {
                break;
            }
            digits[position] = 0;
        }
    }
}

/// The values `x \in [f : S, g : T, ...]` offers in `Init` when a field set
/// is a set of functions or records: every record, one witness each, the
/// first field varying slowest. Each field offers what `x \in S` would offer
/// on its own, so the generated count is the product of the fields' counts.
/// A field offering more than [`INIT_LIMIT`](crate::encode::INIT_LIMIT)
/// values is refused as `Init` would be.
fn initial_records(
    cx: &mut Cx<'_>,
    space: &crate::value::RecordSpace,
    emit: &mut EmitChoice<'_>,
) -> Result<(), Error> {
    let mut fields = Vec::with_capacity(space.0.len());
    for (name, set) in &space.0 {
        let mut choices: Vec<(Value, Bdd)> = Vec::new();
        dialect::initial_choices(cx, set, &mut |_, included, value| {
            require(
                choices.len() < crate::encode::INIT_LIMIT,
                "Init exceeds 100000 expanded witnesses",
            )?;
            choices.push((value, included));
            Ok(())
        })?;
        if choices.is_empty() {
            return Ok(());
        }
        fields.push((name, choices));
    }
    let mut digits = vec![0_usize; fields.len()];
    loop {
        let mut record = crate::value::Function::default();
        let mut included = cx.manager.constant(true);
        for ((name, choices), &digit) in fields.iter().zip(&digits) {
            let (value, when) = &choices[digit];
            record.0.insert((*name).clone(), value.clone());
            included = cx.manager.and(&included, when)?;
        }
        emit(cx, included, record.into())?;
        // The next record: the last field varies fastest.
        let mut position = digits.len();
        loop {
            if position == 0 {
                return Ok(());
            }
            position -= 1;
            digits[position] += 1;
            if digits[position] < fields[position].1.len() {
                break;
            }
            digits[position] = 0;
        }
    }
}

/// `x' \in S` in an action with `x'` not yet assigned: one witness per
/// value [`next_choices`] offers. `false` when `args` is not that shape.
/// Kept out of [`base`] so its frame, which a long conjunction stacks once
/// per item, does not grow.
#[inline(never)]
fn primed_choice(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    args: &[ExprId],
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    let [left, right] = args else {
        return Ok(false);
    };
    let Some((var, true)) = variable(cx, *left)? else {
        return Ok(false);
    };
    if call.assigned.contains_key(&var) {
        return Ok(false);
    }
    let domain = member_domain(cx, call, *right)?;
    next_choices(cx, &domain, &mut |cx, included, value| {
        let active = cx.manager.and(&call.guard, &included)?;
        // A member of a state-dependent set under a false guard is no
        // successor: TLC never reaches it, and its value may lie outside
        // the layout.
        if cx.manager.is_false(&active) {
            return Ok(());
        }
        emit(cx, active, &extended(call.assigned, var, value))
    })?;
    Ok(true)
}

/// The values `x' \in domain` offers in an action: one witness per member,
/// as TLC's `getNextStates` enumerates the set with the loop its
/// `getInitStates` uses for `x \in S`, so the rules of [`initial_choices`]
/// apply. Not a dialect hook: a dialect's `Init` enumeration is not assumed
/// to hold for actions.
///
/// # Errors
///
/// The refusals `Next choice over a non-atomic set` and `Next membership may
/// enumerate duplicate witnesses in a lazy set`, a refusal of members of
/// kinds TLC cannot compare, or `emit`'s error.
fn next_choices(cx: &mut Cx<'_>, domain: &Value, emit: &mut EmitChoice<'_>) -> Result<(), Error> {
    let Value::Members(members) = domain else {
        return Err(Error::refusal("Next choice over a non-atomic set"));
    };
    require(
        members.enumeration != Enumeration::Unproved,
        "Next membership may enumerate duplicate witnesses in a lazy set",
    )?;
    ops::comparable([members.items.keys()])?;
    for (key, included) in members.items.iter() {
        let value = ops::atom(cx, key)?;
        emit(cx, included.clone(), value)?;
    }
    Ok(())
}

/// The witnesses of a disjunct, each of which must assign a variable.
///
/// Pure Boolean choices can be evaluated once or enumerated as several
/// witnesses depending on binding order and operator level, so only
/// alternatives that bind a state variable are admitted.
///
/// # Errors
///
/// The refusal `choice without assignment in action guard`, the walk's
/// refusals, or `emit`'s error.
pub fn action_alternatives(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let before = call.assigned.len();
    let plain = Call {
        action_conjunct: false,
        ..call.clone()
    };
    dialect::branches(cx, &plain, &mut |cx, active, values| {
        require(
            values.len() > before,
            "choice without assignment in action guard",
        )?;
        emit(cx, active, values)
    })
}
