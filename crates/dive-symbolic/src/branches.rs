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
//! | a constant disjunction or bounded existential in `Init` | each enabled alternative until the last variable is bound, then one test |
//! | another disjunction | each arm's, every one of which must assign |
//! | a conjunction | the product of the items', left to right |
//! | `\E` | each binding's body, every witness of which must assign |
//! | `IF` or `CASE` | the first arm's whose condition holds, each under its condition and the earlier ones' negation |
//! | `A \cdot B` | those of `B` from each state `A` leads to |
//! | `UNCHANGED` | one, assigning the current values |
//! | `x \in S` in `Init` | one per member of `S`, or per function of a function set `[D -> T]`; one for all of them where the set is large or nests functions (`unexpanded`) |
//! | `x' \in S` in an action, `x'` not yet assigned | one per member of `S` |
//! | either one where `S` is `{f(y) : y \in T}` and `f(y)` a set that depends on the state | one per `y` in `T` whose set no earlier `y` gives (`image`) |
//! | `x' = e` (`x = e` in `Init`) | one, assigning `e` |
//! | a guard: a test, or a state-level formula TLC follows along one path (`one_path`) | one, guarded by it |
//!
//! A false guard ends a branch before its formula is read; a witness whose
//! guard became false on the last step is still yielded, so the generated
//! count stays TLC's.
//!
//! Ported from `scripts/symbolic/engine.py` (`branches`, `initial_choices`,
//! `action_alternatives`).

mod choice;
mod composition;
mod determined;
mod forms;
mod guard;
mod image;
mod junction;
mod quantifier;
mod unchanged;
mod unexpanded;
pub use choice::initial_choices;
use choice::primed_choice;
use guard::admit_guard;
use guard::guard_builtin;
use guard::one_path;
use guard::plain_guard;
use junction::junction;
pub(crate) use quantifier::counted;
use quantifier::exists;
use quantifier::state_quantifier;
use unchanged::unchanged;
pub(crate) use unexpanded::Unexpanded;
pub(crate) use unexpanded::size as choices;

use std::rc::Rc;

use dive_ir::{Arg, BuiltinOp, Expr, ExprId, JunctionKind, Level, OpRef, QuantKind};

use crate::bdd::{Bdd, Bit, Manager};
use crate::dialect::{self, EmitBranch};
use crate::error::{Error, require};
use crate::eval::{self, comprehension, core};
use crate::model::{Assigned, Cx, Env, Lazy, Legal};
use crate::ops;
use crate::value::Value;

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

/// The state variable `expr` reads and whether it is primed, when it is one.
/// TLC also looks through an argument or `LET` value read where it is used,
/// so that `p = 1` assigns `x` where `p` is `x'`, and `q' = 1` where `q` is
/// `x`. In `Init`, `q = 1` assigns `x` there. A definition without parameters
/// stands for its body in the same way.
fn variable(
    cx: &Cx<'_>,
    mut expr: ExprId,
    call: &Call<'_>,
) -> Result<Option<(dive_ir::VarId, bool)>, Error> {
    let mut through: Option<Rc<Lazy>> = None;
    loop {
        let scope = through.as_ref().map_or(call.env, |lazy| &lazy.env);
        match &eval::node(cx.ir, expr)?.expr {
            Expr::Var { var, primed } if *primed || call.init || through.is_none() => {
                return Ok(Some((*var, *primed)));
            }
            Expr::Local(local) => {
                let Some(lazy) = scope
                    .frame(local.up)
                    .and_then(|frame| frame.deferred(local.slot, cx.model.query))
                else {
                    return Ok(None);
                };
                expr = lazy.body;
                through = Some(lazy);
            }
            Expr::Prime(operand) => {
                return Ok(named_variable(cx, *operand, scope)?.map(|var| (var, true)));
            }
            Expr::Def(def) => return Ok(defined_variable(cx, *def)),
            _ => return Ok(None),
        }
    }
}

/// The state variable that `expr` names, itself or through the operator
/// arguments, `LET` values and definitions without parameters that stand for
/// it, when it names one. TLC looks through each of these.
pub(crate) fn named_variable(
    cx: &Cx<'_>,
    mut expr: ExprId,
    env: &Env,
) -> Result<Option<dive_ir::VarId>, Error> {
    let mut through: Option<Rc<Lazy>> = None;
    loop {
        let scope = through.as_ref().map_or(env, |lazy| &lazy.env);
        match &eval::node(cx.ir, expr)?.expr {
            Expr::Var { var, primed: false } => return Ok(Some(*var)),
            Expr::Local(local) => {
                let Some(lazy) = scope
                    .frame(local.up)
                    .and_then(|frame| frame.expression(local.slot))
                else {
                    return Ok(None);
                };
                expr = lazy.body;
                through = Some(lazy);
            }
            Expr::Def(def) => {
                return Ok(match defined_variable(cx, *def) {
                    Some((var, false)) => Some(var),
                    _ => None,
                });
            }
            _ => return Ok(None),
        }
    }
}

/// The state variable that the definition `def` stands for, directly or
/// through further definitions, and whether it is primed: `x` for `Field ==
/// x`, `x'` for `Later == x'` and `Later == Field'`. A replaced definition
/// stands for its value.
pub(crate) fn defined_variable(
    cx: &Cx<'_>,
    mut def: dive_ir::DefId,
) -> Option<(dive_ir::VarId, bool)> {
    let mut primed = false;
    // A definition cannot name itself without RECURSIVE, so the count only
    // bounds a chain that a configured replacement closes.
    for _ in 0..64 {
        let found = cx.ir.defs().get(def.index())?;
        if cx.model.overrides.contains_key(&def)
            || found.std.is_some()
            || found.recursive
            || !found.params.is_empty()
        {
            return None;
        }
        let mut body = &cx.ir.nodes().get(found.body.index())?.expr;
        if let Expr::Prime(operand) = body
            && !primed
        {
            primed = true;
            body = &cx.ir.nodes().get(operand.index())?.expr;
        }
        match body {
            Expr::Var { var, primed: false } => return Some((*var, primed)),
            Expr::Var { var, primed: true } if !primed => return Some((*var, true)),
            Expr::Def(next) => def = *next,
            _ => return None,
        }
    }
    None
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
/// move its refusals ahead of the earlier witnesses'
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
/// <name>` (a projected integer counter), `choice without assignment in action guard`, `unsupported action
/// guard: overlapping boolean alternatives`, `CASE with no conditions
/// true`), the evaluator's refusals, a
/// stop, or `emit`'s error.
#[allow(
    clippy::too_many_lines,
    reason = "one arm per formula, in the order of the Python generator"
)]
pub fn base(cx: &mut Cx<'_>, call: &Call<'_>, emit: &mut EmitBranch<'_>) -> Result<(), Error> {
    if cx.manager.is_false(&call.guard) || recursion_ended(cx, call)? {
        return Ok(());
    }
    let ir = cx.ir;
    let node = eval::node(ir, call.expr)?;
    let assigned = call.assigned;
    let guard = &call.guard;
    // A pending state predicate after the last assignment is one test.
    // Resolve the whole predicate as a value, even if an operator or a
    // configuration replacement would expose a branching body.
    if !call.init
        && call.action_conjunct
        && assigned.len() == cx.model.names.len()
        && matches!(node.level, Level::Constant | Level::State)
    {
        return yield_guard(cx, call, emit);
    }
    // So is one that reads the next state: TLC evaluates the conjuncts that
    // are left, whatever their form. Only the forms that would branch are
    // read here; the others are one witness in the walk below.
    let complete = call.action_conjunct && assigned.len() == cx.model.names.len();
    if !call.init
        && complete
        && cx.model.query == 0
        && matches!(
            node.expr,
            Expr::Junction {
                kind: JunctionKind::Or,
                ..
            } | Expr::Quant {
                kind: QuantKind::Forall | QuantKind::Exists,
                ..
            }
        )
    {
        return yield_guard(cx, call, emit);
    }
    // A configuration replacement supplies its definition to the walk in
    // both Init and Next. Once the state is complete it is just one test.
    if let Some(def) = ir.walked(call.expr)
        && (call.init || call.action_conjunct)
        && assigned.len() < cx.model.names.len()
    {
        let (body, frame) = called(cx, call, def, &[])?;
        return recurse(cx, call, body, &frame, call.action_conjunct, emit);
    }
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
        Expr::Apply { callee, .. }
            if matches!(callee, OpRef::Std(_)) || call.env.comparison(callee).is_some() =>
        {
            return yield_guard(cx, call, emit);
        }
        // TLC evaluates a constant-level module definition without
        // arguments once, before the search (`processConstantDefns`), and
        // reads its value wherever it stands: one test, one witness, however
        // many of its disjuncts hold. A `LET` definition is walked.
        // One that names a state variable, as in an unused `LET` value, is
        // not evaluated before the search, and is walked.
        Expr::Def(def) if node.level == Level::Constant && !names_state(ir, *def) => {
            return yield_guard(cx, call, emit);
        }
        Expr::Def(def) if !cx.model.overrides.contains_key(def) => {
            let (body, frame) = called(cx, call, *def, &[])?;
            return recurse(cx, call, body, &frame, call.action_conjunct, emit);
        }
        // A lazy `LET` value stands where its use does, as an operator body
        // does: TLC walks its definition there.
        Expr::Local(local)
            if call
                .env
                .frame(local.up)
                .is_some_and(|frame| frame.deferred(local.slot, cx.model.query).is_some()) =>
        {
            let Some(lazy) = call
                .env
                .frame(local.up)
                .and_then(|frame| frame.deferred(local.slot, cx.model.query))
            else {
                return Err(Error::Bug("a lazy LET value vanished".to_owned()));
            };
            return recurse(cx, call, lazy.body, &lazy.env, call.action_conjunct, emit);
        }
        Expr::Apply { callee, args } => {
            let args: &[Arg] = args;
            let (body, frame) = applied(cx, call, callee, args)?;
            let walked = recurse(cx, call, body, &frame, call.action_conjunct, emit);
            return core::named_recursion(cx, &frame, walked);
        }
        Expr::Junction { kind, items, .. } => {
            return junction(cx, call, node.level, *kind, items, emit);
        }
        // `lab :: e` is `e`, in action position too, and so is `Op!1`.
        Expr::Label { body, .. } | Expr::Selected(body) => {
            return recurse(cx, call, *body, call.env, call.action_conjunct, emit);
        }
        // `CHOOSE` names a value, not a choice of successors: TLC evaluates
        // it and tests the one Boolean.
        Expr::Quant {
            kind: QuantKind::Choose,
            ..
        } if !call.init => {
            let value = evaluated(cx, call, call.expr)?;
            let holds = dialect::boolean(cx, &value)?;
            let active = cx.manager.and(&call.guard, &holds)?;
            return emit(cx, active, call.assigned);
        }
        // Out of line, so that this recursive walk keeps a small frame.
        // TLC walks a constant-level quantifier as it walks one over the
        // state.
        Expr::Quant { kind, bounds, body }
            if !call.init && matches!(node.level, Level::Constant | Level::State) =>
        {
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
                && let Some((var, false)) = variable(cx, *left, call)?
                && !assigned.contains_key(&var)
            {
                if image::choose(cx, call, var, *right, emit)? {
                    return Ok(());
                }
                let domain = member_domain(cx, call, *right)?;
                if unexpanded::choose(cx, call, var, &domain, emit)? {
                    return Ok(());
                }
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
                && let Some((var, primed)) = variable(cx, *left, call)?
                && primed != call.init
            {
                // A variable assigned on this branch makes the equality a
                // test of its value, as TLC reads it.
                if assigned.contains_key(&var) {
                    cx.model.repeated_init |= call.init;
                    return yield_guard(cx, call, emit);
                }
                // The path condition of this assignment: the conjuncts to
                // its left, the enclosing IF and CASE arms and `\E`
                // bindings, never a sibling disjunct.
                let outer = cx.model.choose_guard.replace(guard.clone());
                let value = evaluated(cx, call, *right);
                cx.model.choose_guard = outer;
                return emit(cx, guard.clone(), &extended(assigned, var, value?));
            }
        }
        other => {
            if forms::walk(cx, call, other, emit)? {
                return Ok(());
            }
        }
    }
    // What this refuses could count several witnesses, which `ENABLED` does
    // not count. Once every variable has a value, TLC reads the rest as one
    // test, and so does this.
    let complete = if call.init {
        assigned.len() == cx.model.names.len()
            && matches!(node.level, Level::Constant | Level::State)
    } else {
        complete
    };
    if cx.model.query == 0 && !complete {
        admit_guard(ir, node)?;
    }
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
    let fields = coded_fields(cx);
    if let Some(known) = &cx.model.legal
        && known.fields == fields
    {
        return Ok(known.states.clone());
    }
    let states = legal(cx, Manager::current)?;
    cx.model.legal = Some(Legal {
        fields,
        states: states.clone(),
        steps: None,
    });
    Ok(states)
}

/// The steps between two states of [`legal_codes`].
pub(crate) fn legal_steps(cx: &mut Cx<'_>) -> Result<Bdd, Error> {
    let before = legal_codes(cx)?;
    if let Some(steps) = cx
        .model
        .legal
        .as_ref()
        .and_then(|known| known.steps.clone())
    {
        return Ok(steps);
    }
    let after = legal(cx, Manager::next)?;
    let steps = cx.manager.and(&before, &after)?;
    if let Some(known) = &mut cx.model.legal {
        known.steps = Some(steps.clone());
    }
    Ok(steps)
}

/// What [`legal_codes`] depends on: the bits of each field of the layout that
/// holds scalars, with the number of its codes that stand for one.
fn coded_fields(cx: &Cx<'_>) -> Vec<(Vec<Bit>, usize)> {
    let leaves = cx.model.layout.values();
    leaves
        .filter_map(|leaf| {
            let choices = leaf.choices.as_ref()?;
            let used = choices.iter().filter(|key| !key.is_padding()).count();
            Some((leaf.bits.clone(), used))
        })
        .collect()
}

/// Whether one of `read` depends on a bit of the successor.
pub(crate) fn reads_next(cx: &Cx<'_>, read: &[&Bdd]) -> Result<bool, Error> {
    for function in read {
        let bits = cx.manager.support(function)?;
        if bits.into_iter().any(|var| Bit::of(var).1) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn legal(cx: &mut Cx<'_>, side: fn(&mut Manager, Bit) -> Result<Bdd, Error>) -> Result<Bdd, Error> {
    let mut terms = Vec::new();
    let leaves: Vec<_> = cx
        .model
        .layout
        .values()
        .filter_map(|leaf| Some((leaf.bits.clone(), leaf.choices.clone()?)))
        .collect();
    for (bits, choices) in leaves {
        let literals = bits
            .iter()
            .map(|&bit| side(cx.manager, bit))
            .collect::<Result<Vec<_>, _>>()?;
        for (code, key) in choices.iter().enumerate() {
            if key.is_padding() {
                let code = u64::try_from(code)
                    .map_err(|_| Error::Bug("a layout code beyond 2^64".to_owned()))?;
                let spare = cx.manager.encoding(&literals, code)?;
                terms.push(cx.manager.not(&spare)?);
            }
        }
    }
    cx.manager.conjunction(&terms)
}

/// Whether a recursive action has unrolled past every state a search can
/// reach. The guard can still hold at a padding code, where no comparison
/// with a value does, so the base case would never be met.
#[inline(never)]
fn recursion_ended(cx: &mut Cx<'_>, call: &Call<'_>) -> Result<bool, Error> {
    if call.env.unrolling.is_none() {
        return Ok(false);
    }
    let legal = legal_codes(cx)?;
    let left = cx.manager.and(&call.guard, &legal)?;
    Ok(cx.manager.is_false(&left))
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
    // A recursive action ends where no state takes the arm.
    if (call.env.unrolling.is_some() && cx.manager.is_false(&guard))
        || false_arm(cx, call, formula)?
    {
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

/// Whether the body of `def` names a state variable, itself or through the
/// definitions and `LET` values it names.
pub(crate) fn names_state(ir: &dive_ir::Ir, def: dive_ir::DefId) -> bool {
    let mut seen = std::collections::HashSet::from([def]);
    let mut pending = vec![ir.def(def).body];
    while let Some(expr) = pending.pop() {
        let node = ir.expr(expr);
        let mut defs = Vec::new();
        match node {
            Expr::Var { .. } => return true,
            Expr::Def(d) => defs.push(*d),
            Expr::Let { defs: local, .. } => defs.extend(local.iter().copied()),
            _ => {}
        }
        // The binder's level calculation follows the callee but skips
        // operator arguments. Even a callee that applies one may produce
        // a start-up value by short-circuiting before a state read.
        let refs = match node {
            Expr::Apply { callee, .. } => vec![callee],
            _ => node.op_refs(),
        };
        for op in refs {
            if let OpRef::Def(d) = op {
                defs.push(*d);
            }
        }
        for d in defs {
            let own = ir.def(d);
            if own.std.is_none() && seen.insert(d) {
                pending.push(own.body);
            }
        }
        node.for_each_child(|child| pending.push(child));
    }
    false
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

/// One witness that assigns nothing, guarded by the formula's value.
///
/// # Errors
///
/// The evaluator's refusals, a stop, or `emit`'s error.
pub(crate) fn yield_guard(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    // Once the branch has assigned every variable, a pending guard is a value.
    // In particular, TRUE \/ e no longer reaches a partial second arm.
    let value =
        if (call.init || call.action_conjunct) && call.assigned.len() == cx.model.names.len() {
            evaluated(cx, call, call.expr)?
        } else {
            formula(cx, call)?
        };
    let holds = dialect::boolean(cx, &value)?;
    let active = cx.manager.and(&call.guard, &holds)?;
    emit(cx, active, call.assigned)
}

/// The witnesses of a disjunct, each of which must assign a variable.
///
/// Pure Boolean choices can be evaluated once or enumerated as several
/// witnesses depending on binding order and operator level, so only
/// alternatives that bind a state variable are admitted. `ENABLED` joins its
/// witnesses and counts none, so there any alternative is.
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
            values.len() > before || cx.model.query > 0,
            "choice without assignment in action guard",
        )?;
        emit(cx, active, values)
    })
}
