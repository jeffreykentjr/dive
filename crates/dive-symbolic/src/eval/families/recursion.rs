//! Recursive function definitions: `f[x \in S] == e` where `e` names `f`.
//!
//! `f` is bound to its definition and read where it is applied, as TLC does.
//! `f[a]` checks that `a` is in the domain, then reads the body with `x`
//! bound to `a`. An argument nobody applies `f` to is never read, so a body
//! that is undefined there does no harm.
//!
//! The recursion ends as that of a `RECURSIVE` operator does
//! ([`Env::unrolling`]): a branch no legal state of the context takes is not
//! read. One that nothing shows to end reaches the depth limit and is
//! refused by name; it is never cut short.
//!
//! A `LET` function whose domain depends on the state is read the same way
//! ([`Lazy::by_argument`]), as `ps` in `LET ps == [x \in S |-> f[S \ {x}]] IN
//! UNION {ps[x] : x \in S}`.
//!
//! A function used as a value, compared or assigned, is built at every
//! member of its domain.

use std::collections::HashSet;
use std::rc::Rc;

use dive_ir::{Bound, BuiltinOp, DefId, DefScope, Effects, Expr, ExprId, OpRef, Slot, StdOp};

use crate::bdd::Bdd;
use crate::branches::{legal_codes, legal_steps};
use crate::error::Error;
use crate::eval::comprehension::Checkpoint;
use crate::eval::{self, core, records};
use crate::model::{Assigned, CallKey, Cx, Env, FunctionCall, Lazy, Unrolling};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Value};

/// The most calls of one function kept for reuse. Later ones are read again.
const CALLS: usize = 1 << 16;

/// The body of a recursive function at one argument.
pub(crate) struct Entered {
    /// The body.
    pub body: ExprId,
    /// Its scope: the function's own, with the argument and the function.
    pub env: Env,
    /// Where the argument is in the domain. The other states of the context
    /// have been recorded or refused.
    pub present: Bdd,
}

/// The function `expr` names in `env` when its definition is recursive,
/// not read yet. Follows a definition or a configured replacement that only
/// names another.
///
/// # Errors
///
/// A refusal inside `e'` of a function bound outside it, and those of
/// [`core::call`].
pub(crate) fn named(cx: &mut Cx<'_>, expr: ExprId, env: &Env) -> Result<Option<Rc<Lazy>>, Error> {
    let ir = cx.ir;
    let mut definition = match (ir.walked(expr), &eval::node(ir, expr)?.expr) {
        (Some(def), _) => def,
        (None, Expr::Def(def)) => *def,
        (None, Expr::Local(local)) => {
            let Some(frame) = env.frame(local.up) else {
                return Ok(None);
            };
            let Some(function) = frame.deferred(local.slot, cx.model.query).filter(|lazy| {
                lazy.by_argument || matches!(ir.expr(lazy.body), Expr::RecFcn { .. })
            }) else {
                return Ok(None);
            };
            core::read_stale(cx, frame.is_stale(local.slot))?;
            return Ok(Some(function));
        }
        _ => return Ok(None),
    };
    // Definitions cannot name each other in a circle, but a configuration
    // can make them.
    let mut seen = std::collections::HashSet::<DefId>::new();
    while seen.insert(definition) {
        let found = ir.def(definition);
        if found.scope != DefScope::TopLevel
            || !found.params.is_empty()
            || found.source.is_some()
            || found.std.is_some()
            || found.recursive
            || cx.model.overrides.contains_key(&definition)
        {
            return Ok(None);
        }
        match ir.expr(found.body) {
            Expr::Def(next) => definition = *next,
            Expr::RecFcn { .. } => {
                let (body, frame) = core::call(cx, definition, &[], env, &Assigned::default())?;
                return Ok(Some(Rc::new(Lazy::new(body, frame))));
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}

/// What a `LET` name or an operator argument defined as `expr` is bound to
/// when that is a recursive function: the definition, not its value.
///
/// # Errors
///
/// Those of [`named`].
pub(crate) fn binding(cx: &mut Cx<'_>, expr: ExprId, env: &Env) -> Result<Option<Rc<Lazy>>, Error> {
    if matches!(eval::node(cx.ir, expr)?.expr, Expr::RecFcn { .. }) {
        return Ok(Some(Rc::new(Lazy::new(expr, env.clone()))));
    }
    named(cx, expr, env)
}

/// The name a function was defined with.
pub(crate) fn name(cx: &Cx<'_>, function: ExprId) -> String {
    cx.ir
        .defs()
        .iter()
        .find(|def| def.body == function)
        .map_or_else(|| "without a name".to_owned(), |def| def.name.clone())
}

/// The slot a recursive function names itself by, the bounds and the body.
type Definition<'a> = (Option<Slot>, &'a [Bound], ExprId);

/// The parts of the definition `function`.
fn definition<'a>(cx: &Cx<'a>, function: ExprId) -> Result<Definition<'a>, Error> {
    match &eval::node(cx.ir, function)?.expr {
        Expr::RecFcn { name, bounds, body } => Ok((Some(*name), bounds, *body)),
        Expr::FcnCons { bounds, body } => Ok((None, bounds, *body)),
        _ => Err(Error::Bug("a function without a body".to_owned())),
    }
}

/// The scope the body of `function` is read in, before its argument is
/// bound: the scope of the definition with the function itself.
fn scope(cx: &Cx<'_>, function: &Rc<Lazy>, name: Option<Slot>) -> Env {
    let mut scope = function.env.clone();
    let Some(name) = name else {
        return scope;
    };
    scope.mark_stale(name, core::stale(cx, function.body, cx.model.stale_reads));
    scope.bind_shared(name, Rc::clone(function));
    scope.unrolling = Some(Unrolling::Function(function.body));
    scope
}

/// The `count` components of `value`, the argument of a function of several
/// variables or of a tuple pattern.
fn components(
    cx: &mut Cx<'_>,
    function: ExprId,
    value: &Value,
    count: usize,
) -> Result<Vec<Value>, Error> {
    let positions = (1..=i64::try_from(count).unwrap_or(i64::MAX)).map(Key::Int);
    let fits = match value {
        Value::Function(tuple) => {
            tuple.0.keys().len() == count
                && positions.clone().all(|key| tuple.0.get(&key).is_some())
        }
        Value::Atom(tuples) => tuples.0.iter().all(|(key, when)| {
            key.is_padding()
                || cx.manager.is_false(when)
                || matches!(key, Key::Tuple(items) if items.len() == count)
        }),
        Value::Sequence(tuple) => {
            tuple.slots.len() == count
                && positions.clone().next_back().is_some_and(|length| {
                    tuple
                        .len
                        .0
                        .iter()
                        .all(|(key, when)| *key == length || cx.manager.is_false(when))
                })
        }
        _ => false,
    };
    if !fits {
        return Err(Error::refusal(format!(
            "function {} applied to a value that is not a tuple of {count}",
            name(cx, function)
        )));
    }
    if let Value::Sequence(tuple) = value {
        return Ok(tuple.slots.clone());
    }
    positions
        .map(|key| match value {
            Value::Function(tuple) => tuple
                .0
                .get(&key)
                .cloned()
                .ok_or_else(|| Error::Bug("a tuple lost a component".to_owned())),
            Value::Atom(tuples) => records::component(cx, tuples, &key),
            _ => Err(Error::Bug("a tuple changed its kind".to_owned())),
        })
        .collect()
}

/// The body of `function` at `argument`, already evaluated. An argument
/// outside the domain is a partial operator, as for any other function. In a
/// context no state satisfies, nothing is read or bound.
///
/// # Errors
///
/// A refusal of a body that prints, draws at random or reads what the
/// checker changes, of an argument of another shape than the domain's
/// members, and those of the domain.
pub(crate) fn enter(
    cx: &mut Cx<'_>,
    function: &Rc<Lazy>,
    argument: &Value,
    assigned: &Assigned,
) -> Result<Entered, Error> {
    let (own, bounds, body) = definition(cx, function.body)?;
    // As in `queue' = Tail(queue)` where no state has an entry: the argument
    // has no value either.
    let anywhere = cx.manager.constant(true);
    if nowhere(cx, &anywhere)? {
        return Ok(Entered {
            body,
            env: scope(cx, function, own),
            present: cx.manager.constant(false),
        });
    }
    fixed(cx, function.body)?;
    let arity = bounds
        .iter()
        .map(|bound| if bound.tuple { 1 } else { bound.vars.len() })
        .sum();
    let mut arguments = if arity == 1 {
        vec![argument.clone()]
    } else {
        components(cx, function.body, argument, arity)?
    }
    .into_iter();
    let mut env = scope(cx, function, own);
    let mut present = cx.manager.constant(true);
    for bound in bounds {
        let domain = bound
            .domain
            .ok_or_else(|| Error::refusal("unbounded binder"))?;
        let taken = if bound.tuple { 1 } else { bound.vars.len() };
        for index in 0..taken {
            let value = arguments
                .next()
                .ok_or_else(|| Error::Bug("a function lost an argument".to_owned()))?;
            let inside = member(cx, function, &value, domain, assigned)?;
            present = cx.manager.and(&present, &inside)?;
            let parts = if bound.tuple {
                let parts = components(cx, function.body, &value, bound.vars.len())?;
                bound.vars.iter().copied().zip(parts).collect()
            } else {
                vec![(bound.vars[index], value)]
            };
            for (slot, part) in parts {
                env.mark_stale(slot, false);
                env.locals.insert(slot, part);
            }
        }
    }
    // A spare layout code is no value, and no search reaches it.
    let legal = legal_codes(cx)?;
    let outside = cx.manager.not(&present)?;
    let outside = cx.manager.and(&outside, &legal)?;
    ops::partial(cx, &outside, "index outside finite function domain")?;
    Ok(Entered { body, env, present })
}

/// Refuses a body that prints, draws at random or reads what the checker
/// changes while it runs: one reading could not stand for another.
fn fixed(cx: &Cx<'_>, function: ExprId) -> Result<(), Error> {
    let volatile = Effects::IMPURE
        .union(Effects::LIVE_TLCGET)
        .union(Effects::READS_LEVEL);
    if cx.ir.node(function).effects.intersects(volatile) {
        return Err(Error::refusal(format!(
            "function {} whose value is not fixed by its argument and the state",
            name(cx, function)
        )));
    }
    Ok(())
}

/// Where `value` is in `domain`, which may be infinite: `Nat`, `Int` and the
/// sets built from them are tested at the value and never enumerated.
fn member(
    cx: &mut Cx<'_>,
    function: &Rc<Lazy>,
    value: &Value,
    domain: ExprId,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let env = &function.env;
    let by_point = core::by_member(cx, domain, Some(env))?;
    cx.nested(|cx| {
        if by_point {
            core::pointwise_membership(cx, value, domain, env, assigned)
        } else {
            core::member(cx, value, domain, env, assigned)
        }
    })
}

/// `function[argument]`, with `argument` evaluated. One reading serves every
/// application to the same argument under the same conditions, also one that
/// was refused.
///
/// # Errors
///
/// The refusals of [`enter`] and of the body, and that of a recursion that
/// reaches the depth limit.
pub(crate) fn apply(
    cx: &mut Cx<'_>,
    function: &Rc<Lazy>,
    argument: &Value,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let key = CallKey {
        reading: core::reading_key(cx),
        query: cx.model.query,
        enumerating: cx.model.enumerating,
        reading_ahead: cx.model.reading_ahead,
    };
    let initial = (cx.model.init_query || cx.model.moved).then(|| cx.model.state.clone());
    let earlier = function.calls.borrow().get(&key).and_then(|calls| {
        calls
            .iter()
            .find(|call| {
                call.argument == *argument && call.assigned == *assigned && call.initial == initial
            })
            .cloned()
    });
    if let Some(call) = earlier {
        // A name bound to this value is as stale as one bound to the first.
        core::read_stale(cx, call.stale)?;
        core::rejoin(cx, &call.recorded)?;
        if call.met && call.recorded.is_empty() {
            cx.model.partials_met += 1;
        }
        return call.value.map_err(Error::Refusal);
    }
    let (before, met) = (cx.model.stale_reads, cx.model.partials_met);
    cx.model.partial_logs.push(OrderedMap::new());
    let value = unrolled(cx, function, argument, assigned);
    let recorded = core::recorded(cx);
    // A refusal is kept as a value is: a caller that drops it and reads the
    // same call again would otherwise read the whole recursion below it.
    let kept = match &value {
        Ok(value) => Some(Ok(value.clone())),
        Err(error) if core::too_deep(error) => None,
        Err(Error::Refusal(reason)) => Some(Err(reason.clone())),
        Err(_) => None,
    };
    if let Some(kept) = kept
        && function.readings.get() < CALLS
    {
        function.readings.set(function.readings.get() + 1);
        function
            .calls
            .borrow_mut()
            .entry(key)
            .or_default()
            .push(FunctionCall {
                argument: argument.clone(),
                stale: cx.model.stale_reads != before,
                assigned: assigned.clone(),
                initial,
                value: kept,
                recorded,
                met: cx.model.partials_met != met,
            });
    }
    value
}

/// `function[argument]`, read.
fn unrolled(
    cx: &mut Cx<'_>,
    function: &Rc<Lazy>,
    argument: &Value,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let entered = enter(cx, function, argument, assigned)?;
    let Entered { body, env, present } = &entered;
    let value = if cx.manager.is_true(present) {
        eval::eval(cx, *body, env, assigned)
    } else if nowhere(cx, present)? {
        shown(cx, *body)?.value(cx, false)
    } else {
        ops::narrowed(cx, present, |cx| eval::eval(cx, *body, env, assigned))
    };
    core::named_recursion(cx, env, value)
}

/// Reads a call of the `RECURSIVE` operator `def` with `reading`, unless it is
/// in a context no legal state satisfies, nor a legal step inside `e'`. TLC
/// reads no body there, so any value of the body's kind will do. An argument
/// may have no value there, or fail to give one, as `Tail(<<>>)`, and then no
/// comparison with it would end the recursion.
///
/// Where every arm is a Boolean by its form, or every arm a scalar, the call
/// has such a value at once. Else the call is read all the same: a lookup that
/// returns a record or `FALSE` has arms of two kinds, and only the reading
/// tells which of them its use expects. When that is refused, its value is one
/// of a kind that an arm shows, and else one with no scalar alternatives. Only
/// the outermost of the nested calls is given a value after a refusal, so that
/// none descends twice.
///
/// # Errors
///
/// A stop, and those of `reading` in any other context.
pub(crate) fn called(
    cx: &mut Cx<'_>,
    def: DefId,
    reading: impl FnOnce(&mut Cx<'_>) -> Result<Value, Error>,
) -> Result<Value, Error> {
    let definition = cx.ir.def(def);
    if !definition.recursive || !unread(cx)? {
        return reading(cx);
    }
    let shown = shown(cx, definition.body)?;
    if shown.alike() {
        return shown.value(cx, false);
    }
    if cx.model.reading_unread {
        return reading(cx);
    }
    let before = Checkpoint::new(cx);
    cx.model.reading_unread = true;
    let value = reading(cx);
    cx.model.reading_unread = false;
    if !matches!(value, Err(Error::Refusal(_))) {
        return value;
    }
    before.rewind(cx);
    shown.value(cx, true)
}

/// Whether no legal state satisfies the context, nor a legal step inside `e'`.
fn unread(cx: &mut Cx<'_>) -> Result<bool, Error> {
    let Some(context) = cx.context.clone() else {
        return Ok(false);
    };
    let legal = legal_codes(cx)?;
    let mut live = cx.manager.and(&context, &legal)?;
    if cx.model.priming && !cx.manager.is_false(&live) {
        let steps = legal_steps(cx)?;
        live = cx.manager.and(&live, &steps)?;
    }
    Ok(cx.manager.is_false(&live))
}

/// What an arm of a body shows of its kind by its form.
#[derive(Clone, Copy)]
enum Kind {
    Boolean,
    Scalar,
    /// `{}` or `<<>>`.
    Empty(ExprId),
    /// An expression that builds a set.
    Set,
    Hidden,
}

/// The kinds of the arms of a body.
struct Shown(Vec<Kind>);

impl Shown {
    /// Whether all arms are Booleans, or all are scalars.
    fn alike(&self) -> bool {
        let Self(kinds) = self;
        !kinds.is_empty()
            && (kinds.iter().all(|kind| matches!(kind, Kind::Boolean))
                || kinds.iter().all(|kind| matches!(kind, Kind::Scalar)))
    }

    /// A value of one of the kinds, for where TLC reads none. A set with
    /// members has members of some kind too, so that an arm that builds one
    /// gives the empty set only with `sets`.
    fn value(&self, cx: &mut Cx<'_>, sets: bool) -> Result<Value, Error> {
        let Self(kinds) = self;
        let (env, assigned) = (Env::default(), Assigned::default());
        if kinds.iter().any(|kind| matches!(kind, Kind::Boolean)) {
            return core::boolean(cx, false);
        }
        if kinds.iter().any(|kind| matches!(kind, Kind::Scalar)) {
            return Ok(Atom::default().into());
        }
        let empty = kinds.iter().find_map(|kind| match kind {
            Kind::Empty(expr) => Some(*expr),
            _ => None,
        });
        if let Some(expr) = empty {
            return eval::eval(cx, expr, &env, &assigned);
        }
        if sets && kinds.iter().any(|kind| matches!(kind, Kind::Set)) {
            return core::set_enum(cx, &[], &env, &assigned);
        }
        Ok(Atom::default().into())
    }
}

/// The kinds of the arms of `body`, and of the operators that an arm calls.
fn shown(cx: &Cx<'_>, body: ExprId) -> Result<Shown, Error> {
    let mut left = vec![body];
    let mut kinds = Vec::new();
    let mut entered = HashSet::<DefId>::new();
    while let Some(expr) = left.pop() {
        match &eval::node(cx.ir, expr)?.expr {
            Expr::Bool(_)
            | Expr::Junction { .. }
            | Expr::Not(_)
            | Expr::Implies(..)
            | Expr::Equiv(..)
            | Expr::Quant { .. }
            | Expr::Builtin {
                op:
                    BuiltinOp::Eq
                    | BuiltinOp::Neq
                    | BuiltinOp::In
                    | BuiltinOp::NotIn
                    | BuiltinOp::Subseteq,
                ..
            }
            | Expr::Apply {
                callee:
                    OpRef::Std(
                        StdOp::NaturalsLt
                        | StdOp::NaturalsLeq
                        | StdOp::NaturalsGt
                        | StdOp::NaturalsGeq
                        | StdOp::IntegersLt
                        | StdOp::IntegersLeq
                        | StdOp::IntegersGt
                        | StdOp::IntegersGeq,
                    ),
                ..
            } => kinds.push(Kind::Boolean),
            Expr::Num(_)
            | Expr::Str(_)
            | Expr::Apply {
                callee:
                    OpRef::Std(
                        StdOp::NaturalsPlus
                        | StdOp::NaturalsMinus
                        | StdOp::NaturalsTimes
                        | StdOp::NaturalsDiv
                        | StdOp::NaturalsMod
                        | StdOp::IntegersPlus
                        | StdOp::IntegersMinus
                        | StdOp::IntegersNeg
                        | StdOp::IntegersTimes
                        | StdOp::IntegersDiv
                        | StdOp::IntegersMod
                        | StdOp::SequencesLen
                        | StdOp::FiniteSetsCardinality,
                    ),
                ..
            } => kinds.push(Kind::Scalar),
            Expr::SetEnum(items) | Expr::Tuple(items) if items.is_empty() => {
                kinds.push(Kind::Empty(expr));
            }
            Expr::SetEnum(_)
            | Expr::SetFilter { .. }
            | Expr::SetMap { .. }
            | Expr::Builtin {
                op:
                    BuiltinOp::Cup
                    | BuiltinOp::Cap
                    | BuiltinOp::SetMinus
                    | BuiltinOp::BigUnion
                    | BuiltinOp::PowerSet,
                ..
            }
            | Expr::Apply {
                callee: OpRef::Std(StdOp::NaturalsDotDot | StdOp::IntegersDotDot),
                ..
            } => kinds.push(Kind::Set),
            // A configured value replaces the definition.
            Expr::Apply {
                callee: OpRef::Def(def),
                ..
            }
            | Expr::Def(def)
                if !cx.model.overrides.contains_key(def) =>
            {
                // The arms of an operator entered before are counted.
                if entered.insert(*def) {
                    left.push(cx.ir.def(*def).body);
                }
            }
            Expr::If { then, other, .. } => left.extend([*then, *other]),
            Expr::Case { arms, other } => {
                left.extend(arms.iter().map(|arm| arm.value).chain(*other));
            }
            Expr::Let { body, .. } | Expr::Label { body, .. } => left.push(*body),
            _ => kinds.push(Kind::Hidden),
        }
    }
    Ok(Shown(kinds))
}

/// Whether `condition` holds in no legal state of the context.
fn nowhere(cx: &mut Cx<'_>, condition: &Bdd) -> Result<bool, Error> {
    let legal = legal_codes(cx)?;
    let mut live = cx.manager.and(condition, &legal)?;
    if let Some(context) = cx.context.clone() {
        live = cx.manager.and(&live, &context)?;
    }
    Ok(cx.manager.is_false(&live))
}

/// The function defined by `expr` as a value: its body at every member of
/// its domain.
///
/// # Errors
///
/// A refusal of an infinite domain, and those of [`core::fcn_cons`].
pub(crate) fn whole(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let (own, bounds, body) = definition(cx, expr)?;
    for bound in bounds {
        if let Some(domain) = bound.domain
            && core::by_member(cx, domain, Some(env))?
        {
            return Err(Error::refusal(format!(
                "recursive function {} as a value over an infinite domain",
                name(cx, expr)
            )));
        }
    }
    fixed(cx, expr)?;
    let function = Rc::new(Lazy::new(expr, env.clone()));
    let scope = scope(cx, &function, own);
    let value = core::fcn_cons(cx, bounds, body, &scope, assigned);
    core::named_recursion(cx, &scope, value)
}
