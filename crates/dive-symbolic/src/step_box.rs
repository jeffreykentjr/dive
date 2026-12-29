//! Action properties, `PROPERTY [][A]_v`.
//!
//! A step is a state with the successor an action witness assigns it, so the
//! steps that break a property are, for each witness, a set of current
//! states. TLC checks every step it generates, also one to a state already
//! reached or outside a `CONSTRAINT`.

use crate::bdd::Bdd;
use crate::dialect;
use crate::error::{Error, require};
use crate::eval;
use crate::model::{Assigned, Cx, Effect, Env, Parts};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::partition;
use crate::report::Ending;
use crate::search;
use dive_ir::{Expr, ExprId};

/// The steps of one action witness that break one action property.
#[derive(Clone, Debug)]
pub struct Violating {
    /// The property, as its position in the document's `step_properties`.
    pub property: usize,
    /// The current states in which the witness's step breaks it.
    pub guard: Bdd,
    /// The witness's effect.
    pub effect: Effect,
}

/// The steps found to break a property while the witnesses are read, joined
/// by property and effect.
pub type Found = OrderedMap<(usize, Effect), Bdd>;

/// Adds to `found` the steps of the witness `guard`, `assigned`, `effect`
/// that break one of the document's action properties.
///
/// # Errors
///
/// The refusals of reading a property, and a stop.
pub fn read(
    cx: &mut Cx<'_>,
    properties: &[crate::input::NamedExpr],
    env: &Env,
    assigned: &Assigned,
    guard: &Bdd,
    effect: &Effect,
    found: &mut Found,
) -> Result<(), Error> {
    for (index, property) in properties.iter().enumerate() {
        let Expr::StepBox { action, sub } = eval::node(cx.ir, property.expr)?.expr else {
            return Err(Error::refusal("unsupported bound step property"));
        };
        let (action, sub) = (action, sub);
        // Elsewhere the witness assigns values no step has, on which the
        // property may have no value.
        let holds = ops::narrowed(cx, guard, |cx| {
            let value = eval::eval(cx, action, env, assigned)?;
            let taken = dialect::boolean(cx, &value)?;
            let stutters = unchanged(cx, sub, &Env::default(), assigned)?;
            cx.manager.or(&taken, &stutters)
        })?;
        let fails = cx.manager.not(&holds)?;
        let bad = cx.manager.and(guard, &fails)?;
        if cx.manager.is_false(&bad) {
            continue;
        }
        let steps =
            found.get_or_insert_with((index, effect.clone()), || cx.manager.constant(false));
        *steps = cx.manager.or(steps, &bad)?;
    }
    Ok(())
}

/// Whether the step to `assigned` leaves the subscript `sub` unchanged.
///
/// # Errors
///
/// The refusals of reading `sub`, and a stop.
pub fn unchanged(
    cx: &mut Cx<'_>,
    sub: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    cx.nested(|cx| match &eval::node(cx.ir, sub)?.expr {
        Expr::Def(def) => {
            let (body, env) = eval::core::call(cx, *def, &[], env, &Assigned::new())?;
            require(env.locals.is_empty(), "parameterized step subscript")?;
            unchanged(cx, body, &env, assigned)
        }
        Expr::Tuple(terms) => {
            let mut same = cx.manager.constant(true);
            for term in terms {
                let equal = unchanged(cx, *term, env, assigned)?;
                same = cx.manager.and(&same, &equal)?;
            }
            Ok(same)
        }
        _ => {
            let current = eval::eval(cx, sub, env, &Assigned::new())?;
            let next = eval::core::prime(cx, sub, env, assigned)?;
            dialect::same(cx, &current, &next)
        }
    })
}

/// Reads the subscript `sub` in the current state, for its refusals alone: TLC
/// reads it on every step, a stuttering one included, before the action.
/// Each component of a tuple is read by itself, as [`unchanged`] does.
///
/// # Errors
///
/// The subscript's refusals, and a stop.
pub fn read_subscript(cx: &mut Cx<'_>, sub: ExprId, env: &Env) -> Result<(), Error> {
    cx.nested(|cx| match &eval::node(cx.ir, sub)?.expr {
        Expr::Var { .. } => Ok(()),
        Expr::Def(def) => {
            let (body, env) = eval::core::call(cx, *def, &[], env, &Assigned::new())?;
            read_subscript(cx, body, &env)
        }
        Expr::Tuple(terms) => terms
            .iter()
            .try_for_each(|&term| read_subscript(cx, term, env)),
        _ => eval::eval(cx, sub, env, &Assigned::new()).map(|_| ()),
    })
}

/// The first action property, in configured order, that a step from one of
/// `sources` breaks: its ending and the successors those steps reach.
///
/// # Errors
///
/// A stop.
pub fn violation(cx: &mut Cx<'_>, sources: &Bdd) -> Result<Option<(Ending, Bdd)>, Error> {
    violation_at(cx, sources, None)
}

/// Limit the failing steps to a sampled target when one is given.
pub(crate) fn violation_at(
    cx: &mut Cx<'_>,
    sources: &Bdd,
    target: Option<&Bdd>,
) -> Result<Option<(Ending, Bdd)>, Error> {
    if cx.model.step_violations.is_empty() {
        return Ok(None);
    }
    let names: Vec<String> = cx
        .model
        .doc
        .step_properties
        .iter()
        .flatten()
        .map(|property| property.name.clone())
        .collect();
    for (index, name) in names.into_iter().enumerate() {
        let mut reached = cx.manager.constant(false);
        for (guard, parts) in actions(cx, index)? {
            let emitted = search::image(cx, sources, &guard, &parts)?;
            reached = cx.manager.or(&reached, &emitted)?;
        }
        if let Some(target) = target {
            reached = cx.manager.and(&reached, target)?;
        }
        if !cx.manager.is_false(&reached) {
            return Ok(Some((Ending::Property { name }, reached)));
        }
    }
    Ok(None)
}

/// The steps that break the property at position `property`, each as the
/// guard and partitions of an action.
fn actions(cx: &mut Cx<'_>, property: usize) -> Result<Vec<(Bdd, Parts)>, Error> {
    let violating: Vec<Violating> = cx
        .model
        .step_violations
        .iter()
        .filter(|steps| steps.property == property)
        .cloned()
        .collect();
    let single = cx.model.single_partition;
    violating
        .into_iter()
        .map(|steps| {
            let parts = partition::partitions(cx, &steps.effect, single)?;
            Ok((steps.guard, parts))
        })
        .collect()
}

/// The steps that break the property named `name`: the only actions that
/// can be the last step of its counterexample.
///
/// # Errors
///
/// [`Error::Bug`] for a name the document does not have, and a stop.
pub fn last_steps(cx: &mut Cx<'_>, name: &str) -> Result<Vec<(Bdd, Parts)>, Error> {
    // Two instances of one module give their step formulas one name.
    let named: Vec<usize> = cx
        .model
        .doc
        .step_properties
        .iter()
        .flatten()
        .enumerate()
        .filter(|(_, property)| property.name == name)
        .map(|(index, _)| index)
        .collect();
    if named.is_empty() {
        return Err(Error::Bug(format!("no action property named {name}")));
    }
    let mut steps = Vec::new();
    for index in named {
        steps.extend(actions(cx, index)?);
    }
    Ok(steps)
}
