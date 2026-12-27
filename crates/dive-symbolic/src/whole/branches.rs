//! Witness enumeration over whole values.
//!
//! [`branches`] walks `Next` as the Python generator does: each branch is a
//! guard and the variables it assigns, in assignment order. The walk sends
//! each branch to a [`Sink`] as the generator yields it, so a consumer's
//! refusal stops it at the first branch that fails, before the rest of
//! `Next` is enumerated.
//!
//! [`initial_states`] proves that `Init` binds every variable before it
//! reads it and that its alternatives are disjoint, then returns its states.
//! [`successor_obligations`] lowers each branch to its bit updates and their
//! relation partitions.
//!
//! Ported from `scripts/symbolic/finite_values.py` (`branches`,
//! `check_init_order`, `check_initial_choices`, `initial_states`,
//! `successor_obligations`) and `engine.py` (`partitions`).

use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use dive_bdd::{ImageAction, ImagePart, Var};
use dive_ir::{BuiltinOp, Expr, ExprId, JunctionKind, Level, QuantKind};

use super::eval::{self, Choices, Env};
use super::search::State;
use super::value::{self, as_set};
use crate::bdd::{Bdd, Bit};
use crate::error::{Error, require};
use crate::ordered::OrderedMap;

/// The variables a branch assigns, in assignment order: the values of a
/// primed equality, or `None` for an `UNCHANGED` variable.
pub type Assigned = OrderedMap<usize, Option<Rc<Choices>>>;

/// Named obligations, each with the states that meet it.
pub type Checks = Vec<(String, Bdd)>;

/// One action: its guard and the partitions of its update, and the update
/// itself in assignment order.
#[derive(Clone, Debug)]
pub struct Action {
    /// The relation, as an image takes it.
    pub image: ImageAction<Bdd>,
    /// Each changed bit with its next-state function.
    pub updates: Vec<(Bit, Bdd)>,
}

/// Where a walk sends each branch as the generator yields it. A refusal
/// from the sink stops the walk at once, as an exception in the consumer
/// of a Python generator does.
pub type Sink<'s> = dyn FnMut(&mut State, Bdd, Assigned) -> Result<(), Error> + 's;

/// Sends the branches of `expr` under `guard`, with the variables
/// `assigned` before it, to `sink` one by one: each alternative and
/// witness as it is made, and a conjunction's rows once its last conjunct
/// is walked, as the Python generator yields them.
///
/// # Errors
///
/// The refusals of `finite_values.py`'s `branches`, the sink's, or a stop.
#[allow(
    clippy::too_many_lines,
    reason = "one function, tag for tag with finite_values.py's branches"
)]
pub fn branches(
    model: &mut State,
    expr: ExprId,
    env: &Env,
    guard: &Bdd,
    assigned: &Assigned,
    action_conjunct: bool,
    sink: &mut Sink<'_>,
) -> Result<(), Error> {
    if model.manager.is_false(guard) {
        return Ok(());
    }
    model.manager.check()?;
    let ir = Arc::clone(&model.ir);
    eval::nested(model, |model| {
        let node = eval::node(&ir, expr)?;
        let scope = eval::Scope::action(env, assigned);
        require(
            !matches!(node, Expr::Implies(..)),
            "implication in Next requires a witness multiplicity proof",
        )?;
        match node {
            Expr::Def(def) => branches(model, ir.def(*def).body, env, guard, assigned, false, sink),
            Expr::Junction {
                kind: JunctionKind::Or,
                items,
                ..
            } => {
                // TLC expands a literal state disjunction inside an action
                // conjunction while the next-state assignment is incomplete.
                let enumerate_guards = action_conjunct
                    && assigned.len() < model.names.len()
                    && ir.node(expr).level == Level::State;
                let mut prior = model.manager.constant(false);
                for &child in items {
                    branches(
                        model,
                        child,
                        env,
                        guard,
                        assigned,
                        false,
                        &mut |model: &mut State, active: Bdd, updated: Assigned| {
                            if updated.len() == assigned.len() && !enumerate_guards {
                                let overlap = model.manager.and(&active, &prior)?;
                                require(
                                    model.manager.is_false(&overlap),
                                    "overlapping unassigned action alternatives",
                                )?;
                            }
                            prior = model.manager.or(&prior, &active)?;
                            sink(model, active, updated)
                        },
                    )?;
                }
                Ok(())
            }
            Expr::Junction { items, .. } => {
                // The generator builds each conjunct's rows as a list.
                let conjunct = ir.node(expr).level == Level::Action;
                let mut rows = vec![(guard.clone(), assigned.clone())];
                for &child in items {
                    let mut next = Vec::new();
                    for (active, values) in &rows {
                        branches(
                            model,
                            child,
                            env,
                            active,
                            values,
                            conjunct,
                            &mut |_: &mut State, active: Bdd, updated: Assigned| {
                                next.push((active, updated));
                                Ok(())
                            },
                        )?;
                    }
                    rows = next;
                }
                for (active, values) in rows {
                    sink(model, active, values)?;
                }
                Ok(())
            }
            Expr::Quant { kind, bounds, body } => {
                require(*kind == QuantKind::Exists, "unsupported action quantifier")?;
                let mut seen = model.manager.constant(false);
                for (active, scope) in eval::read_bindings(model, bounds, scope)? {
                    let enabled_guard = model.manager.and(guard, &active)?;
                    branches(
                        model,
                        *body,
                        &scope,
                        &enabled_guard,
                        assigned,
                        false,
                        &mut |model: &mut State, enabled: Bdd, updated: Assigned| {
                            if updated.len() == assigned.len() {
                                let overlap = model.manager.and(&enabled, &seen)?;
                                require(
                                    model.manager.is_false(&overlap),
                                    "overlapping existential guard witnesses",
                                )?;
                                seen = model.manager.or(&seen, &enabled)?;
                            }
                            sink(model, enabled, updated)
                        },
                    )?;
                }
                Ok(())
            }
            Expr::Unchanged(inner) => {
                let Expr::Tuple(items) = eval::node(&ir, *inner)? else {
                    return Err(Error::refusal("expected UNCHANGED tuple"));
                };
                let mut indices = Vec::with_capacity(items.len());
                for &item in items {
                    indices.push(eval::variable(&ir, item)?);
                }
                // A variable already assigned is tested for its current
                // value instead.
                let mut updated = assigned.clone();
                let mut enabled = guard.clone();
                for index in indices {
                    match updated.get(&index) {
                        None => {
                            updated.insert(index, None);
                        }
                        Some(None) => {}
                        Some(Some(choices)) => {
                            let choices = Rc::clone(choices);
                            let current = current(model, index)?;
                            let same = same(model, &choices, &current)?;
                            enabled = model.manager.and(&enabled, &same)?;
                        }
                    }
                }
                sink(model, enabled, updated)
            }
            Expr::Builtin {
                op: BuiltinOp::Eq,
                args,
            } if primed_variable(&ir, args)?.is_some() => {
                let index = primed_variable(&ir, args)?.ok_or_else(|| {
                    Error::Bug("a primed assignment without its variable".to_owned())
                })?;
                let (_, right) = eval::two(args)?;
                if let Some(prior) = assigned.get(&index) {
                    // A test of the value assigned on this branch.
                    let left = match prior {
                        Some(choices) => Rc::clone(choices),
                        None => current(model, index)?,
                    };
                    let right = eval::read_total(model, right, scope)?;
                    let same = same(model, &left, &right)?;
                    let enabled = model.manager.and(guard, &same)?;
                    return sink(model, enabled, assigned.clone());
                }
                let choices = eval::read_value(model, right, scope)?;
                let defined = model.manager.any(choices.values())?;
                let undefined = model.manager.not(&defined)?;
                let partial = model.manager.and(guard, &undefined)?;
                model.partial_rhs = model.manager.or(&model.partial_rhs, &partial)?;
                let mut updated = assigned.clone();
                updated.insert(index, Some(choices));
                sink(model, guard.clone(), updated)
            }
            _ => {
                let holds = eval::read_predicate(model, expr, scope)?;
                let enabled = model.manager.and(guard, &holds)?;
                sink(model, enabled, assigned.clone())
            }
        }
    })
}

/// The choices of variable `index` in the current state.
fn current(model: &State, index: usize) -> Result<Rc<Choices>, Error> {
    model
        .values
        .get(&index)
        .cloned()
        .ok_or_else(|| Error::Bug("a state variable without a layout value".to_owned()))
}

/// The states in which `left` and `right` are equal values.
fn same(model: &mut State, left: &Choices, right: &Choices) -> Result<Bdd, Error> {
    let mut kinds = value::Comparison::default();
    kinds.admit(left.keys())?;
    kinds.admit(right.keys())?;
    eval::equal_values(model, left, right)
}

/// The variable of `x' = e`: the first operand when it is a primed
/// variable.
fn primed_variable(ir: &dive_ir::Ir, args: &[ExprId]) -> Result<Option<usize>, Error> {
    let Some(&left) = args.first() else {
        return Ok(None);
    };
    Ok(match eval::node(ir, left)? {
        Expr::Var { var, primed: true } => Some(var.index()),
        _ => None,
    })
}

/// Proves each read follows its binding and every alternative assigns a
/// full row; returns the variables `expr` binds after `assigned`.
///
/// # Errors
///
/// The refusals of `finite_values.py`'s `check_init_order`, or an
/// evaluation's.
pub fn check_init_order(
    model: &mut State,
    expr: ExprId,
    assigned: &BTreeSet<usize>,
    env: &Env,
) -> Result<BTreeSet<usize>, Error> {
    let ir = Arc::clone(&model.ir);
    eval::nested(model, |model| {
        let node = eval::node(&ir, expr)?;
        require(
            !matches!(node, Expr::Implies(..)),
            "implication in Init requires a witness multiplicity proof",
        )?;
        match node {
            Expr::Def(def) => return check_init_order(model, ir.def(*def).body, assigned, env),
            Expr::Junction { kind, items, .. } => {
                if *kind == JunctionKind::And {
                    let mut assigned = assigned.clone();
                    for &child in items {
                        assigned = check_init_order(model, child, &assigned, env)?;
                    }
                    return Ok(assigned);
                }
                let mut alternatives = Vec::with_capacity(items.len());
                for &child in items {
                    alternatives.push(check_init_order(model, child, assigned, env)?);
                }
                return intersection(alternatives, "empty initial disjunction");
            }
            _ => {}
        }
        model.bound_reads = Some(assigned.clone());
        match node {
            Expr::Quant { kind, bounds, body } => {
                require(*kind == QuantKind::Exists, "unsupported Init quantifier")?;
                let choices = eval::bindings_for(model, bounds, env)?;
                require(!choices.is_empty(), "empty initial quantifier")?;
                let mut alternatives = Vec::with_capacity(choices.len());
                for (_, scope) in &choices {
                    alternatives.push(check_init_order(model, *body, assigned, scope)?);
                }
                return intersection(alternatives, "empty initial quantifier");
            }
            Expr::Builtin {
                op: op @ (BuiltinOp::In | BuiltinOp::Eq),
                args,
            } => {
                let (left, right) = eval::two(args)?;
                if matches!(eval::node(&ir, left)?, Expr::Var { .. }) {
                    let choices = eval::total_value(model, right, env)?;
                    let index = eval::variable(&ir, left)?;
                    if !assigned.contains(&index) {
                        // A later conjunct can narrow successful states after
                        // an earlier out-of-layout assignment has already
                        // triggered an error.
                        let alphabet = model.values.get(&index).cloned().ok_or_else(|| {
                            Error::Bug("a variable without an alphabet".to_owned())
                        })?;
                        let name = model.names.get(index).cloned().unwrap_or_default();
                        let outside = format!("initial binding outside finite alphabet: {name}");
                        for candidate in choices.keys() {
                            if *op == BuiltinOp::Eq {
                                require(alphabet.contains_key(candidate), &outside)?;
                            } else {
                                for member in as_set(candidate)? {
                                    require(alphabet.contains_key(member), &outside)?;
                                }
                            }
                        }
                    }
                    let mut bound = assigned.clone();
                    bound.insert(index);
                    return Ok(bound);
                }
            }
            _ => {}
        }
        eval::predicate_in(model, expr, env)?;
        Ok(assigned.clone())
    })
}

/// `frozenset.intersection(*alternatives)`.
fn intersection(alternatives: Vec<BTreeSet<usize>>, empty: &str) -> Result<BTreeSet<usize>, Error> {
    let mut alternatives = alternatives.into_iter();
    let first = alternatives.next().ok_or_else(|| Error::refusal(empty))?;
    Ok(alternatives.fold(first, |common, next| {
        common.intersection(&next).copied().collect()
    }))
}

/// Disjuncts and quantified initial witnesses must be disjoint on the
/// admitted `states`.
///
/// # Errors
///
/// The refusals `unsupported Init quantifier` and `overlapping initial
/// witnesses`, or an evaluation's.
pub fn check_initial_choices(
    model: &mut State,
    expr: ExprId,
    env: &Env,
    states: &Bdd,
) -> Result<(), Error> {
    let ir = Arc::clone(&model.ir);
    eval::nested(model, |model| {
        let choices: Vec<(ExprId, Env, Bdd)> = match eval::node(&ir, expr)? {
            Expr::Def(def) => return check_initial_choices(model, ir.def(*def).body, env, states),
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => {
                for &child in items {
                    check_initial_choices(model, child, env, states)?;
                }
                return Ok(());
            }
            Expr::Quant { kind, bounds, body } => {
                require(*kind == QuantKind::Exists, "unsupported Init quantifier")?;
                eval::bindings_for(model, bounds, env)?
                    .into_iter()
                    .map(|(guard, scope)| (*body, scope, guard))
                    .collect()
            }
            Expr::Junction { items, .. } => items
                .iter()
                .map(|&child| (child, env.clone(), model.manager.constant(true)))
                .collect(),
            _ => return Ok(()),
        };
        let mut seen = model.manager.constant(false);
        for (child, scope, guard) in choices {
            let holds = eval::predicate_in(model, child, &scope)?;
            let within = model.manager.and(states, &guard)?;
            let active = model.manager.and(&within, &holds)?;
            let overlap = model.manager.and(&seen, &active)?;
            require(
                model.manager.is_false(&overlap),
                "overlapping initial witnesses",
            )?;
            seen = model.manager.or(&seen, &active)?;
            check_initial_choices(model, child, &scope, &active)?;
        }
        Ok(())
    })
}

/// The initial states inside `fixed`.
///
/// # Errors
///
/// The refusals `incomplete initial state binding` and `empty initial
/// set`, or [`check_init_order`]'s and [`check_initial_choices`]'s.
pub fn initial_states(model: &mut State, fixed: &Bdd) -> Result<Bdd, Error> {
    let init = model.doc.init;
    let assigned = check_init_order(model, init, &BTreeSet::new(), &Env::new())?;
    let all: BTreeSet<usize> = model.values.keys().copied().collect();
    require(assigned == all, "incomplete initial state binding")?;
    model.bound_reads = None;
    let holds = eval::predicate(model, init)?;
    let initial = model.manager.and(&model.valid, &holds)?;
    let admitted = model.manager.and(&initial, fixed)?;
    check_initial_choices(model, init, &Env::new(), &admitted)?;
    require(!model.manager.is_false(&admitted), "empty initial set")?;
    Ok(admitted)
}

/// The name of the obligation that every successor value is in its
/// alphabet and defined.
pub const INVALID: &str = "invalid or undefined successor value";

/// The actions of `Next`, and its obligations: [`INVALID`], then
/// `deadlock` when deadlock is checked.
///
/// # Errors
///
/// The refusal `incomplete action`, or [`branches`]'s.
pub fn successor_obligations(model: &mut State) -> Result<(Vec<Action>, Checks), Error> {
    let mut invalid_rhs = model.manager.constant(false);
    model.partial_rhs = model.manager.constant(false);
    let truth = model.manager.constant(true);
    let next = model.doc.next;
    let all: BTreeSet<usize> = model.values.keys().copied().collect();
    let mut actions = Vec::new();
    let mut lower = |model: &mut State, guard: Bdd, values: Assigned| -> Result<(), Error> {
        if model.manager.is_false(&guard) {
            return Ok(());
        }
        let keys: BTreeSet<usize> = values.keys().copied().collect();
        require(keys == all, "incomplete action")?;
        let mut updates: Vec<(Bit, Bdd)> = Vec::new();
        for (index, assignment) in values.iter() {
            let Some(assignment) = assignment else {
                continue;
            };
            let alphabet = model
                .values
                .get(index)
                .cloned()
                .ok_or_else(|| Error::Bug("a variable without an alphabet".to_owned()))?;
            let domain = model
                .domains
                .get(index)
                .cloned()
                .ok_or_else(|| Error::Bug("a variable without a domain".to_owned()))?;
            let bits = model
                .bits
                .get(index)
                .cloned()
                .ok_or_else(|| Error::Bug("a variable without bits".to_owned()))?;
            let mut valid = model.manager.constant(false);
            for (item, active) in assignment.iter() {
                if alphabet.contains_key(item) {
                    valid = model.manager.or(&valid, active)?;
                }
            }
            let invalid = model.manager.not(&valid)?;
            let here = model.manager.and(&guard, &invalid)?;
            invalid_rhs = model.manager.or(&invalid_rhs, &here)?;
            for (position, &bit) in bits.iter().enumerate() {
                let mut next_value = model.manager.constant(false);
                for (ordinal, item) in domain.iter().enumerate() {
                    if ordinal >> position & 1 == 1
                        && let Some(active) = assignment.get(item)
                    {
                        next_value = model.manager.or(&next_value, active)?;
                    }
                }
                let current = model.manager.current(bit)?;
                if next_value != current {
                    updates.push((bit, next_value));
                }
            }
        }
        let parts = partitions(model, &updates)?;
        actions.push(Action {
            image: ImageAction { guard, parts },
            updates,
        });
        Ok(())
    };
    branches(
        model,
        next,
        &Env::new(),
        &truth,
        &Assigned::new(),
        false,
        &mut lower,
    )?;
    let partial = model.partial_rhs.clone();
    invalid_rhs = model.manager.or(&invalid_rhs, &partial)?;
    let mut checks = vec![(INVALID.to_owned(), model.manager.not(&invalid_rhs)?)];
    if model.doc.check_deadlock {
        let enabled = model
            .manager
            .any(actions.iter().map(|action| &action.image.guard))?;
        checks.push(("deadlock".to_owned(), enabled));
    }
    Ok((actions, checks))
}

/// The partitions of one update, in image order: `engine.py`'s
/// `partitions` with each variable its own ordering group. A group comes
/// before any group that overwrites a bit it reads; when no group is
/// ready, the rest is one partition.
///
/// # Errors
///
/// A stop.
pub fn partitions(model: &mut State, updates: &[(Bit, Bdd)]) -> Result<Vec<ImagePart<Bdd>>, Error> {
    let mut groups: OrderedMap<usize, Vec<(Bit, Bdd)>> = OrderedMap::new();
    for (bit, value) in updates {
        let group = model
            .groups
            .get(usize::try_from(bit.0).unwrap_or(usize::MAX))
            .copied()
            .ok_or_else(|| Error::Bug(format!("bit {} has no ordering group", bit.0)))?;
        groups
            .get_or_insert_with(group, Vec::new)
            .push((*bit, value.clone()));
    }
    let mut result = Vec::new();
    while !groups.is_empty() {
        // Consume readers before overwriting any bit they still need.
        let mut readers: Vec<(usize, HashSet<Var>)> = Vec::with_capacity(groups.len());
        for (group, part) in groups.iter() {
            let mut read = HashSet::new();
            for (_, value) in part {
                read.extend(model.manager.support(value)?);
            }
            readers.push((*group, read));
        }
        let ready = groups
            .iter()
            .find(|(group, part)| {
                readers.iter().all(|(other, read)| {
                    other == *group || part.iter().all(|(bit, _)| !read.contains(&bit.current()))
                })
            })
            .map(|(group, _)| *group);
        let part = if let Some(group) = ready {
            groups.remove(&group).unwrap_or_default()
        } else {
            let all: Vec<(Bit, Bdd)> = groups.values().flatten().cloned().collect();
            groups = OrderedMap::new();
            all
        };
        result.push(model.manager.assignment(&part)?);
    }
    Ok(result)
}
