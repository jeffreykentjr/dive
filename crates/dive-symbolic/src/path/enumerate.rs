//! Enumerate projected words, not just their endpoints. For each failing
//! depth, first propagate the failure backwards to remove prefixes which
//! cannot fail at that depth. Then split viable prefixes by their next
//! observation. A stack frame contains every possible concrete state under
//! that prefix, including states that have merged since the previous step.

use super::{
    Bdd, Cx, Ending, Enumeration, Error, Json, Row, Stage, Trace, TrialError, completed_bound,
    deadlocked, image, no_behavior, require, search,
};
use crate::bdd::Bit;
use crate::model::{Assigned, Env};
use crate::value::Value;
use crate::{eval, ops, schedule, witness};
use dive_ir::{Effects, ExprId, Level, VarId};

#[derive(Clone, Copy)]
enum View {
    State,
    Variable(VarId),
    Operator(ExprId),
}

impl View {
    fn resolve(cx: &Cx<'_>, name: Option<&str>) -> Result<Self, Error> {
        let Some(name) = name else {
            return Ok(Self::State);
        };
        if let Some(i) = cx.model.names.iter().position(|v| v == name) {
            return Ok(Self::Variable(VarId(
                u32::try_from(i).map_err(|_| Error::Bug("view variable index".to_owned()))?,
            )));
        }
        let id = cx
            .ir
            .root_def(name)
            .ok_or_else(|| Error::refusal(format!("unknown path view {name}")))?;
        let def = cx.ir.def(id);
        let body = cx.ir.node(def.body);
        require(
            def.params.is_empty() && matches!(body.level, Level::Constant | Level::State),
            "path view requires a nullary state operator",
        )?;
        require(
            !body
                .effects
                .intersects(Effects::IMPURE | Effects::LIVE_TLCGET),
            "path view requires a pure state operator",
        )?;
        Ok(Self::Operator(def.body))
    }

    // Return one whole observation class inside the viable states.
    fn class(self, cx: &mut Cx<'_>, states: &Bdd) -> Result<Bdd, Error> {
        if matches!(self, Self::State) {
            let bits: Vec<Bit> = cx.model.variables().collect();
            let point = cx
                .manager
                .pick(states, &bits)?
                .ok_or_else(|| Error::Bug("empty path class".to_owned()))?;
            return cx
                .manager
                .cube(&bits.into_iter().zip(point).collect::<Vec<_>>());
        }
        ops::narrowed(cx, states, |cx| {
            let value = match self {
                Self::Variable(id) => eval::core::var(cx, id, false, &Assigned::new())?,
                Self::Operator(expr) => eval::eval(cx, expr, &Env::default(), &Assigned::new())?,
                Self::State => return Err(Error::Bug("view of an entire state".to_owned())),
            };
            cx.model.check_invariant_partials(cx.manager, states)?;
            if let Value::Bool(test) = value {
                let yes = cx.manager.and(states, &test)?;
                return Ok(if cx.manager.is_false(&yes) {
                    states.clone()
                } else {
                    yes
                });
            }
            if let Value::Members(set) = value {
                // Choose the same membership decision for each candidate in
                // every state of the class. Empty and constant sets work too.
                let mut class = states.clone();
                for present in set.items.values() {
                    let yes = cx.manager.and(&class, present)?;
                    if !cx.manager.is_false(&yes) {
                        class = yes;
                    }
                }
                return Ok(class);
            }
            let Some(choices) = ops::live_alternatives(cx, &value, "spare code in path view")?
            else {
                return Ok(states.clone());
            };
            let mut covered = cx.manager.constant(false);
            let mut chosen = None;
            for (_, guard) in choices {
                let class = cx.manager.and(&guard, states)?;
                if !cx.manager.is_false(&class) {
                    let both = cx.manager.and(&covered, &class)?;
                    require(cx.manager.is_false(&both), "ambiguous counterexample view")?;
                    covered = cx.manager.or(&covered, &class)?;
                    chosen.get_or_insert(class);
                }
            }
            require(covered == *states, "incomplete counterexample view")?;
            chosen.ok_or_else(|| Error::Bug("a view without values".to_owned()))
        })
    }
}

fn suffixes(cx: &mut Cx<'_>, safe: &[Bdd], bad: Bdd) -> Result<Vec<Bdd>, Error> {
    let actions = search::actions(cx)?;
    let mut suffix = vec![bad];
    for previous in safe.iter().rev() {
        cx.limits.check()?;
        let target = suffix
            .last()
            .ok_or_else(|| Error::Bug("missing path suffix".to_owned()))?;
        let mut viable = cx.manager.constant(false);
        for (guard, parts) in &actions {
            let enabled = cx.manager.and(previous, guard)?;
            if cx.manager.is_false(&enabled) {
                continue;
            }
            let pre = witness::predecessors(cx, target, parts)?;
            let states = cx.manager.and(&enabled, &pre)?;
            viable = cx.manager.or(&viable, &states)?;
        }
        require(!cx.manager.is_false(&viable), witness::MISSING_PREDECESSOR)?;
        suffix.push(viable);
    }
    suffix.reverse();
    Ok(suffix)
}

struct Paths {
    limit: usize,
    view: View,
    first: Option<(Row, Trace)>,
}

impl Paths {
    fn collect_depth(
        &mut self,
        cx: &mut Cx<'_>,
        safe: &[Bdd],
        failures: &[(Ending, Bdd)],
        out: &mut Vec<Trace>,
    ) -> Result<bool, Error> {
        let bad = cx.manager.any(failures.iter().map(|(_, states)| states))?;
        let viable = suffixes(cx, safe, bad)?;
        let mut remaining = vec![viable[0].clone()];
        let mut prefix = Vec::new();
        while let Some(states) = remaining.pop() {
            cx.limits.check()?;
            let depth = remaining.len();
            prefix.truncate(depth);
            if cx.manager.is_false(&states) {
                continue;
            }
            let class = self.view.class(cx, &states)?;
            let other = cx.manager.not(&class)?;
            remaining.push(cx.manager.and(&states, &other)?);
            prefix.push(class.clone());
            if let Some(next) = viable.get(depth + 1) {
                let destinations = schedule::forward(cx, &class)?;
                let choices = cx.manager.and(&destinations, next)?;
                require(!cx.manager.is_false(&choices), witness::MISSING_PREDECESSOR)?;
                remaining.push(choices);
            } else {
                self.record(cx, &prefix, &class, failures, out)?;
                if out.len() + 1 == self.limit {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn record(
        &mut self,
        cx: &mut Cx<'_>,
        prefix: &[Bdd],
        class: &Bdd,
        failures: &[(Ending, Bdd)],
        out: &mut Vec<Trace>,
    ) -> Result<(), Error> {
        for (ending, bad) in failures {
            let target = cx.manager.and(class, bad)?;
            if cx.manager.is_false(&target) {
                continue;
            }
            let (mut row, trace) = search::failure(cx, prefix, &target, ending, false)?;
            let trace =
                trace.ok_or_else(|| Error::Bug("missing enumerated counterexample".to_owned()))?;
            if let Some((_, first)) = &self.first {
                require(
                    first.states != trace.states
                        && out.iter().all(|other| other.states != trace.states),
                    "duplicate concrete path from distinct encodings",
                )?;
                out.push(trace);
            } else {
                row.insert("path_depth", prefix.len() - 1)
                    .insert("completed_bounds", Json::Array(Vec::new()))
                    .insert("model_proved", false);
                self.first = Some((row, trace));
            }
            return Ok(());
        }
        Err(Error::Bug("a failing prefix without an ending".to_owned()))
    }
}

fn failing(
    cx: &mut Cx<'_>,
    layer: &Bdd,
    initial: bool,
    deadlock: Option<&Bdd>,
) -> Result<(Vec<(Ending, Bdd)>, Bdd), Error> {
    cx.model.check_invariant_partials(cx.manager, layer)?;
    let mut safe = layer.clone();
    let mut failures = Vec::new();
    let properties = cx
        .model
        .properties
        .iter()
        .map(|(name, test)| (Ending::Invariant { name: name.clone() }, test));
    let init = cx
        .model
        .init_properties
        .iter()
        .filter(|_| initial)
        .map(|(name, test)| (Ending::Initial { name: name.clone() }, test));
    for (ending, test) in properties.chain(init) {
        let failed = cx.manager.not(test)?;
        let bad = cx.manager.and(&safe, &failed)?;
        if !cx.manager.is_false(&bad) {
            failures.push((ending, bad));
        }
        safe = cx.manager.and(&safe, test)?;
    }
    safe = cx.manager.and(&safe, &cx.model.constraint)?;
    cx.model.check_action_partials(cx.manager, &safe)?;
    if let Some(deadlock) = deadlock {
        let stuck = cx.manager.and(&safe, deadlock)?;
        if !cx.manager.is_false(&stuck) {
            // As in the single-path check, a sibling successor can
            // encounter an undefined invariant while expanding the layer.
            if !cx.model.invariant_partials.is_empty() {
                let successors = schedule::forward(cx, &safe)?;
                cx.model.check_invariant_partials(cx.manager, &successors)?;
            }
            failures.push((Ending::Deadlock, stuck));
            let enabled = cx.manager.not(deadlock)?;
            safe = cx.manager.and(&safe, &enabled)?;
        }
    }
    Ok((failures, safe))
}

pub(super) fn collect(
    cx: &mut Cx<'_>,
    bound: u32,
    options: Enumeration<'_>,
    clock: &mut dyn FnMut() -> f64,
    out: &mut Vec<Trace>,
) -> Result<(Row, Option<Trace>, Vec<f64>), TrialError> {
    let mut paths = Paths {
        limit: usize::try_from(options.limit)
            .map_err(|_| Error::refusal("path limit too large"))?,
        view: View::resolve(cx, options.view)?,
        first: None,
    };
    let mut safe = Vec::new();
    let mut timings = Vec::new();
    let deadlock = deadlocked(cx)?;
    let mut layer = cx.model.initial.clone();
    for depth in 0..=bound {
        cx.limits.check()?;
        let start = clock();
        let (failures, admitted) = failing(cx, &layer, depth == 0, deadlock.as_ref())?;
        if !failures.is_empty() && paths.collect_depth(cx, &safe, &failures, out)? {
            break;
        }
        timings.push(((clock() - start) * 1e9).round() / 1e9);
        if depth == bound || cx.manager.is_false(&admitted) {
            if paths.first.is_some() {
                break;
            }
            let completed = vec![completed_bound(cx, &admitted, bound)?];
            let mut row = Row::new();
            row.insert(
                "verdict",
                if cx.manager.is_false(&admitted) {
                    "executions-too-short"
                } else {
                    "bounded-safe"
                },
            )
            .insert("model_proved", false)
            .insert("completed_bounds", Json::Array(completed.clone()));
            let initial = cx.model.initial.clone();
            return Ok((
                no_behavior(cx, &[initial], &completed)?.unwrap_or(row),
                None,
                timings,
            ));
        }
        layer = image(cx, &admitted, Stage::Layer)?;
        safe.push(admitted);
    }
    let (row, trace) = paths
        .first
        .ok_or_else(|| Error::Bug("missing first counterexample".to_owned()))?;
    Ok((row, Some(trace), timings))
}
