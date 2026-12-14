//! `VIEW` quotients to certify ([`dive_liveness::view`]): Core's captured
//! behavior graph on the temporal route, and an explicit quotient for the
//! safety route's action properties.

use dive_liveness::view::{Original, Quotient};
use dive_runtime::budget::{EvaluationControl, Phase};
use dive_runtime::capture::CsrCapture;
use dive_runtime::{CheckOptions, Verdict};
use dive_value::Value;

use crate::core_native_graph::NativeGraph;
use crate::core_native_values::NativeValues;

/// The classes of Core's captured graph, read through its native values.
struct NativeQuotient<'g, 'm> {
    graph: &'g NativeGraph,
    values: &'g mut NativeValues<'m>,
    csr: CsrCapture<'g>,
    control: &'g EvaluationControl,
}

impl NativeQuotient<'_, '_> {
    fn read(&mut self, row: usize) -> Result<Vec<Value>, String> {
        let vals = self
            .values
            .read_retained(self.graph, row, self.control)
            .map_err(|e| format!("{e:?}"))?;
        vals.iter()
            .cloned()
            .collect::<Option<Vec<Value>>>()
            .ok_or_else(|| "a state with an unassigned variable".to_owned())
    }
}

impl Quotient for NativeQuotient<'_, '_> {
    fn vertices(&self) -> usize {
        self.csr.state_count()
    }

    fn roots(&self) -> Vec<usize> {
        self.csr.roots().to_vec()
    }

    fn representative(&mut self, vertex: usize) -> Result<Vec<Value>, String> {
        let row = self
            .csr
            .representative_row(vertex)
            .ok_or_else(|| format!("class {vertex} has no representative"))?;
        self.read(row)
    }

    fn successors(&mut self, vertex: usize) -> Result<Vec<Original>, String> {
        let malformed = || format!("class {vertex} has a malformed row");
        let range = self.csr.outgoing_range(vertex).ok_or_else(malformed)?;
        let count = self.csr.original_count(vertex).ok_or_else(malformed)?;
        let mut out = Vec::with_capacity(count);
        for position in 0..count {
            let row = self
                .csr
                .original_row(vertex, position)
                .ok_or_else(malformed)?;
            let target = self
                .csr
                .target(range.start + position)
                .ok_or_else(malformed)?;
            let action = self
                .csr
                .original_action(vertex, position)
                .map(|a| a as usize);
            out.push(Original {
                action,
                state: self.read(row)?,
                target,
            });
        }
        Ok(out)
    }
}

/// Why temporal checking on Core's complete `VIEW` quotient is not exact,
/// or `Ok` when every class is certified. A stop is the run budget's.
pub(crate) fn certify<'a>(
    model: &dive_model::Model,
    atoms: impl IntoIterator<Item = &'a dive_liveness::plan::PredicateAtom>,
    graph: &NativeGraph,
    values: &mut NativeValues<'_>,
    options: &CheckOptions,
    control: &std::sync::Arc<EvaluationControl>,
) -> Result<(), Result<String, Verdict>> {
    let csr = CsrCapture::checked_targets(graph.input(), graph.limits(), control).map_err(Err)?;
    let mut quotient = NativeQuotient {
        graph,
        values,
        csr,
        control,
    };
    certify_quotient(model, atoms, &mut quotient, options, control)
}

/// Certifies `quotient` for `atoms` under the run's budget and control.
fn certify_quotient<'a>(
    model: &dive_model::Model,
    atoms: impl IntoIterator<Item = &'a dive_liveness::plan::PredicateAtom>,
    quotient: &mut dyn Quotient,
    options: &CheckOptions,
    control: &std::sync::Arc<EvaluationControl>,
) -> Result<(), Result<String, Verdict>> {
    let budget = &options.budget;
    let mut stopped = None;
    let mut stop = || match budget.poll() {
        Ok(None) => false,
        Ok(Some(exhausted)) => {
            stopped = Some(Verdict::Stopped(Box::new(
                exhausted.during(Phase::Temporal),
            )));
            true
        }
        Err(error) => {
            stopped = Some(Verdict::BudgetMeasurement { error });
            true
        }
    };
    // The run's control reaches the hidden evaluations, so a time limit or
    // cancellation stops them too.
    let certified = match control.enter(&model.evaluator) {
        Ok(_scope) => dive_liveness::view::certify(model, atoms, quotient, &mut stop),
        Err(error) => {
            return Err(Err(Verdict::InternalError {
                message: format!("could not control the VIEW certificate: {error}"),
            }));
        }
    };
    match certified {
        Ok(()) => Ok(()),
        Err(dive_liveness::view::Uncertified::Stopped) => {
            // An interrupted hidden evaluation stops before `stop` has read
            // the budget; reading it again keeps an earlier verdict.
            stop();
            Err(Err(stopped.unwrap_or_else(|| Verdict::InternalError {
                message: "VIEW certificate stopped without a budget stop".into(),
            })))
        }
        Err(reason) => Err(Ok(reason.to_string())),
    }
}

/// The most `VIEW` classes [`certify_safety`] explores before it gives up.
const SAFETY_QUOTIENT_CLASSES: usize = 1_000_000;

/// Why checking `atoms` on the states a `VIEW` keeps is not exact, or `Ok`
/// when every class is certified for them (see [`dive_liveness::view`]).
/// The safety route captures no graph, so the quotient is rebuilt here: a
/// breadth-first search over the `VIEW` classes with the bound model's
/// evaluator, keeping the first state found in each class. A stop is the
/// run budget's.
///
/// The certificate holds for any choice of representatives: it proves that
/// every reachable state of a class gives each atom the value its
/// representative's matching step gives, so the states Core's search kept
/// agree with these.
pub(crate) fn certify_safety(
    model: &dive_model::Model,
    atoms: &[dive_liveness::plan::PredicateAtom],
    options: &CheckOptions,
) -> Result<(), Result<String, Verdict>> {
    let control = EvaluationControl::new(&options.budget, Phase::Temporal).map_err(|error| {
        Err(Verdict::InternalError {
            message: format!("could not control the VIEW certificate: {error}"),
        })
    })?;
    let quotient = {
        let _scope = control.enter(&model.evaluator).map_err(|error| {
            Err(Verdict::InternalError {
                message: format!("could not control the VIEW certificate: {error}"),
            })
        })?;
        ExplicitQuotient::search(model, options).map_err(|failure| match failure {
            Failure::Uncertified(reason) => Ok(reason),
            Failure::Error(error) => match control.verdict(&error) {
                Some(verdict) => Err(verdict),
                None => Ok(format!(
                    "rebuilding the VIEW classes: {}",
                    error.message()
                )),
            },
            Failure::Stopped(verdict) => Err(verdict),
        })?
    };
    let mut quotient = quotient;
    certify_quotient(model, atoms, &mut quotient, options, &control)
}

/// Why an explicit quotient could not be built.
enum Failure {
    /// The classes could not be rebuilt within the bound.
    Uncertified(String),
    /// An evaluation failed.
    Error(dive_eval::EvalError),
    /// The run's budget ran out.
    Stopped(Verdict),
}

/// A `VIEW` quotient built by a breadth-first search of the bound model.
struct ExplicitQuotient {
    roots: Vec<usize>,
    reps: Vec<Vec<Value>>,
    successors: Vec<Vec<Original>>,
}

impl ExplicitQuotient {
    fn search(model: &dive_model::Model, options: &CheckOptions) -> Result<Self, Failure> {
        let Some(view) = &model.view else {
            return Err(Failure::Uncertified("no VIEW".into()));
        };
        let ev = &model.evaluator;
        let poll = || match options.budget.poll() {
            Ok(None) => Ok(()),
            Ok(Some(exhausted)) => Err(Failure::Stopped(Verdict::Stopped(Box::new(
                exhausted.during(Phase::Temporal),
            )))),
            Err(error) => Err(Failure::Stopped(Verdict::BudgetMeasurement { error })),
        };
        let view_of = |state: &[Value]| -> Result<Value, Failure> {
            let st = dive_eval::St::state(state.iter().cloned().map(Some).collect());
            ev.eval_scoped(&view.pred.scope, view.pred.expr, &st)
                .map_err(Failure::Error)
        };
        let holds = |pred: &dive_model::Pred, st: &dive_eval::St| -> Result<bool, Failure> {
            match ev.eval_scoped(&pred.scope, pred.expr, st) {
                Ok(Value::Bool(b)) => Ok(b),
                Ok(_) => Err(Failure::Uncertified(
                    "a constraint that is not a Boolean".into(),
                )),
                Err(error) => Err(Failure::Error(error)),
            }
        };
        let in_model = |s0: Option<&[Value]>, s1: &[Value]| -> Result<bool, Failure> {
            let st = dive_eval::St::state(s1.iter().cloned().map(Some).collect());
            for c in &model.constraints {
                if !holds(&c.pred, &st)? {
                    return Ok(false);
                }
            }
            if let Some(s0) = s0 {
                let st = dive_eval::St::action(
                    s0.iter().cloned().map(Some).collect(),
                    s1.iter().cloned().map(Some).collect(),
                );
                for c in &model.action_constraints {
                    if !holds(&c.pred, &st)? {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        };
        #[allow(
            clippy::mutable_key_type,
            reason = "values are immutable; their cached hashes preserve semantic equality"
        )]
        let mut classes: std::collections::HashMap<Value, usize> =
            std::collections::HashMap::new();
        let mut out = Self {
            roots: Vec::new(),
            reps: Vec::new(),
            successors: Vec::new(),
        };
        let mut class_of = |out: &mut Self, state: Vec<Value>| -> Result<usize, Failure> {
            let key = view_of(&state)?;
            if let Some(&c) = classes.get(&key) {
                return Ok(c);
            }
            if out.reps.len() >= SAFETY_QUOTIENT_CLASSES {
                return Err(Failure::Uncertified(format!(
                    "the VIEW has more than {SAFETY_QUOTIENT_CLASSES} classes to rebuild"
                )));
            }
            classes.insert(key, out.reps.len());
            out.reps.push(state);
            Ok(out.reps.len() - 1)
        };
        let mut initial = Vec::new();
        let mut incomplete = false;
        ev.init_states(&model.init_actions, &mut |s: &dive_eval::next::Successor<'_>| {
            match s.state.iter().cloned().collect::<Option<Vec<Value>>>() {
                Some(state) => {
                    initial.push(state);
                    dive_eval::next::Flow::Continue
                }
                None => {
                    incomplete = true;
                    dive_eval::next::Flow::Stop
                }
            }
        })
        .map_err(|e| poll().err().unwrap_or_else(|| {
            Failure::Uncertified(format!("rebuilding the VIEW classes: {e:?}"))
        }))?;
        if incomplete {
            return Err(Failure::Uncertified(
                "an initial state with an unassigned variable".into(),
            ));
        }
        for state in initial {
            poll()?;
            if !in_model(None, &state)? {
                continue;
            }
            let c = class_of(&mut out, state)?;
            if !out.roots.contains(&c) {
                out.roots.push(c);
            }
        }
        let mut next = 0;
        while next < out.reps.len() {
            poll()?;
            let s0 = out.reps[next].clone();
            let vals: dive_eval::next::StateVals =
                s0.iter().cloned().map(Some).collect::<Vec<_>>().into();
            let mut found = Vec::new();
            for (i, action) in model.actions.iter().enumerate() {
                let mut states = Vec::new();
                let mut incomplete = false;
                ev.next_states(action, &vals, 0, &mut |s: &dive_eval::next::Successor<'_>| {
                    match s.state.iter().cloned().collect::<Option<Vec<Value>>>() {
                        Some(state) => {
                            states.push(state);
                            dive_eval::next::Flow::Continue
                        }
                        None => {
                            incomplete = true;
                            dive_eval::next::Flow::Stop
                        }
                    }
                })
                .map_err(|e| {
                    poll().err().unwrap_or_else(|| {
                        Failure::Uncertified(format!("rebuilding the VIEW classes: {e:?}"))
                    })
                })?;
                if incomplete {
                    return Err(Failure::Uncertified(
                        "a successor with an unassigned variable".into(),
                    ));
                }
                for state in states {
                    if in_model(Some(&s0), &state)? {
                        let target = class_of(&mut out, state.clone())?;
                        found.push(Original {
                            action: Some(i),
                            state,
                            target,
                        });
                    }
                }
            }
            out.successors.push(found);
            next += 1;
        }
        Ok(out)
    }
}

impl Quotient for ExplicitQuotient {
    fn vertices(&self) -> usize {
        self.reps.len()
    }

    fn roots(&self) -> Vec<usize> {
        self.roots.clone()
    }

    fn representative(&mut self, vertex: usize) -> Result<Vec<Value>, String> {
        self.reps
            .get(vertex)
            .cloned()
            .ok_or_else(|| format!("class {vertex} has no representative"))
    }

    fn successors(&mut self, vertex: usize) -> Result<Vec<Original>, String> {
        self.successors
            .get(vertex)
            .cloned()
            .ok_or_else(|| format!("class {vertex} has no successors"))
    }
}
