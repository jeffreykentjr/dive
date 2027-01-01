//! What a simulation found, as the text report prints it: the violation or
//! error with the behavior that leads to it.

use dive_eval::next::StateVals;
use dive_runtime::{CheckResult, Verdict};
use dive_sim::{Outcome, TemporalEnding, Trace};

use crate::behavior::{self, Step};

/// The behavior that decided a run. States and actions stay as the trace has
/// them until a text report asks for them.
#[derive(Debug)]
pub(crate) struct Found {
    /// The verdict, without a counterexample. `Success` for an evaluation
    /// error, which the report prints on a line of its own, and for a
    /// temporal property.
    result: CheckResult,
    /// How a temporal word goes on, and the properties false on it.
    temporal: Option<(TemporalEnding, Vec<String>)>,
    states: Vec<StateVals>,
    /// The action of each step, by its index in `labels`.
    actions: Vec<usize>,
    /// The label of each action of the model.
    labels: Vec<String>,
    /// The text of a last state that leaves a variable unassigned, and the
    /// action that leads to it.
    incomplete: Option<(String, usize)>,
    ctx: dive_value::Ctx,
}

impl Found {
    /// What `outcome` found on `trace`, the trace that decided it.
    pub(crate) fn new(
        model: &dive_model::Model,
        outcome: &Outcome,
        incomplete: Option<&(StateVals, usize)>,
        trace: &Trace,
    ) -> Self {
        let verdict = match outcome {
            Outcome::Violation {
                kind, name, code, ..
            } => {
                let property = name.clone().unwrap_or_default();
                match (*kind, *code) {
                    ("invariant", code) => Verdict::InvariantViolated {
                        property,
                        initial: code == 2107,
                    },
                    ("property", 2108) => Verdict::PropertyViolatedInitially { property },
                    ("property", _) => Verdict::ActionPropertyViolated { property },
                    ("deadlock", _) => Verdict::Deadlock,
                    _ => Verdict::Success,
                }
            }
            _ => Verdict::Success,
        };
        let options = dive_runtime::CheckOptions::dive(0);
        Self {
            result: crate::core_engine::result(verdict, &options, &model.ir),
            temporal: trace.temporal.clone(),
            states: trace.states.clone(),
            actions: trace.actions.clone(),
            labels: model
                .actions
                .iter()
                .map(|action| action.label().to_owned())
                .collect(),
            incomplete: incomplete
                .map(|(state, action)| (crate::core_ending::state_text(model, state), *action)),
            ctx: model.evaluator.options().ctx,
        }
    }

    fn step(&self, action: usize) -> Step {
        self.labels
            .get(action)
            .map_or(Step::Unknown, |label| Step::Action(label.clone()))
    }

    /// The error and the behavior, as `dive check` prints them.
    pub(crate) fn render(&self) -> String {
        let steps: Vec<_> = self.actions.iter().map(|&a| self.step(a)).collect();
        if let Some((ending, properties)) = &self.temporal {
            return self.temporal(ending, properties, &steps);
        }
        let mut states = behavior::trace_states(&self.states, &steps);
        if let Some((text, action)) = &self.incomplete {
            states.push(dive_runtime::TraceState {
                text: Some(text.clone()),
                ..behavior::trace_state(self.step(*action).label(), &[])
            });
        }
        if self.result.verdict == Verdict::Success {
            return format!(
                "Error: The behavior up to this point is:\n{}",
                dive_runtime::render_behavior(&self.result, &states, self.ctx)
            );
        }
        let mut result = self.result.clone();
        result.counterexample = Some(dive_runtime::Counterexample {
            states,
            ..Default::default()
        });
        dive_runtime::render_human(&result, self.ctx)
    }

    fn temporal(&self, ending: &TemporalEnding, properties: &[String], steps: &[Step]) -> String {
        let finite = || behavior::finite(&self.result, &self.states, steps, self.ctx);
        let (headline, states) = match ending {
            TemporalEnding::Lasso { back_to } => (
                behavior::temporal_headline(properties),
                behavior::lasso(&self.result, &self.states, steps, *back_to, None, self.ctx),
            ),
            TemporalEnding::Stuttering => (
                behavior::temporal_headline(properties),
                finite() + &behavior::stuttering(self.states.len()),
            ),
            TemporalEnding::BadPrefix(name) => (
                behavior::temporal_headline(std::slice::from_ref(name)),
                finite(),
            ),
        };
        format!("{headline}\n{states}")
    }
}
