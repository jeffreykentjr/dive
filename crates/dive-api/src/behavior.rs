//! The behavior of a counterexample in a text report, for the results that
//! `dive_runtime::render_human` does not print itself: a temporal word of
//! `dive check`, and what `dive simulate` found. The states go through
//! `dive_runtime::render_behavior`, as an invariant violation's do.

use std::fmt::Write as _;

use dive_eval::next::{Flow, StateVals};
use dive_runtime::{CheckResult, TraceState};
use dive_value::Ctx;

/// The label of the first state.
const INITIAL: &str = "<Initial predicate>";

/// What a report says about one step of a behavior. It supports no claim of
/// its own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    /// The action that takes it, as TLC labels it.
    Action(String),
    /// The state does not change and no action is taken.
    Stuttering,
    /// No action was found that takes it.
    Unknown,
}

impl Step {
    /// The text after the state's number.
    pub(crate) fn label(&self) -> &str {
        match self {
            Self::Action(label) => label,
            Self::Stuttering => "Stuttering",
            Self::Unknown => "<unlabeled step>",
        }
    }

    /// The first action of the model that takes `from` to `to`.
    pub(crate) fn find(model: &dive_model::Model, from: &StateVals, to: &StateVals) -> Self {
        // The run has already printed what these evaluations print.
        let _printed = dive_eval::capture::PrintCapture::start();
        for action in &model.actions {
            let mut found = false;
            // An action without a value here is not the one that was taken.
            let _ = model
                .evaluator
                .next_states(action, from, 0, &mut |successor| {
                    found = successor.state == to.as_ref();
                    if found { Flow::Stop } else { Flow::Continue }
                });
            if found {
                return Self::Action(action.label().to_owned());
            }
        }
        if from == to {
            Self::Stuttering
        } else {
            Self::Unknown
        }
    }
}

/// The headline of a violation of the temporal properties `names`.
pub(crate) fn temporal_headline(names: &[String]) -> String {
    let list = property_names(names);
    if names.len() == 1 {
        format!("Temporal property {list} was violated.")
    } else {
        format!("Temporal properties {list} were violated.")
    }
}

/// Pinned TLC `MP::TLC_TEMPORAL_PROPERTY_VIOLATED` names the properties false
/// on the actual printed word, in configured order.
pub(crate) fn property_names(names: &[String]) -> String {
    match names.split_last() {
        None => String::new(),
        Some((last, [])) => last.clone(),
        Some((last, [first])) => format!("{first} and {last}"),
        Some((last, rest)) => format!("{}, and {last}", rest.join(", ")),
    }
}

/// `states`, each with the step into it: `steps[k]` leads from state `k` to
/// the next one.
pub(crate) fn finite(
    result: &CheckResult,
    states: &[StateVals],
    steps: &[Step],
    ctx: Ctx,
) -> String {
    dive_runtime::render_behavior(result, &trace_states(states, steps), ctx)
}

/// `states` with the labels of the `steps` between them.
pub(crate) fn trace_states(states: &[StateVals], steps: &[Step]) -> Vec<TraceState> {
    states
        .iter()
        .enumerate()
        .map(|(i, state)| {
            let label = i.checked_sub(1).map_or(INITIAL, |step| {
                steps.get(step).unwrap_or(&Step::Unknown).label()
            });
            trace_state(label, state)
        })
        .collect()
}

/// A lasso as TLC prints it: its states, then how it goes on forever. The
/// last of `steps` closes the loop on `states[back_to]`, or on `view_closing`,
/// a state with the same `VIEW`.
pub(crate) fn lasso(
    result: &CheckResult,
    states: &[StateVals],
    steps: &[Step],
    back_to: usize,
    view_closing: Option<&StateVals>,
    ctx: Ctx,
) -> String {
    if steps
        .get(back_to..)
        .is_some_and(|lap| !lap.is_empty() && lap.iter().all(|step| *step == Step::Stuttering))
    {
        // The states that the last ones only repeat say nothing more.
        let moves = steps
            .iter()
            .rposition(|step| *step != Step::Stuttering)
            .map_or(0, |step| step + 1);
        let states = states.get(..=moves).unwrap_or(states);
        return finite(result, states, steps, ctx) + &stuttering(states.len());
    }
    let mut out = finite(result, states, steps, ctx);
    let closing = steps.last().unwrap_or(&Step::Unknown).label();
    let target = back_to + 1;
    if let Some(state) = view_closing {
        let _ = writeln!(
            out,
            "Then a state with the VIEW of state {target}: {closing}"
        );
        let state = trace_state(closing, state);
        let _ = writeln!(
            out,
            "{}",
            dive_runtime::format_trace_state(result, &state, ctx)
        );
        let _ = writeln!(out, "Back to state {target}.");
    } else {
        let _ = writeln!(out, "Back to state {target}: {closing}");
    }
    out
}

/// The line after `states` states, the last of which repeats forever.
pub(crate) fn stuttering(states: usize) -> String {
    format!("State {}: Stuttering\n", states + 1)
}

/// A complete state with its label.
pub(crate) fn trace_state(label: &str, state: &[Option<dive_value::Value>]) -> TraceState {
    TraceState {
        label: label.to_owned(),
        action: None,
        values: state.iter().flatten().cloned().collect(),
        text: None,
        partial: None,
        draws: Vec::new(),
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "test setup")]
mod tests {
    use super::*;

    /// A word whose last states only repeat ends with one line for them all.
    #[test]
    fn repeated_states_at_the_end_are_one_stuttering_line() {
        let analysis = dive_sema::analyze_source(
            "M.tla",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\n====\n",
            &dive_sema::Options::default(),
        );
        let ir = dive_ir::lower(&analysis).expect("IR");
        let result = dive_runtime::bare(
            dive_runtime::Verdict::Success,
            &dive_runtime::CheckOptions::tlc(0, 0),
            &ir,
        );
        let state = |x| -> StateVals { vec![Some(dive_value::Value::Bool(x))].into() };
        let ctx = dive_runtime::CheckOptions::tlc(0, 0).eval.ctx;
        let word = [state(false), state(true), state(true)];
        let steps = [Step::Unknown, Step::Stuttering, Step::Stuttering];
        let text = lasso(&result, &word, &steps, 2, None, ctx);
        assert_eq!(text.matches("Stuttering").count(), 1, "{text}");
        assert!(
            text.ends_with("x = TRUE\n\nState 3: Stuttering\n"),
            "{text}"
        );
        let still = [Step::Stuttering, Step::Stuttering, Step::Stuttering];
        let text = lasso(&result, &word[1..], &still[1..], 1, None, ctx);
        assert!(
            text.ends_with("x = TRUE\n\nState 2: Stuttering\n"),
            "{text}"
        );
    }
}
