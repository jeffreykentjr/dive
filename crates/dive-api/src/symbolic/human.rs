//! Human rendering of one symbolic check. Counterexample states use
//! the same value reader as replay and the same state printer as Core.

use std::fmt::Write as _;

use dive_symbolic::{Json, Row};
use dive_trace::{Ending, TraceDoc};
use dive_value::{Ctx, Interner};

use super::validate::to_value;

/// Print a symbolic report, including the concrete behavior when present.
/// A saved trace is identified by path and is never read back from disk.
///
/// ```
/// use dive_api::symbolic::{Row, render_human};
/// let mut row = Row::new();
/// row.insert("verdict", "unsupported").insert("reason", "infinite set");
/// assert!(render_human(&row).contains("infinite set"));
/// ```
#[must_use]
pub fn render_human(row: &Row) -> String {
    let text = |key| row.get(key).and_then(Json::as_str);
    let mut out = String::new();
    let strategy = text("strategy").unwrap_or("symbolic");
    let _ = write!(out, "dive check");
    if let Some(module) = text("module") {
        let _ = write!(out, " {module}");
    }
    let _ = write!(out, " ({strategy}");
    if let Some(profile) = text("profile") {
        let _ = write!(out, ", profile {profile}");
    }
    let _ = writeln!(
        out,
        ")\nResult: {}",
        text("verdict")
            .or_else(|| text("proof"))
            .unwrap_or("no verdict")
    );
    if let Some(reason) = text("reason") {
        let _ = writeln!(out, "{reason}");
    }
    for (key, label) in [
        ("witness_strategy", "Found by"),
        ("candidate", "Candidate"),
        ("property", "Property"),
        ("constants", "Constants"),
        ("not_applied", "Not applied"),
        ("model_proved", "Model proved"),
        ("filtered", "Filtered search"),
        ("transition_filter", "Transition filter"),
        ("invariant_filter", "Invariant filter"),
        ("initial_branches", "Initial branches"),
        ("next_branches", "Next branches"),
        ("invariant_names", "Invariant names"),
        ("last_selected_step", "Last selected step"),
        ("skipped_transitions", "Skipped transition choices"),
        ("skipped_invariants", "Skipped invariant checks"),
        ("receipt_rechecked", "Receipt rechecked"),
        ("depth", "Depth"),
        ("path_depth", "Path length"),
        ("generated", "States generated"),
        ("distinct", "Distinct states"),
        ("workers_used", "Workers used"),
        ("seed", "Seed"),
        ("failed_obligation", "Failed obligation"),
        ("witness_reason", "No failing state shown"),
    ] {
        if let Some(value) = row.get(key).filter(|value| **value != Json::Null) {
            let _ = writeln!(out, "{label}: {}", display(value));
        }
    }
    if let Some(Json::Array(bounds)) = row.get("completed_bounds") {
        for bound in bounds {
            let field = |key| bound.get(key).map(display).unwrap_or_default();
            let _ = writeln!(
                out,
                "Bound {}: {} admitted states, executions {}, bad prefix {}",
                field("path_bound"),
                field("admitted_states"),
                field("executions"),
                field("bad_prefix")
            );
        }
    }
    if let Some(temporal) = row.get("temporal_bound") {
        let names: Vec<_> = match temporal.get("properties") {
            Some(Json::Array(names)) => names.iter().filter_map(Json::as_str).collect(),
            _ => Vec::new(),
        };
        let _ = writeln!(
            out,
            "Temporal properties, no violation within {} steps: {}",
            temporal.get("path_bound").map(display).unwrap_or_default(),
            names.join(", ")
        );
    }
    let ctx = if text("profile") == Some("tlc") {
        dive_eval::Options::tlc().ctx
    } else {
        dive_eval::Options::dive().ctx
    };
    if let Err(error) = shown(&mut out, row, ctx) {
        let _ = writeln!(out, "Cannot display trace: {error}");
    }
    for (key, label) in [
        ("trace_file", "Counterexample"),
        ("example_trace_file", "Example"),
        ("counterexample_files", "Counterexample files"),
        ("run_dir_error", "Cannot write counterexample files"),
    ] {
        if let Some(value) = row.get(key) {
            let _ = writeln!(out, "{label}: {}", display(value));
        }
    }
    if row.get("trace_validated").and_then(Json::as_bool) == Some(true) {
        out.push_str("Trace validated.\n");
    }
    out
}

fn display(value: &Json) -> String {
    match value {
        Json::Str(text) => text.clone(),
        _ => dive_symbolic::pyjson::dumps(value).unwrap_or_else(|e| e.to_string()),
    }
}

/// Every behavior and failing state the row holds.
fn shown(out: &mut String, row: &Row, ctx: Ctx) -> Result<(), String> {
    match (row.get("counterexamples"), row.get("trace")) {
        // The first of several is also the row's `trace`.
        (Some(Json::Array(found)), _) if found.len() > 1 => {
            for (index, trace) in found.iter().enumerate() {
                let _ = writeln!(out, "Counterexample {} of {}", index + 1, found.len());
                behavior(out, trace, ctx)?;
            }
        }
        (_, Some(trace)) => behavior(out, trace, ctx)?,
        _ => {
            if let Some(ending) = row.get("ending") {
                let _ = writeln!(out, "Ending: {}", display(ending));
            }
        }
    }
    if let Some(trace) = row.get("example_trace") {
        out.push_str(if row.get("seed").is_some() {
            "The sampled path is:\n"
        } else {
            "An example behavior is:\n"
        });
        states(out, &document(trace)?, "<Initial predicate>", ctx)?;
    }
    if let Some(Json::Array(found)) = row.get("states") {
        induction(out, row, found, ctx)?;
    }
    Ok(())
}

fn document(trace: &Json) -> Result<TraceDoc, String> {
    TraceDoc::from_json(&to_value(trace)?)
}

/// The state or step that fails an induction obligation. Unless `Init`
/// admits it, nothing says that a behavior reaches it.
fn induction(out: &mut String, row: &Row, found: &[Json], ctx: Ctx) -> Result<(), String> {
    const UNREACHABLE: &str = "It may be unreachable, so it is not a counterexample.";
    let text = |key| row.get(key).and_then(Json::as_str).unwrap_or_default();
    let failed = text("failed_predicate");
    let assumed = match text("candidate") {
        "" => "the invariants",
        name => name,
    };
    let first = match text("obligation") {
        "initiation" | "initial-safety" => {
            let _ = writeln!(
                out,
                "Induction fails: {failed} is false in an initial state."
            );
            "<Initial predicate>"
        }
        "deadlock" => {
            let _ = writeln!(
                out,
                "Induction fails: this state satisfies {assumed} and has no successor. \
                 {UNREACHABLE}"
            );
            "<assumed state>"
        }
        "implication" => {
            let _ = writeln!(
                out,
                "Induction fails: this state satisfies {assumed} but not {failed}. {UNREACHABLE}"
            );
            "<assumed state>"
        }
        _ => {
            let _ = writeln!(
                out,
                "Induction fails: a step from this state, which satisfies {assumed}, breaks \
                 {failed}. {UNREACHABLE}"
            );
            "<assumed state>"
        }
    };
    let variables = match found.first().and_then(|state| state.get("values")) {
        Some(Json::Object(values)) => values
            .keys()
            .map(|name| Json::from(name.as_str()))
            .collect(),
        _ => return Err("an induction state without values".to_owned()),
    };
    let doc = document(&Json::object([
        ("format", Json::from(dive_symbolic::formats::TRACE)),
        (
            "version",
            Json::from(u64::from(dive_symbolic::formats::TRACE_VERSION)),
        ),
        ("variables", Json::Array(variables)),
        ("states", Json::Array(found.to_vec())),
        ("ending", Json::object([("kind", Json::from("behavior"))])),
    ]))?;
    states(out, &doc, first, ctx)?;
    if let Some(action) = row.get("action").and_then(Json::as_str) {
        let _ = writeln!(out, "Failing action: {action}");
    }
    Ok(())
}

fn behavior(out: &mut String, trace: &Json, ctx: Ctx) -> Result<(), String> {
    let doc = document(trace)?;
    match doc.ending.as_ref() {
        Some(Ending::Invariant(name)) => {
            let _ = writeln!(out, "Error: Invariant {name} is violated.");
        }
        Some(Ending::Property(name) | Ending::BadPrefix(name)) => {
            let _ = writeln!(out, "Error: Property {name} is violated.");
        }
        Some(Ending::Deadlock) => out.push_str("Error: Deadlock reached.\n"),
        Some(Ending::Stuttering | Ending::Lasso { .. }) => {
            let _ = writeln!(
                out,
                "Error: Temporal properties violated: {}",
                doc.properties.join(", ")
            );
        }
        _ => {}
    }
    out.push_str("The behavior up to this point is:\n");
    states(out, &doc, "<Initial predicate>", ctx)?;
    match doc.ending {
        Some(Ending::Lasso { back_to }) => {
            let _ = writeln!(out, "Back to state {}", back_to.saturating_add(1));
        }
        Some(Ending::Stuttering) => out.push_str("Stuttering\n"),
        _ => {}
    }
    Ok(())
}

/// The states of `doc`, the first one labeled `first`.
fn states(out: &mut String, doc: &TraceDoc, first: &str, ctx: Ctx) -> Result<(), String> {
    let names = Interner::new();
    for (index, state) in doc.states.iter().enumerate() {
        let label = doc.labels.get(index).and_then(Option::as_ref).map_or_else(
            || {
                if index == 0 {
                    first
                } else {
                    "<unlabeled step>"
                }
            },
            |label| label.location.as_deref().unwrap_or(&label.name),
        );
        let _ = writeln!(out, "State {}: {label}", index + 1);
        let values = doc
            .variables
            .iter()
            .map(|name| {
                let value = state
                    .get(name)
                    .ok_or_else(|| format!("missing variable {name}"))?;
                dive_trace::value_json::from_json(value, &names, ctx)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let fields: Vec<_> = doc
            .variables
            .iter()
            .map(String::as_str)
            .zip(&values)
            .collect();
        let _ = writeln!(
            out,
            "{}",
            dive_value::print::format_state(&fields, ctx).map_err(|e| e.to_string())?
        );
    }
    Ok(())
}
