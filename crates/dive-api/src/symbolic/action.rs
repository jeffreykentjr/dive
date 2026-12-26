//! Prepare a state, take exactly one step, and check the resulting state.

use std::path::Path;

use dive_symbolic::{Error, Status, path, pyjson};

use super::{
    ExportError, InputFormat, Profile, export, internal, io, profile_options, rejected, unsupported,
};
use crate::trace::{Ending, SpecModel, TraceDoc, TraceOptions, on_big_stack};

/// Tests all steps of `action` from `before` against `assertion` in their
/// **successor**. `constants` is configuration text with only assignments and
/// substitutions. `None` means every preparation could take a step and every
/// successor met the assertion. A counterexample is a validated deadlock or
/// a two-state behavior whose last state independently falsifies the assertion.
///
/// # Errors
/// An unreadable or rejected input, unsupported symbolic evaluation, empty
/// preparation, resource limit or failure to independently confirm a witness.
///
/// ```no_run
/// use dive_api::symbolic::{Profile, test_action};
/// let issue = test_action("Counter.tla".as_ref(), "", "Init", "Next", "Bound", Profile::Default)?;
/// assert!(issue.is_none());
/// # Ok::<(), dive_api::symbolic::ExportError>(())
/// ```
pub fn test_action(
    file: &Path,
    constants: &str,
    before: &str,
    action: &str,
    assertion: &str,
    profile: Profile,
) -> Result<Option<TraceDoc>, ExportError> {
    for name in [before, action, assertion] {
        if name.is_empty()
            || !name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '!'))
        {
            return Err(rejected(format!("expected an operator name, got {name:?}")));
        }
    }
    let reading = profile_options(profile).0;
    let mut cfg = dive_config::parse_with(constants, reading)
        .into_config()
        .ok_or_else(|| rejected("invalid single-action configuration"))?;
    cfg.constants.clear();
    cfg.model_values.clear();
    if cfg != dive_config::ModelConfig::default() {
        return Err(rejected(
            "a single-action configuration can only bind constants and definitions",
        ));
    }
    let analysis =
        dive_sema::analyze_file(file, &dive_sema::Options::default()).map_err(|e| io(file, &e))?;
    let roles = format!("INIT {before}\nNEXT {action}\n");
    let test = format!("{roles}INVARIANT {assertion}\n{constants}");
    let input = export(&analysis, &test, InputFormat::Safety, profile)?;
    // A postcondition can be false in the first state. Do not replay
    // it as a BFS invariant, which must hold before the reported failure.
    let replay = format!("{roles}{constants}");
    let options = TraceOptions {
        compat_tlc: profile == Profile::Tlc,
        ..TraceOptions::default()
    };
    let model = SpecModel::bind(
        &file.display().to_string(),
        &analysis,
        dive_config::parse_with(&replay, reading),
        &options,
    )
    .map_err(|e| unsupported(e.to_string()))?;
    // This command never suppresses an effect just because the
    // symbolic engine can compute the expression's Boolean result.
    let ev = &model.model().evaluator;
    for name in [before, action, assertion] {
        let id = model
            .model()
            .ir
            .root_def(name)
            .ok_or_else(|| rejected(format!("unknown test definition {name}")))?;
        let id = ev.redirected(id);
        if !ev.is_value_override(id)
            && (ev.impure_on_trace(id)
                || model
                    .model()
                    .ir
                    .def(id)
                    .effects
                    .intersects(dive_ir::Effects::IMPURE))
        {
            return Err(unsupported(format!(
                "single-action test needs a pure definition for {name}"
            )));
        }
    }
    let candidate = on_big_stack(|| path::test_action(&input, &dive_symbolic::Limits::default()))
        .map_err(|e| unsupported(e.to_string()))?
        .map_err(|e| symbolic_error(&e))?;
    let Some(trace) = candidate else {
        return Ok(None);
    };
    let json = pyjson::dumps(&trace.to_json()).map_err(|e| symbolic_error(&e))?;
    let value = serde_json::from_str(&json).map_err(|e| internal(e.to_string()))?;
    let doc = TraceDoc::from_json(&value).map_err(internal)?;
    confirm(&model, doc, assertion).map(Some)
}

fn confirm(model: &SpecModel, doc: TraceDoc, assertion: &str) -> Result<TraceDoc, ExportError> {
    match &doc.ending {
        Some(Ending::Deadlock) if doc.states.len() == 1 => {
            let report = model
                .try_validate(&doc)
                .map_err(|e| unsupported(e.to_string()))?;
            if !report.validation.is_valid() {
                return Err(unsupported(crate::trace::render_report(&report)));
            }
            Ok(doc)
        }
        Some(Ending::Invariant(name)) if name == assertion && doc.states.len() == 2 => {
            let behavior = doc.with_ending(Ending::Behavior);
            let (report, rows) = model
                .evaluate_from(&behavior, &[assertion], 1)
                .map_err(|e| unsupported(e.to_string()))?;
            if !report.validation.is_valid() {
                return Err(unsupported(crate::trace::render_report(&report)));
            }
            if rows.first().and_then(|row| row[assertion].as_bool()) != Some(false) {
                return Err(internal(
                    "independent replay did not falsify the assertion".to_owned(),
                ));
            }
            Ok(behavior)
        }
        _ => Err(internal("unexpected single-action witness".to_owned())),
    }
}

fn symbolic_error(e: &Error) -> ExportError {
    let message = e.to_string();
    match e.status() {
        Status::Unsupported => unsupported(message),
        Status::Stopped => ExportError::Limit { message },
        _ => internal(message),
    }
}
