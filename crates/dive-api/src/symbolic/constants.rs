//! A model with no behavior: only `ASSUME`s to evaluate.
//!
//! A configuration that names no `INIT`, `NEXT`, `SPECIFICATION`,
//! invariant or property leaves TLC nothing to explore: it evaluates the
//! assumptions and succeeds with no states. There is no state space to
//! encode, so the symbolic strategies hand the question to `dive check`'s
//! evaluator and report its answer as a symbolic row (#2068). Anything
//! other than success or a failed assumption is left to the strategy that
//! was asked for.

use std::time::Instant;

use dive_symbolic::{Json, Mode, Row, formats};

use super::budget::Output;
use super::request::{CheckRequest, Outcome, Revision, Status, Strategy};
use super::strategy::symbolic::printed;
use crate::{BudgetSetting, ExitConvention};

/// TLC's `EC.ExitStatus.VIOLATION_ASSUMPTION`.
const TLC_ASSUMPTION: u8 = 10;

/// The outcome of `request` when its model has no behavior.
pub(super) fn run(request: &CheckRequest, out: Output<'_>) -> Option<Outcome> {
    let started = Instant::now();
    let asked = matches!(
        request.strategy,
        Strategy::Auto { .. }
            | Strategy::Compiled { .. }
            | Strategy::Symbolic
            | Strategy::SymbolicPath { .. }
    );
    let [revision] = request.revisions.as_slice() else {
        return None;
    };
    // A path receipt is read or written only by the path strategy.
    let receipt = matches!(&request.strategy, Strategy::SymbolicPath { receipt, .. }
        if receipt.write.is_some() || receipt.verify.is_some());
    if !asked
        || request.simulation_seed.is_some()
        || request.max_error.is_some()
        || receipt
        || request.mode != Mode::Search
        || request.trace.is_some()
        || request.write_predicate.is_some()
        || request.verify_predicate.is_some()
        || !behaviorless(request, revision)
    {
        return None;
    }
    let check = crate::CheckRequest {
        file: revision.module.clone(),
        library_paths: revision.library_paths.clone(),
        module_paths: revision.module_paths.clone(),
        no_deadlock: revision.no_deadlock,
        config: Some(revision.config.clone()),
        predicates: revision.predicates.clone(),
        compat_tlc: request.compat_tlc,
        // The run's supervisor watches its limits and stops this check.
        cancel: request.budget.cancel.clone(),
        time_limit: BudgetSetting::Unlimited,
        max_memory: BudgetSetting::Unlimited,
        ..crate::CheckRequest::default()
    };
    // An unreadable input is reported by the strategy, as for any model.
    let Ok(report) = crate::check_file(&check) else {
        return None;
    };
    let document = report.to_json();
    let mut row = Row::new();
    super::core_search::mark(&mut row);
    // TLC ends a false assumption and one that fails to evaluate alike.
    let failed_assumption = report.exit_code_for(ExitConvention::Tlc) == TLC_ASSUMPTION;
    let status = match report.verdict() {
        "success" => {
            row.insert("verdict", "success")
                .insert("distinct", 0_u64)
                .insert("generated", 0_u64)
                .insert("depth", 0_u64)
                .insert("invariants", Json::Array(Vec::new()));
            Status::Success
        }
        _ if failed_assumption => {
            row.insert("verdict", "assumption-failure");
            if let Some(message) = document["message"].as_str() {
                row.insert("reason", message);
            }
            Status::Violation
        }
        _ => return None,
    };
    // Replaying an evaluated constant or assumption uses Core's seed and,
    // when it read JavaTime, the recorded clock value.
    for key in ["seed", "java_time"] {
        if let Some(value) = document["options"][key].as_i64() {
            row.insert(key, value);
        }
    }
    // What the assumptions printed.
    let output: Vec<Json> = document["output"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|line| line.as_str().map(Json::from))
        .collect();
    if !output.is_empty() {
        row.insert("output", Json::Array(output));
    }
    row.envelope(
        formats::REPORT,
        &printed(0, &revision.module),
        &printed(0, &revision.config),
    )
    .seconds(started.elapsed().as_secs_f64());
    Some(out.answer(row, status))
}

/// Whether the configuration names nothing to explore. A file that cannot
/// be read or parsed is left to the strategy.
fn behaviorless(request: &CheckRequest, revision: &Revision) -> bool {
    let (reading, _) = super::profile_options(request.profile());
    revision
        .config_text()
        .ok()
        .and_then(|text| dive_config::parse_with(&text, reading).into_config())
        .is_some_and(|cfg| {
            cfg.init.is_none()
                && cfg.next.is_none()
                && cfg.specification.is_none()
                && cfg.invariants.is_empty()
                && cfg.properties.is_empty()
        })
}
