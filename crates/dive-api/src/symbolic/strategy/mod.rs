//! One file per strategy. [`check`](super::check) dispatches to them; each
//! is filled by the slice that ports its strategy.

pub(super) mod auto;
pub(super) mod compiled;
pub(super) mod finite_induction;
pub(super) mod occupancy;
pub(super) mod path;
pub(super) mod property;
pub(super) mod smt;
pub(super) mod symbolic;

/// A refusal may be a failed premise. Check the source assumptions in order
/// with Core before reporting it. Only a false premise or an actual evaluation
/// error decides the check. A limit or missing feature cannot turn a refusal
/// into a violation.
fn assumption(
    bound: &super::BoundInput,
    error: &dive_symbolic::Error,
) -> Option<dive_symbolic::Row> {
    use dive_eval::{AssumptionOutcome, ErrorClass};

    if !error.is_unsupported() {
        return None;
    }
    let model = bound.assumptions.as_deref()?;
    if bound.effectful {
        return None;
    }
    let (class, message) = match model.check_assumptions() {
        AssumptionOutcome::False { message, def, .. } => {
            // Core can report false where TLC rejects a comparison, such
            // as a mixed set against the empty set. Require both evaluators
            // to have reached the same false premise.
            let dive_symbolic::Error::FalseAssumption { index, .. } = error else {
                return None;
            };
            if model.assumptions.get(*index) != Some(&def) {
                return None;
            }
            ("TLC_ASSUMPTION_FALSE", message)
        }
        AssumptionOutcome::Error { error, message, .. } if error.class() == ErrorClass::Eval => {
            // Core's source evaluator currently parses only decimal
            // numerals. A valid base-prefixed literal can fail there.
            if model.ir.nodes().iter().any(
                |node| matches!(&node.expr, dive_ir::Expr::Num(text) if text.starts_with('\\')),
            ) {
                return None;
            }
            ("TLC_ASSUMPTION_EVALUATION_ERROR", message)
        }
        _ => return None,
    };
    let mut row = dive_symbolic::Row::new();
    row.insert("verdict", "assumption-failure")
        .insert("error_class", class)
        .insert("reason", message);
    Some(row)
}

/// A confirmed error with any independently validated word. The
/// strategy controls publication because compiled traces are staged.
struct Diagnostic {
    row: dive_symbolic::Row,
    trace: Option<dive_symbolic::Json>,
}

fn diagnosis(
    request: &super::CheckRequest,
    revision: &super::Revision,
    bound: &super::BoundInput,
    error: &dive_symbolic::Error,
    watch: &super::budget::Watch,
    first: bool,
) -> Result<Option<dive_symbolic::Row>, dive_symbolic::Error> {
    if let Some(row) = assumption(bound, error) {
        return Ok(Some(row));
    }
    let Some(Diagnostic { mut row, trace }) = confirmation(request, revision, bound, error, watch)?
    else {
        return Ok(None);
    };
    if let Some(trace) = trace {
        // Only the first counterexample owns the session's trace file.
        if first {
            property::publish(request, &mut row, trace)?;
        } else {
            row.validated(None, trace);
        }
    }
    Ok(Some(row))
}

/// Only a partial operator met in a reached layer can ask Core to confirm
/// the failure. Keep the original refusal unless the source model shows
/// an evaluation error at that layer, independently replayed where TLC
/// provides a trace. Never infer an outcome from an operator's message.
fn confirmation(
    request: &super::CheckRequest,
    revision: &super::Revision,
    bound: &super::BoundInput,
    error: &dive_symbolic::Error,
    watch: &super::budget::Watch,
) -> Result<Option<Diagnostic>, dive_symbolic::Error> {
    use dive_symbolic::{Error, Mode, Row};
    let Error::ReachedPartial { reason, depth } = error else {
        return Ok(None);
    };
    if (bound.effectful && !bound.print_only)
        || bound.input.symmetry.is_some()
        || bound
            .input
            .invariants
            .iter()
            .any(|inv| inv.name == super::VIEW_OBLIGATION)
        || (request.revisions.len() != 1 && !matches!(request.strategy, super::Strategy::Symbolic))
        || request.mode != Mode::Search
        || request.verify_predicate.is_some()
        || request.refine_domains
    {
        return Ok(None);
    }
    watch.limits().check()?;
    let report = match super::core_search::reached_error(
        revision,
        request.profile(),
        request.budget.cancel.clone(),
        *depth,
        bound.print_only,
    ) {
        Ok(Some(report)) => report,
        Ok(None) | Err(Error::Refusal(_)) => return Ok(None),
        Err(error) => return Err(error),
    };
    watch.limits().check()?;
    let mut row = Row::new();
    row.insert("verdict", super::validate::from_value(&report["verdict"]))
        .insert("reason", reason.as_str())
        .insert("message", super::validate::from_value(&report["message"]))
        .insert(
            "tlc_code",
            super::validate::from_value(&report["tlc"]["code"]),
        )
        .insert(
            "tlc_exit_status",
            super::validate::from_value(&report["tlc"]["exit_status"]),
        )
        .insert(
            "error_class",
            super::validate::from_value(&report["tlc"]["name"]),
        );
    for (name, key) in [
        ("depth", "depth"),
        ("distinct", "distinct"),
        ("generated", "generated"),
        ("left_on_queue", "left_on_queue"),
    ] {
        if let Some(value) = report["statistics"][key].as_u64() {
            row.insert(name, value);
        }
    }
    let trace = report["counterexample"]
        .get("trace")
        .filter(|word| !word.is_null())
        .map(|trace| {
            row.insert("ending", super::validate::from_value(&trace["ending"]));
            super::validate::from_value(trace)
        });
    Ok(Some(Diagnostic { row, trace }))
}
