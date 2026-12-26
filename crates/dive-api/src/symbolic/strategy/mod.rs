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
    if dive_runtime::admission::effectful(model) {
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
