//! An action property is read only on the steps an action takes.

use dive_api::symbolic::{Json, Status, Strategy};

use crate::symbolic_golden::{self, Checked};

const CORPUS: &str = "symbolic-step-guard";

#[test]
fn a_property_needs_a_value_only_on_the_steps_taken() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, &["StepGuard"])?;
    symbolic_golden::paths_match_tlc(CORPUS, &["StepGuard"])?;
    for strategy in [
        Strategy::Symbolic,
        symbolic_golden::paths(),
        Strategy::compiled(1),
    ] {
        let (status, row) =
            symbolic_golden::check(CORPUS, "StepGuardViolated", strategy.clone(), false)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        let verdict = row.get("verdict").and_then(Json::as_str);
        assert_eq!(verdict, Some("action-property-violation"), "{row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    }
    let (status, row) = symbolic_golden::check(CORPUS, "StepGuard", Strategy::compiled(1), false)?;
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}
