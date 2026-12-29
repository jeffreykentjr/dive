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

/// No request holds a table, so the first branch has no value. It counts only
/// where a request to write is ready.
#[test]
fn a_branch_without_a_value_counts_only_where_reached() -> Checked {
    let module = |ready: &str| {
        format!(
            "---- MODULE Model ----\nEXTENDS Integers\nVARIABLES request, ready, table\n\
             TypeInvariant == /\\ request \\in [op : {{\"read\", \"write\"}}]\n                 \
             /\\ ready \\in BOOLEAN\n                 \
             /\\ table \\in [{{\"a\", \"b\"}} -> 0..1]\n\
             Init == /\\ request = [op |-> \"read\"]\n        \
             /\\ ready = FALSE\n        \
             /\\ table = [i \\in {{\"a\", \"b\"}} |-> 0]\n\
             Next == /\\ \\/ request' = [op |-> \"read\"] /\\ ready' = TRUE\n           \
             \\/ request' = [op |-> \"write\"] /\\ ready' = {ready}\n        \
             /\\ table' = IF request.op = \"write\" /\\ ready THEN request.table\n                   \
             ELSE [table EXCEPT !.a = 1]\n====\n"
        )
    };
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nCHECK_DEADLOCK FALSE\n";
    let (core, status, row) = symbolic_golden::inline("no-branch", &module("FALSE"), config)?;
    assert_eq!(core["verdict"], "success", "{core}");
    assert_eq!(status, Status::Success, "{row:?}");
    let (core, status, row) = symbolic_golden::inline("no-branch-met", &module("TRUE"), config)?;
    assert_ne!(core["verdict"], "success", "{core}");
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}
