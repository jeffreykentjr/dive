//! A `CHOOSE` without a witness that an earlier disjunct keeps from being
//! read, in an `ASSUME` and an invariant, against TLC goldens.

use std::path::Path;

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, ProofKey, Row, Status, Strategy};

use crate::symbolic_golden::{Checked, evaluation, number, paths};

/// TLC's result, and each strategy's status and row in both profiles.
type Graded = (serde_json::Value, Vec<(String, Status, Row)>);

fn graded(config: &str) -> Result<Graded, Box<dyn std::error::Error>> {
    let conformance = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let model = "symbolic-choose-dead/specifications/ChooseDead";
    let golden: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(
        conformance
            .join("golden/tlc-2026.10.06.014338")
            .join(model)
            .join(format!("{config}.cfg.json")),
    )?)?;
    let folder = conformance.join("corpus").join(model);
    let mut found = Vec::new();
    for compat_tlc in [false, true] {
        for strategy in [Strategy::Symbolic, paths(), Strategy::compiled(1)] {
            let label = format!("{config} {strategy:?} compat={compat_tlc}");
            let mut request = CheckRequest::new(
                folder.join("ChooseDead.tla"),
                folder.join(format!("{config}.cfg")),
                strategy,
            );
            request.proof_key = ProofKey::None;
            request.compat_tlc = compat_tlc;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            let Outcome::Done(status) = outcome else {
                return Err(format!("{label}: {outcome:?}").into());
            };
            found.push((label, status, rows.pop().ok_or("no row")?));
        }
    }
    Ok((golden["result"].clone(), found))
}

fn verdict(row: &Row) -> Option<&str> {
    row.get("verdict").and_then(Json::as_str)
}

#[test]
fn a_choice_no_state_reads_does_not_stop_the_check() -> Checked {
    let (tlc, found) = graded("Found")?;
    assert_eq!(tlc["verdict"], "success");
    for (label, status, row) in found {
        assert_eq!(status, Status::Success, "{label}: {row:?}");
        if verdict(&row) == Some("bounded-safe") {
            continue;
        }
        for (ours, theirs) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
            ("depth", "depth"),
        ] {
            let expected = tlc["counts"][theirs].as_u64();
            assert_eq!(number(&row, ours), expected, "{label} {ours}: {row:?}");
        }
    }
    Ok(())
}

#[test]
fn a_false_formula_over_the_same_choice_is_reported() -> Checked {
    let (tlc, found) = graded("Missed")?;
    assert_eq!(tlc["verdict"], "safety-violation");
    assert_eq!(tlc["violated_property"], "Missed");
    for (label, status, row) in found {
        assert_eq!(status, Status::Violation, "{label}: {row:?}");
        assert_eq!(verdict(&row), Some("invariant-violation"), "{label}");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    }
    let (tlc, found) = graded("FalseAssume")?;
    assert_eq!(tlc["exit_code"], 10);
    for (label, status, row) in found {
        assert_eq!(status, Status::Violation, "{label}: {row:?}");
        assert_eq!(verdict(&row), Some("assumption-failure"), "{label}");
    }
    Ok(())
}

#[test]
fn a_choice_a_state_reads_is_an_error() -> Checked {
    let (tlc, found) = graded("Read")?;
    assert_eq!(tlc["verdict"], "evaluation-error");
    let exit = tlc["exit_code"].as_u64().ok_or("no exit code")?;
    for (_, status, row) in found {
        evaluation(status, &row, exit, true);
    }
    Ok(())
}
