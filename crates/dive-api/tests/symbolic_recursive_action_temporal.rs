//! A temporal property under a recursive `Next`: a violation replays, and
//! what replay cannot check is refused by name.

use dive_api::symbolic::{Json, Status, Strategy};

use crate::symbolic_golden::{self, Checked};

const CORPUS: &str = "recursive-action-temporal";

#[test]
fn the_symbolic_search_matches_tlc() -> Checked {
    for (name, verdict) in [
        ("RecursiveStep", "liveness-violation"),
        ("RecursiveStepHolds", "success"),
        ("RecursiveStepOperator", "liveness-violation"),
    ] {
        let golden = symbolic_golden::golden(CORPUS, name)?;
        assert_eq!(golden["verdict"], verdict, "{name}");
        for tlc in [false, true] {
            let (status, row) = symbolic_golden::check(CORPUS, name, Strategy::Symbolic, tlc)?;
            if verdict == "success" {
                assert_eq!(status, Status::Success, "{name}: {row:?}");
                continue;
            }
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::Bool(true)),
                "{name}: {row:?}"
            );
        }
    }
    Ok(())
}

/// A printing `Next` is no function of its step, recursive or not. The twin
/// property holds, so it needs no replay.
#[test]
fn a_violation_that_replay_cannot_check_is_refused_by_name() -> Checked {
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nPROPERTY Live\n";
    for (label, next) in [("recursive", "A(1)"), ("plain", "PrintT(x) /\\ x' = 0")] {
        for (live, expected) in [
            ("<>(x = 1)", Status::Unsupported),
            ("<>[](x = 0)", Status::Success),
        ] {
            let module = format!(
                "---- MODULE Model ----\nEXTENDS Naturals, TLC\nVARIABLE x\nRECURSIVE A(_)\n\
                 A(k) == IF k = 0 THEN PrintT(x) /\\ x' = 0 ELSE A(k - 1)\n\
                 Init == x = 0\nNext == {next}\nTypeOK == x \\in 0..1\nLive == {live}\n====\n"
            );
            let name = format!("printing-{label}-{expected:?}");
            let (_, status, row) = symbolic_golden::inline(&name, &module, config)?;
            assert_eq!(status, expected, "{name}: {row:?}");
            if status == Status::Unsupported {
                let reason = row.get("reason").and_then(Json::as_str);
                assert!(
                    reason.is_some_and(
                        |text| text.starts_with("the search found a counterexample to Live")
                    ),
                    "{name}: {row:?}"
                );
            }
        }
    }
    Ok(())
}
