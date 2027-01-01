//! TLC normalizes the temporal properties before it evaluates any ASSUME. A
//! normalization with no solutions is TLC's start-up tautology error (2253,
//! exit 77), which Core reports rather than a false ASSUME that TLC never
//! reaches. A false ASSUME with no such error still reports
//! TLC's assumption failure (2104).
use dive_api::{CheckRequest, ExitConvention};
use std::path::PathBuf;

fn spec(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
        "../../conformance/corpus/temporal-demand-primary-probes/specifications/{name}/{name}.tla"
    ))
}

fn check(file: PathBuf, compat_tlc: bool, workers: usize) -> dive_api::CheckReport {
    let report = dive_api::check_file(&CheckRequest {
        file,
        compat_tlc,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    });
    match report {
        Ok(report) => report,
        Err(error) => unreachable!("well-formed request: {error}"),
    }
}

#[test]
fn a_startup_tautology_is_reported_before_a_false_assume() {
    for name in [
        "TautologyBeforeFalseAssume",
        "StartupRoleSplitBeforeFalseAssume",
    ] {
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let report = check(spec(name), compat_tlc, workers);
                let json = report.to_json();
                let at = format!("{name} compat={compat_tlc} workers={workers}: {json}");
                assert_eq!(json["verdict"], "evaluation-error", "{at}");
                assert_eq!(json["tlc"]["code"], 2253, "{at}");
                assert_eq!(json["tlc"]["name"], "TLC_LIVE_FORMULA_TAUTOLOGY", "{at}");
                // The formula is at fault, not an expression in it.
                assert_eq!(json["cause"]["code"], 2253, "{at}");
                assert_eq!(json["cause"]["name"], "TLC_LIVE_FORMULA_TAUTOLOGY", "{at}");
                assert!(json["cause"]["location"].is_null(), "{at}");
                assert!(json["counterexample"].is_null(), "{at}");
                assert_eq!(report.exit_code_for(ExitConvention::Tlc), 77, "{at}");
            }
        }
    }
}

#[test]
fn a_false_assume_without_a_startup_tautology_still_reports_2104() {
    let dir =
        std::env::temp_dir().join(format!("dive-false-assume-temporal-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(std::fs::create_dir(&dir).is_ok());
    let file = dir.join("FalseAssumeLive.tla");
    assert!(
        std::fs::write(
            &file,
            "---- MODULE FalseAssumeLive ----\nEXTENDS Naturals\nVARIABLE x\nASSUME 1 = 2\n\
             Init == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
             Live == []<>(x = 1)\n====\n",
        )
        .is_ok()
    );
    assert!(
        std::fs::write(
            file.with_extension("cfg"),
            "SPECIFICATION Spec\nPROPERTY Live\n"
        )
        .is_ok()
    );
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let report = check(file.clone(), compat_tlc, workers);
            let json = report.to_json_with_exit_convention(ExitConvention::Tlc);
            let at = format!("compat={compat_tlc} workers={workers}: {json}");
            assert_eq!(json["verdict"], "assumption-failure", "{at}");
            assert_eq!(json["tlc"]["code"], 2104, "{at}");
            assert_eq!(json["tlc"]["verified"], true, "{at}");
            assert_eq!(report.exit_code_for(ExitConvention::Tlc), 10, "{at}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn independent_strong_fairness_holds_and_nested_disjunction_keeps_its_named_limit()
-> std::io::Result<()> {
    let dir = std::env::temp_dir().join(format!("dive-fair-choice-limit-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("FairChoices.tla");
    let source = r"---- MODULE FairChoices ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Act(i) == x = i /\ x' = (i + 1) % 16
Next == \E i \in 0..15 : Act(i)
Spec == Init /\ [][Next]_x /\ \A i \in 0..15 : SF_x(Act(i))
Progress == []<>(x = 0)
====
";
    std::fs::write(&file, source)?;
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nPROPERTY Progress\n",
    )?;
    let holds = check(file.clone(), false, 1).to_json();
    assert_eq!(holds["verdict"], "success");
    assert_eq!(holds["statistics"]["distinct"], 16);
    // Extraction under OR would incorrectly require the fairness conjunct on
    // the other arm. Its large nested disjunction retains its named refusal.
    let nested = source.replace(
        r"\A i \in 0..15 : SF_x(Act(i))",
        r"((\A i \in 0..15 : SF_x(Act(i))) \/ <>[](x = 0))",
    );
    std::fs::write(&file, nested)?;
    let report = check(file, false, 1);
    std::fs::remove_dir_all(dir)?;
    let json = report.to_json();
    assert_eq!(json["verdict"], "unsupported");
    assert_eq!(
        json["message"],
        "temporal formula resource limit: solution decomposition work"
    );
    assert!(json["counterexample"].is_null());
    assert_eq!(report.exit_code_for(ExitConvention::Native), 3);
    Ok(())
}
