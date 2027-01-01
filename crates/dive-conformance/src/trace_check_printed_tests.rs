//! A claim of the error TLC prints first, beside a report whose final class
//! 2103 is not proved: accepted only when every condition holds.

use super::{TraceCheck, claims_printed_error, validate_counterexample};
use crate::dive::{CheckMapping, check_result_with_source};
use crate::process::ProcessOutcome;
use crate::tlc::result::{OracleResult, UnverifiedClass};
use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::{Value, json};
use std::path::PathBuf;
use std::time::Duration;

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Case {
    directory: PathBuf,
    report: Value,
    exit: i32,
    spec: SpecModel,
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

impl Case {
    fn new(next: &str) -> Result<Self> {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let directory = std::env::temp_dir().join(format!(
            "dive-printed-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        std::fs::create_dir(&directory)?;
        let (file, cfg) = (directory.join("M.tla"), directory.join("M.cfg"));
        std::fs::write(
            &file,
            format!(
                "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE n\n\
                 Init == n = 0\n\
                 Next == (n < 1 /\\ n' = n + 1) \\/ (n = 1 /\\ ({next}) /\\ n' = 5)\n\
                 Spec == Init /\\ [][Next]_n\n====\n"
            ),
        )?;
        std::fs::write(&cfg, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n")?;
        let report = check_file(&CheckRequest {
            file: file.clone(),
            config: Some(cfg.clone()),
            workers: Some(1),
            seed: Some(0),
            fp: Some(0),
            ..CheckRequest::default()
        })?;
        let spec = SpecModel::load(
            &file,
            &cfg,
            &TraceOptions {
                run: Some((0, 0)),
                ..TraceOptions::default()
            },
        )?;
        Ok(Self {
            exit: i32::from(report.exit_code_for(ExitConvention::Tlc)),
            report: report.to_json(),
            directory,
            spec,
        })
    }

    fn result(&self, report: &Value) -> Result<OracleResult> {
        let outcome = ProcessOutcome {
            exit_code: Some(self.exit),
            signal: None,
            timed_out: false,
            stdout: report.to_string(),
            stderr: String::new(),
            elapsed: Duration::ZERO,
        };
        match check_result_with_source(&outcome, false, None, None, None, ExitConvention::Tlc) {
            CheckMapping::Result(result) => Ok(*result),
            CheckMapping::Refused(why) => Err(why.into()),
        }
    }

    fn check(&self, report: &Value) -> Result<TraceCheck> {
        let result = self.result(report)?;
        Ok(validate_counterexample(&self.spec, &result, &result))
    }

    /// The validator's own answer for the word of `report`.
    fn word(&self, report: &Value) -> Result<Validation> {
        let doc = TraceDoc::from_json(&report["counterexample"]["trace"])?;
        Ok(self.spec.try_validate(&doc)?.validation)
    }
}

const ENDING: &str = "/counterexample/trace/ending";

#[test]
fn the_printed_error_of_an_unproved_class_is_accepted() -> Result {
    for next in [
        "\\E q \\in n : TRUE",
        "[f |-> n].g = 1",
        "<<1>>[n + 7] = 1",
        "(CASE n = 7 -> TRUE)",
        "{1} \\in SUBSET n",
        "[[k \\in {1} |-> 1] EXCEPT ![\"a\"] = 2] = n",
    ] {
        let case = Case::new(next)?;
        let tlc = &case.report["tlc"];
        assert_eq!(tlc["code"], 2103, "{next}: {tlc}");
        assert_eq!(tlc["reported"], 1000, "{next}: {tlc}");
        assert_eq!(tlc["verified"], false, "{next}: {tlc}");
        assert_eq!(
            case.report.pointer(ENDING).ok_or("ending")?["ec"],
            "GENERAL"
        );
        let check = case.check(&case.report)?;
        assert!(check.validated, "{next}: {check:?}");
    }
    Ok(())
}

#[test]
fn each_condition_is_needed() -> Result {
    let case = Case::new("[f |-> n].g = 1")?;
    assert!(case.check(&case.report)?.validated);
    let printed = |reported| {
        Some(UnverifiedClass {
            refusal: "not proved".into(),
            reported,
        })
    };
    for (what, code, class) in [
        ("another code", 2147, printed(Some(1000))),
        ("a proved class", 2103, None),
        ("another printed error", 2103, printed(Some(2113))),
        ("no printed error", 2103, printed(None)),
    ] {
        let mut result = case.result(&case.report)?;
        result.verdict_code = Some(code);
        result.native_unverified_class = class;
        let check = validate_counterexample(&case.spec, &result, &result);
        assert!(check.refuted && !check.validated, "{what}: {check:?}");
    }
    for (what, at, value) in [
        (
            "another claimed error",
            "/counterexample/trace/ending/ec",
            json!("TLC_MODULE_DIVISION_BY_ZERO"),
        ),
        (
            "a wrong place",
            "/counterexample/trace/ending/endpoint/source/start",
            json!(1),
        ),
        (
            "a rejected trace",
            "/counterexample/trace/states/1/values/n",
            json!(3),
        ),
    ] {
        let mut report = case.report.clone();
        *report.pointer_mut(at).ok_or(at)? = value;
        let check = case.check(&report)?;
        assert!(check.refuted && !check.validated, "{what}: {check:?}");
    }
    Ok(())
}

/// A claim with a deciding code is compared with the report's final class.
#[test]
fn a_claim_with_a_deciding_code_is_not_the_printed_error() -> Result {
    let case = Case::new("[f |-> n].g = 1")?;
    let result = case.result(&case.report)?;
    let mut trace = case.report["counterexample"]["trace"].clone();
    assert!(claims_printed_error(&TraceDoc::from_json(&trace)?, &result));
    let source = trace["ending"]["endpoint"]["source"].clone();
    for deciding in [2103, 2132, 2147] {
        trace["ending"]["endpoint"] = json!({
            "stage": "next-ordered-terminal", "source": source,
            "reported": 1000, "deciding": deciding,
        });
        let doc = TraceDoc::from_json(&trace)?;
        assert!(!claims_printed_error(&doc, &result), "{deciding}");
    }
    Ok(())
}

/// The validator does not decide an error of `Next` in a specification that
/// reads a register.
#[test]
fn an_undecided_trace_is_not_accepted() -> Result {
    let decided = Case::new("n # 777777777 /\\ [f |-> n].g = 1")?;
    assert!(decided.check(&decided.report)?.validated);
    let open = Case::new("TLCGet(1) = 1 /\\ [f |-> n].g = 1")?;
    let word = open.word(&decided.report)?;
    assert!(matches!(word, Validation::Unsupported(_)), "{word:?}");
    let result = decided.result(&decided.report)?;
    let check = validate_counterexample(&open.spec, &result, &result);
    assert!(check.refuted && !check.validated, "{check:?}");
    Ok(())
}
