//! Two faults in one model (D-076): a temporal property or a fairness
//! condition that has no value in some state, and a deadlock, a violation or a
//! failed `ASSUME`. TLC reports the evaluation error; dive may report the other fault. A replay confirms a
//! deadlock or violation, and evaluating the assumption a failed `ASSUME`.
//! Corpus `temporal-fault-order`.

use std::path::{Path, PathBuf};

use dive_api::ExitConvention::Tlc;
use dive_api::symbolic::{self, ExitStatus, Outcome, Strategy};
use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, check_file};
use serde_json::{Value, json};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

const CORPUS: &str = "temporal-fault-order/specifications";

struct Ended {
    exit: u8,
    row: Value,
    trace: Value,
}

fn conformance() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance")
}

fn module(name: &str) -> PathBuf {
    conformance().join(format!("corpus/{CORPUS}/{name}/{name}.tla"))
}

fn core(file: &Path, compat_tlc: bool) -> TestResult<Ended> {
    let row = check_file(&CheckRequest {
        file: file.to_owned(),
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    })?
    .to_json_with_exit_convention(Tlc);
    Ok(Ended {
        exit: u8::try_from(row["exit_code"].as_u64().ok_or("no exit code")?)?,
        trace: row["counterexample"]["trace"].clone(),
        row,
    })
}

fn symbolic(file: &Path, compat_tlc: bool) -> TestResult<Ended> {
    let config = file.with_extension("cfg");
    let mut request = symbolic::CheckRequest::new(file.to_owned(), config, Strategy::Symbolic);
    request.compat_tlc = compat_tlc;
    let mut exit = ExitStatus::default();
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| {
        exit.observe(row);
        rows.push(row.dumps());
    })?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("{outcome:?}").into());
    };
    let row: Value = serde_json::from_str(&rows.pop().ok_or("no row")??)?;
    Ok(Ended {
        exit: exit.code(status, Tlc),
        trace: row["trace"].clone(),
        row,
    })
}

fn replay(file: &Path, compat_tlc: bool, trace: &Value) -> TestResult<Validation> {
    let options = TraceOptions {
        compat_tlc,
        ..TraceOptions::default()
    };
    let model = SpecModel::load(file, &file.with_extension("cfg"), &options)?;
    Ok(model
        .validate(&TraceDoc::parse(&trace.to_string())?)
        .validation)
}

/// The reported fault is real: its trace replays, and a changed one does not.
fn confirmed(name: &str, exit: u8, ended: &Ended, compat_tlc: bool) -> TestResult {
    let at = format!("{name} {compat_tlc}: {}", ended.row);
    assert_eq!(ended.exit, exit, "{at}");
    let file = module(name);
    let valid = replay(&file, compat_tlc, &ended.trace)?;
    assert!(matches!(valid, Validation::Valid), "{at}: {valid:?}");
    let mut changed = ended.trace.clone();
    let last = changed["states"].as_array_mut().and_then(|s| s.last_mut());
    last.ok_or("no state")?["values"]["x"] = json!(99);
    let invalid = replay(&file, compat_tlc, &changed)?;
    assert!(
        matches!(invalid, Validation::Invalid(_)),
        "{at}: {invalid:?}"
    );
    Ok(())
}

#[test]
fn the_reported_fault_is_confirmed_where_tlc_reports_the_other() -> TestResult {
    for (name, exit) in [
        ("FaultDeadlock", 11),
        ("FaultInvariant", 12),
        ("FaultProperty", 13),
        ("FaultFairness", 13),
    ] {
        assert_eq!(golden(name)?["result"]["exit_code"], 255, "{name}");
        for compat_tlc in [false, true] {
            confirmed(name, exit, &core(&module(name), compat_tlc)?, compat_tlc)?;
            confirmed(
                name,
                exit,
                &symbolic(&module(name), compat_tlc)?,
                compat_tlc,
            )?;
        }
    }
    Ok(())
}

/// Symbolic checking reads the property on the initial states first. Core
/// reports the invariant, whose violation both show.
#[test]
fn an_error_on_an_initial_state_is_reported_by_symbolic_checking() -> TestResult {
    let name = "FaultInitialInvariant";
    assert_eq!(golden(name)?["result"]["exit_code"], 255);
    for compat_tlc in [false, true] {
        confirmed(name, 12, &core(&module(name), compat_tlc)?, compat_tlc)?;
        let ended = symbolic(&module(name), compat_tlc)?;
        confirmed(name, 255, &ended, compat_tlc)?;
        assert_eq!(ended.row["verdict"], "evaluation-error", "{}", ended.row);
    }
    Ok(())
}

/// The failed `ASSUME` is real: it is reported without the property, and a true
/// one in its place is not. Symbolic checking refuses the property.
#[test]
fn a_failed_assumption_is_reported_before_a_constant_part_of_the_property() -> TestResult {
    let name = "FaultAssumption";
    assert_eq!(golden(name)?["result"]["exit_code"], 255);
    let text = std::fs::read_to_string(module(name))?;
    let dir = std::env::temp_dir().join(format!("dive-fault-assume-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join(format!("{name}.tla"));
    for compat_tlc in [false, true] {
        let ended = core(&module(name), compat_tlc)?;
        assert_eq!(ended.exit, 10, "{}", ended.row);
        let ended = symbolic(&module(name), compat_tlc)?;
        assert_eq!(ended.exit, 3, "{}", ended.row);
        for (assumed, exit) in [("1 = 2", 10), ("1 = 1", 0)] {
            std::fs::write(&file, text.replace("1 = 2", assumed))?;
            std::fs::write(file.with_extension("cfg"), "SPECIFICATION Spec\n")?;
            let ended = core(&file, compat_tlc)?;
            assert_eq!(ended.exit, exit, "{assumed}: {}", ended.row);
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

/// The divergence never covers a success. With the second fault removed, the
/// evaluation error or a refusal is all that is left to report.
#[test]
fn without_the_second_fault_the_error_is_never_a_success() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dive-fault-order-{}", std::process::id()));
    for (name, fault, repaired) in [
        ("FaultDeadlock", "x < 1 /\\ x' = x + 1", "x' = 1"),
        ("FaultInvariant", "x' = x + 1", "x' = 1"),
        ("FaultProperty", "<>(x = 5)", "<>(x < 5)"),
        ("FaultFairness", "x' > x", "x' >= 0"),
        ("FaultInitialInvariant", "x # 1", "x < 2"),
        ("FaultAssumption", "1 = 2", "1 = 1"),
    ] {
        let text = std::fs::read_to_string(module(name))?;
        assert!(text.contains(fault), "{name}");
        std::fs::create_dir_all(&dir)?;
        let file = dir.join(format!("{name}.tla"));
        std::fs::write(&file, text.replace(fault, repaired))?;
        std::fs::copy(
            module(name).with_extension("cfg"),
            file.with_extension("cfg"),
        )?;
        for compat_tlc in [false, true] {
            for ended in [core(&file, compat_tlc)?, symbolic(&file, compat_tlc)?] {
                assert!([3, 255].contains(&ended.exit), "{name}: {}", ended.row);
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

fn golden(name: &str) -> TestResult<Value> {
    let file = format!("golden/tlc-2026.10.06.014338/{CORPUS}/{name}/{name}.cfg.json");
    Ok(serde_json::from_slice(&std::fs::read(
        conformance().join(file),
    )?)?)
}
