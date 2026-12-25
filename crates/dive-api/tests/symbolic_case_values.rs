//! `CASE` values and labels in the symbolic strategies, on the specification of
//! `conformance/corpus/symbolic-case-values`, against Core's counts.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

const SPEC: &str = include_str!(
    "../../../conformance/corpus/symbolic-case-values/specifications/CaseValues/CaseValues.tla"
);
const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n";

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `spec` with `invariant` configured beside the type invariant.
fn written(name: &str, spec: &str, invariant: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-case-values-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let dir = Directory(path);
    std::fs::write(dir.0.join("CaseValues.tla"), spec)?;
    std::fs::write(
        dir.0.join("CaseValues.cfg"),
        format!("{CONFIG}INVARIANT {invariant}\n"),
    )?;
    Ok(dir)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("CaseValues.tla"),
        dir.join("CaseValues.cfg"),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's report on the same files, at one worker.
fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("CaseValues.tla"),
        config: Some(dir.join("CaseValues.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

#[test]
fn case_values_and_labels_agree_with_core() -> Checked {
    let dir = written("holds", SPEC, "Holds")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    Ok(())
}

#[test]
fn a_false_case_invariant_fails_at_core_depth() -> Checked {
    let dir = written("fails", SPEC, "Fails")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}

/// The mutant that takes the later of two overlapping arms reaches `n = 3`.
#[test]
fn swapping_overlapping_arms_is_caught() -> Checked {
    let swapped = SPEC.replace(
        "CASE n = 2 -> 0 [] n <= 2 -> n + 1",
        "CASE n <= 2 -> n + 1 [] n = 2 -> 0",
    );
    assert_ne!(swapped, SPEC);
    let dir = written("swapped", &swapped, "Holds")?;
    assert_eq!(core(&dir.0)?["verdict"], "invariant-violation");
    assert_eq!(symbolic(&dir.0)?.0, Status::Violation);
    Ok(())
}

/// TLC ends with an error where no guard holds in a reached state.
#[test]
fn a_reached_state_without_an_arm_is_refused() -> Checked {
    let partial = SPEC.replace("CASE n = 2 -> 0 [] n <= 2 -> n + 1", "CASE n < 2 -> n + 1");
    assert_ne!(partial, SPEC);
    let dir = written("partial", &partial, "Holds")?;
    assert_eq!(core(&dir.0)?["verdict"], "evaluation-error");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}
