//! State-level disjunctions in an action whose arms are definitions, operators
//! or quantifiers, on the specification of
//! `conformance/corpus/symbolic-guard-arms`, against Core's counts.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

const SPEC: &str = include_str!(
    "../../../conformance/corpus/symbolic-guard-arms/specifications/GuardArms/GuardArms.tla"
);
const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n";

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `spec` with `extra` configuration after the type invariant.
fn written(name: &str, spec: &str, extra: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-guard-arms-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let dir = Directory(path);
    std::fs::write(dir.0.join("GuardArms.tla"), spec)?;
    std::fs::write(dir.0.join("GuardArms.cfg"), format!("{CONFIG}{extra}"))?;
    Ok(dir)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("GuardArms.tla"),
        dir.join("GuardArms.cfg"),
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
        file: dir.join("GuardArms.tla"),
        config: Some(dir.join("GuardArms.cfg")),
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

fn agrees(dir: &Path) -> Checked {
    let core = core(dir)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(dir)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    Ok(())
}

#[test]
fn walked_arms_count_as_core_does() -> Checked {
    agrees(&written("holds", SPEC, "")?.0)
}

/// The mutant that drops an overlapping arm generates fewer successors.
#[test]
fn a_dropped_arm_changes_the_counts() -> Checked {
    let dropped = SPEC.replace("Fresh(p) \\/ AllSeen \\/", "Fresh(p) \\/");
    assert_ne!(dropped, SPEC);
    let full = written("full", SPEC, "")?;
    let fewer = written("fewer", &dropped, "")?;
    let generated = |dir: &Directory| -> Result<Json, Box<dyn std::error::Error>> {
        Ok(field(&symbolic(&dir.0)?.1, "generated")?.clone())
    };
    assert_ne!(generated(&full)?, generated(&fewer)?);
    agrees(&fewer.0)
}

#[test]
fn a_violation_behind_walked_arms_is_found_at_core_depth() -> Checked {
    let dir = written("fails", SPEC, "INVARIANT Fails\n")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}
