//! A `CHOOSE` used as an action guard is one Boolean, not a choice of
//! successors (#2248), on the specification of
//! `conformance/corpus/symbolic-choose-guard`, against Core.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

const SPEC: &str = include_str!(
    "../../../conformance/corpus/symbolic-choose-guard/specifications/ChooseGuard/ChooseGuard.tla"
);

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn written(next: &str) -> std::io::Result<Directory> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "dive-symbolic-choose-guard-{next}-{}-{id}",
            std::process::id()
        ));
        match std::fs::create_dir(&path) {
            Ok(()) => break Directory(path),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    };
    std::fs::write(dir.0.join("ChooseGuard.tla"), SPEC)?;
    std::fs::write(
        dir.0.join("ChooseGuard.cfg"),
        format!("INIT Init\nNEXT {next}\nINVARIANT TypeInvariant\n"),
    )?;
    Ok(dir)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("ChooseGuard.tla"),
        dir.join("ChooseGuard.cfg"),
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
        file: dir.join("ChooseGuard.tla"),
        config: Some(dir.join("ChooseGuard.cfg")),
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
fn overlapping_checks_keep_separate_configurations() -> Checked {
    let first = written("Always")?;
    let second = written("Always")?;
    assert_ne!(first.0, second.0);
    let config = first.0.join("ChooseGuard.cfg");
    let original = std::fs::read_to_string(&config)?;
    std::fs::write(second.0.join("ChooseGuard.cfg"), "INVARIANT CanStep\n")?;
    assert_eq!(std::fs::read_to_string(&config)?, original);
    drop(second);
    assert_eq!(std::fs::read_to_string(config)?, original);
    Ok(())
}

#[test]
fn a_false_choose_guard_deadlocks_as_core_does() -> Checked {
    for next in [
        "Plain", "Named", "InExists", "InForall", "InIf", "InLet", "After",
    ] {
        let dir = written(next)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "deadlock", "{next}: {core}");
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Violation, "{next}: {row:?}");
        assert_eq!(field(&row, "verdict")?, &Json::from("deadlock"), "{next}");
        assert_eq!(field(&row, "depth")?, &Json::from(3_u64), "{next}");
        assert_eq!(field(&row, "trace_validated")?, &Json::from(true), "{next}");
    }
    Ok(())
}

#[test]
fn a_true_choose_guard_counts_as_core_does() -> Checked {
    let dir = written("Always")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    Ok(())
}

/// A disjunct that is a `CHOOSE` is refused by name or decided as Core does,
/// never read as a choice.
#[test]
fn a_choose_disjunct_is_never_success() -> Checked {
    let dir = written("InArm")?;
    assert_eq!(core(&dir.0)?["verdict"], "deadlock");
    assert_ne!(symbolic(&dir.0)?.0, Status::Success);
    Ok(())
}

/// `ENABLED` of a bounded `CHOOSE` guard evaluates it, so the deadlock trace
/// validates and Core checks the invariant as TLC does.
#[test]
fn core_computes_enabled_of_a_choose_guard() -> Checked {
    let dir = written("Always")?;
    let config = dir.0.join("ChooseGuard.cfg");
    let text = std::fs::read_to_string(&config)?;
    std::fs::write(&config, format!("{text}INVARIANT CanStep\n"))?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    Ok(())
}
