//! A Boolean state variable as an action guard (`b /\ x' = e`, #1622).
//!
//! TLC and Core evaluate the variable as a Boolean. The symbolic route
//! guards the witness by the variable being `TRUE`, and its counts agree
//! with Core's; a variable that can hold anything else is refused by name.
//! The Python engine (`scripts/symbolic/engine.py`) reads it the same way.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn module(next: &str) -> String {
    format!(
        "---- MODULE Flag ----
EXTENDS Naturals
VARIABLES b, n
TypeOK == b \\in {{TRUE, FALSE}} /\\ n \\in 0..2
Init == b = TRUE /\\ n = 0
Next == {next}
Small == n < 2
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// The variable alone, before and after other guards, and in both arms of
/// a disjunction.
const GUARDED: &[&str] = &[
    "\\/ b /\\ n' = (n + 1) % 3 /\\ b' = (n < 1)
        \\/ b = FALSE /\\ n' = 0 /\\ b' = TRUE",
    "\\/ n < 2 /\\ b /\\ n' = (n + 1) % 3 /\\ UNCHANGED b
        \\/ n = 2 /\\ n' = 0 /\\ b' = (b = FALSE)",
    "\\E m \\in 0..2 : b /\\ n' = m /\\ b' = (m = 0)",
];

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-boolean-guard-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, next: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Flag.tla"), module(next))?;
    std::fs::write(dir.join("Flag.cfg"), config)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Flag.tla"),
        dir.join("Flag.cfg"),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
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
        file: dir.join("Flag.tla"),
        config: Some(dir.join("Flag.cfg")),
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
fn boolean_variable_guards_agree_with_core() -> Checked {
    let dir = folder("success")?;
    for next in GUARDED {
        write(&dir.0, next, CONFIG)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{next}: {core}");
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Success, "{next}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(field(&row, key)?, &number(&core, key)?, "{next}: {key}");
        }
    }
    Ok(())
}

#[test]
fn boolean_variable_guard_violations_replay_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    let config = CONFIG.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Small");
    write(&dir.0, GUARDED[0], &config)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}

/// `n` is an integer: Core reports the evaluation error, and the symbolic
/// route refuses by name.
#[test]
fn a_non_boolean_variable_guard_is_refused() -> Checked {
    let dir = folder("refused")?;
    write(&dir.0, "n /\\ n' = n /\\ b' = b", CONFIG)?;
    let core = core(&dir.0)?;
    assert_ne!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        field(&row, "reason")?,
        &Json::from("expected a Boolean expression")
    );
    Ok(())
}
