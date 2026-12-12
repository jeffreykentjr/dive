//! `=>` and `<=>` in the symbolic evaluators, as values and as action
//! guards (the German protocol and tcp panel models).
//!
//! A guard `A => B` whose conclusion is a single test, and any `A <=> B`,
//! binds and agrees with Core's counts. TLC walks the conclusion of `=>`
//! as an action where the premise holds, so a conclusion that could count
//! several witnesses, such as a disjunction, is still refused by name. The
//! Python engine (`scripts/symbolic/engine.py`) applies the same rules.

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

/// A counter modulo 3 and a 0/1 flag, with `next` as the action and
/// `extra` as further definitions.
fn module(next: &str, extra: &str) -> String {
    format!(
        "---- MODULE Guard ----
EXTENDS Naturals
VARIABLES a, b
TypeOK == a \\in 0..2 /\\ b \\in {{0, 1}}
Init == a = 0 /\\ b = 0
Next == {next}
{extra}
====
"
    )
}

// Some guards leave a state without a successor, which is not the point here.
const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// Actions whose guards are implications or equivalences, before and after
/// the assignments they read.
const GUARDED: &[&str] = &[
    "(a = 2 => b = 1) /\\ a' = (a + 1) % 3 /\\ b' = 1 - b",
    "a' = (a + 1) % 3 /\\ b' = (IF a = 1 THEN 1 ELSE 0) /\\ (a' = 2 => b' = 1)",
    "\\/ (b = 1 <=> a = 1) /\\ a' = (a + 1) % 3 /\\ b' = (IF a' = 1 THEN 1 ELSE 0)
        \\/ a = 0 /\\ a' = 0 /\\ b' = 1 - b",
    "(a = 1 => a # 2) /\\ (b = b <=> TRUE) /\\ a' = (a + 1) % 3 /\\ b' = 1 - b",
    "(a > 0 => ~(b = 1)) /\\ a' = (a + 1) % 3 /\\ b' = (IF a' = 2 THEN 1 ELSE 0)",
];

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-implies-equiv-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, module: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Guard.tla"), module)?;
    std::fs::write(dir.join("Guard.cfg"), config)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Guard.tla"),
        dir.join("Guard.cfg"),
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
        file: dir.join("Guard.tla"),
        config: Some(dir.join("Guard.cfg")),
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
fn implication_and_equivalence_guards_agree_with_core() -> Checked {
    let dir = folder("guards")?;
    for next in GUARDED {
        write(&dir.0, &module(next, ""), CONFIG)?;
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

/// Invariants written with `=>` and `<=>`: one holds, one fails at Core's
/// depth with a counterexample that replays.
#[test]
fn implication_and_equivalence_invariants_agree_with_core() -> Checked {
    let dir = folder("invariants")?;
    let next = "a' = (a + 1) % 3 /\\ b' = (IF a' = 2 THEN 1 ELSE 0)";
    let extra = "Holds == (b = 1 <=> a = 2) /\\ (a = 0 => b = 0)\nFails == b = 1 <=> a = 0";
    write(
        &dir.0,
        &module(next, extra),
        &format!("{CONFIG}INVARIANT Holds\n"),
    )?;
    let core_report = core(&dir.0)?;
    assert_eq!(core_report["verdict"], "success", "{core_report}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(field(&row, "distinct")?, &number(&core_report, "distinct")?);
    write(
        &dir.0,
        &module(next, extra),
        &format!("{CONFIG}INVARIANT Fails\n"),
    )?;
    let core_report = core(&dir.0)?;
    assert_eq!(
        core_report["verdict"], "invariant-violation",
        "{core_report}"
    );
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core_report, "depth")?);
    Ok(())
}

/// A conclusion TLC would walk as an action with several witnesses is
/// refused by name rather than read as one test.
#[test]
fn an_implication_whose_conclusion_is_an_action_is_refused() -> Checked {
    let dir = folder("refused")?;
    for next in [
        "(a = 2 => (b = 0 \\/ b = 1)) /\\ a' = (a + 1) % 3 /\\ b' = 1 - b",
        "a' = (a + 1) % 3 /\\ (a = 1 => b' = 1) /\\ b' = 0",
    ] {
        write(&dir.0, &module(next, ""), CONFIG)?;
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Unsupported, "{next}: {row:?}");
    }
    Ok(())
}
