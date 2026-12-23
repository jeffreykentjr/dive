//! Action assignments that leave the layout only where their guard is
//! false (#1589).
//!
//! `count < 2 /\ count' = count + 1` with `count \in 0..2` offers 3 only at
//! `count = 2`, where TLC and Core never take the step. The symbolic route
//! binds it and agrees with Core's counts; an assignment that leaves the
//! layout where its guard holds is refused by name once the search reaches
//! a state where it does. The Python engine
//! (`scripts/symbolic/engine.py`) applies the same rule.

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

/// A counter and a set of the values it has passed, with `next` as the
/// action.
fn module(next: &str) -> String {
    format!(
        "---- MODULE Count ----
EXTENDS Naturals
VARIABLES count, seen
TypeOK == count \\in 0..2 /\\ seen \\subseteq 0..2
Init == count = 0 /\\ seen = {{}}
Next == {next}
Small == count < 2
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

/// Each action leaves the layout only under a false guard: before the
/// assignment, after it, and for a set member.
const GUARDED: &[&str] = &[
    "\\/ count < 2 /\\ count' = count + 1 /\\ seen' = seen
        \\/ count = 2 /\\ count' = 0 /\\ seen' = seen",
    "\\/ count' = count + 1 /\\ count < 2 /\\ seen' = seen
        \\/ count = 2 /\\ count' = 0 /\\ seen' = seen",
    "\\/ count < 2 /\\ count' = count + 1 /\\ seen' = seen \\cup {count + 1}
        \\/ count = 2 /\\ count' = 0 /\\ seen' = {}",
];

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-guarded-assignment-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, next: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Count.tla"), module(next))?;
    std::fs::write(dir.join("Count.cfg"), config)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Count.tla"),
        dir.join("Count.cfg"),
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
        file: dir.join("Count.tla"),
        config: Some(dir.join("Count.cfg")),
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
fn guarded_assignments_agree_with_core() -> Checked {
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
fn guarded_assignment_violations_replay_at_cores_depth() -> Checked {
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

/// The symbolic search reports the violation Core reports, at its depth,
/// with a validated trace.
fn violates_as_core(dir: &Path, next: &str) -> Checked {
    let core = core(dir)?;
    assert_eq!(core["verdict"], "invariant-violation", "{next}: {core}");
    let (status, row) = symbolic(dir)?;
    assert_eq!(status, Status::Violation, "{next}: {row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true), "{next}");
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?, "{next}");
    Ok(())
}

/// Where the guard holds, the step does leave the layout: the type invariant
/// is false at 3 (#2024).
#[test]
fn an_assignment_leaving_the_layout_under_its_guard_is_a_violation() -> Checked {
    let dir = folder("refused")?;
    let next = "count' = count + 1 /\\ seen' = seen";
    write(&dir.0, next, CONFIG)?;
    violates_as_core(&dir.0, next)
}

/// Guards that are false in some states but true in a state where the step
/// leaves the layout, and breaks the type invariant with it.
const ESCAPES_UNDER_GUARD: &[&str] = &[
    // True at `count = 2`, through a second disjunct of the guard.
    "(count < 2 \\/ seen = {}) /\\ count' = count + 1 /\\ seen' = seen",
    // A guard on the primed value that holds at 3.
    "count' = count + 1 /\\ (count' > 1 \\/ count = 0) /\\ seen' = seen",
    // The ELSE branch's guard holds at 2.
    "IF count < 2 THEN count' = count + 1 /\\ seen' = seen ELSE count' = 3 /\\ seen' = seen",
    // A set member that escapes where the guard holds.
    "count' = (IF count < 2 THEN count + 1 ELSE 0) /\\ seen' = seen \\cup {count + 1}
        /\\ (count < 2 \\/ seen # {})",
    // The guard inside an existential, true for the witness that reaches 3 from 1.
    "\\E i \\in {0, 1} : ((i = 0 /\\ count < 2) \\/ (i = 1 /\\ count = 1))
        /\\ count' = count + 1 + i /\\ seen' = seen",
];

/// Guards that are false wherever the step would leave the layout, including
/// guards on primed values: the symbolic route refuses or agrees with Core.
const SAFE_UNDER_GUARD: &[&str] = &[
    "\\/ count' = count + 1 /\\ count' < 3 /\\ seen' = seen
        \\/ count = 2 /\\ count' = 0 /\\ seen' = seen",
    "\\/ seen' = seen \\cup {count} /\\ count' = count + 1 /\\ count \\notin seen /\\ count < 2
        \\/ count = 2 /\\ count' = 0 /\\ seen' = {}",
    "\\/ \\E i \\in {1, 2} : count + i < 3 /\\ count' = count + i /\\ seen' = seen
        \\/ count = 2 /\\ count' = 0 /\\ seen' = seen",
];

/// The entries of [`ESCAPES_UNDER_GUARD`] outside the fragment for a reason
/// of their own, by index: the layout escape is never reached.
const UNSUPPORTED_GUARDS: &[(usize, &str)] = &[
    (1, "choice without assignment in action guard"),
    (
        3,
        "unsupported action guard: overlapping boolean alternatives",
    ),
];

#[test]
fn a_guard_true_where_the_step_escapes_is_a_violation() -> Checked {
    let dir = folder("escapes")?;
    for (index, next) in ESCAPES_UNDER_GUARD.iter().enumerate() {
        write(&dir.0, next, CONFIG)?;
        let Some((_, reason)) = UNSUPPORTED_GUARDS.iter().find(|(at, _)| *at == index) else {
            violates_as_core(&dir.0, next)?;
            continue;
        };
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Unsupported, "{next}: {row:?}");
        assert_eq!(field(&row, "reason")?, &Json::from(*reason), "{next}");
    }
    Ok(())
}

#[test]
fn guards_false_wherever_the_step_escapes_refuse_or_agree() -> Checked {
    let dir = folder("safe")?;
    for next in SAFE_UNDER_GUARD {
        write(&dir.0, next, CONFIG)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{next}: {core}");
        let (status, row) = symbolic(&dir.0)?;
        if status == Status::Unsupported {
            eprintln!("{next}: refused: {row:?}");
            continue;
        }
        assert_eq!(status, Status::Success, "{next}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(field(&row, key)?, &number(&core, key)?, "{next}: {key}");
        }
    }
    Ok(())
}
