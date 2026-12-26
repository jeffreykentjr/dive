//! `IF` and `CASE` actions against Core at one worker (#1592): conditions
//! Core errors on, disabled arms under deadlock checking, and violations
//! inside an arm.
//!
//! A condition that cannot be evaluated must refuse by name, never be read
//! as FALSE and walk `ELSE` or `OTHER`. An arm that takes no step must leave
//! its states without a successor, so deadlock agrees with Core. A violation
//! inside an arm is found at Core's depth with a validated trace.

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

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-action-agreement-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// A counter `x` and a function `f` over `0..1`, `definitions` before
/// `Next`.
fn module(definitions: &str, next: &str) -> String {
    format!(
        "---- MODULE Act ----
EXTENDS Naturals
VARIABLES x, f
TypeOK == x \\in 0..3 /\\ f \\in [0..1 -> 0..1]
{definitions}
Init == x = 0 /\\ f = [i \\in 0..1 |-> 0]
Next == {next}
====
"
    )
}

/// What the symbolic route must answer.
enum Expect {
    /// Core's verdict, depth and, on success, counts.
    Agree,
    /// A confirmed action error.
    DivisionByZero,
    /// A refusal with this reason, where Core gives `core`.
    Refused {
        core: &'static str,
        reason: &'static str,
    },
}

/// One spec: its name, definitions, `Next`, extra configuration lines,
/// whether deadlock is checked, and the expected answer.
struct Case {
    name: &'static str,
    definitions: &'static str,
    next: &'static str,
    config: &'static str,
    deadlock: bool,
    expect: Expect,
}

const fn case(name: &'static str, next: &'static str, expect: Expect) -> Case {
    Case {
        name,
        definitions: "",
        next,
        config: "",
        deadlock: true,
        expect,
    }
}

const fn refused(core: &'static str, reason: &'static str) -> Expect {
    Expect::Refused { core, reason }
}

const EVALUATION: &str = "evaluation-error";

/// Each error is confirmed or refused by name. A later `CASE`
/// condition that no state reaches is never read.
const CONDITIONS: &[Case] = &[
    case(
        "if-nonboolean",
        r"IF x THEN x' = 0 /\ UNCHANGED f ELSE x' = (x + 1) % 4 /\ UNCHANGED f",
        refused(EVALUATION, "expected a Boolean expression"),
    ),
    case(
        "case-nonboolean",
        r"CASE x + 1 -> x' = 0 /\ UNCHANGED f [] OTHER -> x' = (x + 1) % 4 /\ UNCHANGED f",
        refused(EVALUATION, "expected a Boolean expression"),
    ),
    case(
        "if-index-outside-domain",
        r"IF f[x] = 0 THEN x' = (x + 1) % 4 /\ UNCHANGED f ELSE x' = 0 /\ UNCHANGED f",
        refused(EVALUATION, "index outside finite function domain"),
    ),
    case(
        "case-index-outside-domain",
        r"CASE f[x] = 0 -> x' = (x + 1) % 4 /\ UNCHANGED f [] OTHER -> x' = 0 /\ UNCHANGED f",
        refused(EVALUATION, "index outside finite function domain"),
    ),
    case(
        "if-div-zero",
        r"IF 4 \div x = 1 THEN x' = 0 /\ UNCHANGED f ELSE x' = (x + 1) % 4 /\ UNCHANGED f",
        Expect::DivisionByZero,
    ),
    case(
        "if-mod-zero",
        r"IF 4 % x = 0 THEN x' = 0 /\ UNCHANGED f ELSE x' = (x + 1) % 4 /\ UNCHANGED f",
        refused(EVALUATION, "modulus must be a positive integer"),
    ),
    case(
        "case-later-condition-never-read",
        r"CASE x < 4 -> x' = (x + 1) % 4 /\ UNCHANGED f [] 4 % x = 0 -> x' = 0 /\ UNCHANGED f",
        Expect::Agree,
    ),
    // The second conjunct is evaluated only where the first holds, so
    // `4 % x` is never taken at `x = 0`, as in TLC.
    case(
        "if-guarded-partial",
        r"IF x # 0 /\ 4 % x = 0 THEN x' = 0 /\ UNCHANGED f ELSE x' = (x + 1) % 4 /\ UNCHANGED f",
        Expect::Agree,
    ),
];

/// Arms that take no step, with deadlock checked: the states that select
/// them have no successor, as in Core.
const DISABLED: &[Case] = &[
    case(
        "false-else",
        r"IF x < 2 THEN x' = (x + 1) % 4 /\ UNCHANGED f ELSE FALSE",
        Expect::Agree,
    ),
    case(
        "false-then",
        r"IF x >= 2 THEN FALSE ELSE x' = (x + 1) % 4 /\ UNCHANGED f",
        Expect::Agree,
    ),
    Case {
        name: "false-by-definition",
        definitions: "Stop == FALSE\nHalt == Stop",
        next: r"IF x < 2 THEN x' = (x + 1) % 4 /\ UNCHANGED f ELSE Halt",
        config: "",
        deadlock: true,
        expect: Expect::Agree,
    },
    case(
        "guard-only-arm-in-conjunction",
        "/\\ IF x < 2 THEN TRUE ELSE x > 5\n        /\\ x' = (x + 1) % 4\n        /\\ UNCHANGED f",
        Expect::Agree,
    ),
    case(
        "guard-only-arm-whole-next",
        r"IF x < 2 THEN x' = (x + 1) % 4 /\ UNCHANGED f ELSE x >= 0",
        refused("incomplete-state", "incomplete state assignment"),
    ),
    case(
        "case-fall-through-reachable",
        r"CASE x = 0 -> x' = 1 /\ UNCHANGED f [] x = 1 -> x' = 2 /\ UNCHANGED f",
        refused(EVALUATION, "CASE with no conditions true"),
    ),
    case(
        "case-other-false",
        r"CASE x = 0 -> x' = 1 /\ UNCHANGED f [] x = 1 -> x' = 2 /\ UNCHANGED f [] OTHER -> FALSE",
        Expect::Agree,
    ),
    case(
        "if-false-under-exists",
        r"\E k \in 0..1 : IF x + k < 3 THEN x' = (x + k + 1) % 4 /\ UNCHANGED f ELSE FALSE",
        Expect::Agree,
    ),
    case(
        "both-arms-assign",
        r"IF x < 3 THEN x' = (x + 1) % 4 /\ UNCHANGED f ELSE x' = 0 /\ UNCHANGED f",
        Expect::Agree,
    ),
    Case {
        name: "guard-only-arm-deadlock-off",
        definitions: "",
        next: "/\\ IF x < 2 THEN TRUE ELSE FALSE\n        /\\ x' = (x + 1) % 4\n        /\\ UNCHANGED f",
        config: "",
        deadlock: false,
        expect: Expect::Agree,
    },
];

/// A violation inside the `THEN` arm, the `ELSE` arm, a `CASE` arm and a
/// nested `IF`.
const VIOLATIONS: &[Case] = &[
    Case {
        name: "violation-then-arm",
        definitions: "Small == x < 3",
        next: r"IF x < 3 THEN x' = (x + 1) % 4 /\ UNCHANGED f ELSE x' = 0 /\ UNCHANGED f",
        config: "INVARIANT Small\n",
        deadlock: true,
        expect: Expect::Agree,
    },
    Case {
        name: "violation-else-arm",
        definitions: "Low == f[1] = 0",
        next: r"IF x < 2 THEN x' = (x + 1) % 4 /\ UNCHANGED f ELSE x' = x /\ f' = [f EXCEPT ![1] = 1]",
        config: "INVARIANT Low\n",
        deadlock: true,
        expect: Expect::Agree,
    },
    Case {
        name: "violation-case-arm",
        definitions: "Small == x < 2",
        next: r"CASE x = 0 -> x' = 1 /\ UNCHANGED f [] x = 1 -> x' = 2 /\ UNCHANGED f [] OTHER -> x' = 0 /\ UNCHANGED f",
        config: "INVARIANT Small\n",
        deadlock: true,
        expect: Expect::Agree,
    },
    Case {
        name: "violation-nested-if",
        definitions: "Small == x < 3",
        next: r"IF x < 2 THEN (IF x = 0 THEN x' = 1 ELSE x' = 2) /\ UNCHANGED f ELSE x' = 3 /\ UNCHANGED f",
        config: "INVARIANT Small\n",
        deadlock: true,
        expect: Expect::Agree,
    },
];

fn write(dir: &Path, case: &Case) -> std::io::Result<()> {
    std::fs::write(dir.join("Act.tla"), module(case.definitions, case.next))?;
    let deadlock = if case.deadlock {
        ""
    } else {
        "CHECK_DEADLOCK FALSE\n"
    };
    std::fs::write(
        dir.join("Act.cfg"),
        format!(
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n{}{deadlock}",
            case.config
        ),
    )
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request =
        CheckRequest::new(dir.join("Act.tla"), dir.join("Act.cfg"), Strategy::Symbolic);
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
        file: dir.join("Act.tla"),
        config: Some(dir.join("Act.cfg")),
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

/// The `kind` and, when there is one, `name` of the row's ending.
fn ending(row: &Row) -> Result<(Option<&str>, Option<&str>), String> {
    let ending = field(row, "ending")?;
    Ok((
        ending.get("kind").and_then(Json::as_str),
        ending.get("name").and_then(Json::as_str),
    ))
}

/// Checks `case` against Core and its expectation.
fn check(dir: &Path, case: &Case) -> Checked {
    let label = case.name;
    write(dir, case)?;
    let core = core(dir)?;
    let verdict = core["verdict"].as_str().ok_or("no Core verdict")?;
    let (status, row) = symbolic(dir)?;
    match case.expect {
        Expect::Refused {
            core: expected,
            reason,
        } => {
            assert_eq!(verdict, expected, "{label}: Core {core}");
            assert_eq!(status, Status::Unsupported, "{label}: {row:?}");
            assert_eq!(field(&row, "reason")?, &Json::from(reason), "{label}");
            return Ok(());
        }
        Expect::DivisionByZero => {
            assert_eq!(verdict, EVALUATION, "{label}: Core {core}");
            crate::symbolic_golden::evaluation(status, &row, 255, true);
            assert_eq!(
                field(&row, "reason")?,
                &Json::from("division by zero"),
                "{label}"
            );
            return Ok(());
        }
        Expect::Agree => {}
    }
    match verdict {
        "success" => {
            assert_eq!(status, Status::Success, "{label}: {row:?}");
            for key in ["distinct", "generated", "depth"] {
                assert_eq!(field(&row, key)?, &number(&core, key)?, "{label}: {key}");
            }
            return Ok(());
        }
        "deadlock" => {
            assert_eq!(status, Status::Violation, "{label}: {row:?}");
            assert_eq!(ending(&row)?.0, Some("deadlock"), "{label}: {row:?}");
        }
        "invariant-violation" => {
            let name = core["property"].as_str().ok_or("no Core property")?;
            assert_eq!(status, Status::Violation, "{label}: {row:?}");
            assert_eq!(
                ending(&row)?,
                (Some("invariant"), Some(name)),
                "{label}: {row:?}"
            );
        }
        other => return Err(format!("{label}: Core answered {other}: {core}").into()),
    }
    assert_eq!(
        field(&row, "depth")?,
        &number(&core, "depth")?,
        "{label}: depth"
    );
    assert_eq!(
        field(&row, "trace_validated")?,
        &Json::from(true),
        "{label}"
    );
    Ok(())
}

#[test]
fn conditions_core_errors_on_never_succeed() -> Checked {
    let dir = folder("conditions")?;
    for case in CONDITIONS {
        check(&dir.0, case)?;
    }
    Ok(())
}

#[test]
fn arms_that_take_no_step_agree_with_core_on_deadlock() -> Checked {
    let dir = folder("disabled")?;
    for case in DISABLED {
        check(&dir.0, case)?;
    }
    Ok(())
}

#[test]
fn violations_inside_arms_replay_at_cores_depth() -> Checked {
    let dir = folder("violations")?;
    for case in VIOLATIONS {
        check(&dir.0, case)?;
    }
    Ok(())
}
