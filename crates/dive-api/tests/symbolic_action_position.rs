//! A state-level disjunction keeps its action position through operator
//! and `LET` bodies, a state-level `/\` and `IF` arms, against Core at one
//! worker. TLC's successor walk enters each of these and enumerates the
//! disjunction's arms, so arms that overlap are one successor each while
//! variables remain to be assigned, as in the spanning-tree example's
//! `CanSend(i, k) == <<i, k>> \in nbrs /\ (i = root \/ prnt[i] # NoPrnt)`.
//!
//! A disjunction read as a value, in a set filter or a function body, is
//! one Boolean. A guard after the final assignment is also one test.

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
        "dive-symbolic-action-position-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// `Ok(i)` overlaps where `i = 1` and `x # 2` hold; `Both(i)` wraps it in a
/// state-level conjunction, as `CanSend` does.
fn module(next: &str) -> String {
    format!(
        "---- MODULE Pos ----
EXTENDS Naturals, FiniteSets
VARIABLES x, f
P == {{1, 2}}
TypeOK == x \\in 0..2 /\\ f \\in [P -> BOOLEAN]
Init == x = 0 /\\ f = [p \\in P |-> FALSE]
Ok(i) == i = 1 \\/ x # 2
Both(i) == x < 2 /\\ (i = 1 \\/ x # 2)
Step(i) == x' = (x + 1) % 3 /\\ f' = [f EXCEPT ![i] = ~@]
Send(i) == \\E k \\in P : Both(k) /\\ Step(i)
Next == {next}
====
"
    )
}

/// Actions whose overlapping arms TLC counts one successor each.
const COUNTED: &[&str] = &[
    // An operator body.
    "\\E i \\in P : Ok(i) /\\ Step(i)",
    // A state-level conjunction around the disjunction.
    "\\E i \\in P : Both(i) /\\ Step(i)",
    // A LET body.
    "\\E i \\in P : (LET j == i IN j = 1 \\/ x # 2) /\\ Step(i)",
    // The arm an IF selects.
    "\\E i \\in P : (IF x < 2 THEN Ok(i) ELSE FALSE) /\\ Step(i)",
    // The spanning-tree path: an IF's ELSE, an action disjunct, an
    // operator, `\\E` and a state-level conjunction.
    "\\E i \\in P : IF x = 2 THEN x' = 0 /\\ UNCHANGED f ELSE \\/ Send(i) \\/ UNCHANGED <<x, f>>",
];

/// Actions that read the disjunction as one value.
const VALUES: &[&str] = &[
    // A set filter.
    "\\E i \\in P : Cardinality({j \\in P : j = 1 \\/ f[j]}) > 0 /\\ Step(i)",
    // A function body.
    "\\E i \\in P : x' = (x + 1) % 3 /\\ f' = [j \\in P |-> j = i \\/ f[j]]",
    // A quantifier body that is a value, not an action conjunct.
    "\\E i \\in P : x' = (IF \\A j \\in P : (j = 1 \\/ f[j]) THEN 0 ELSE (x + 1) % 3) /\\ f' = f",
];

fn write(dir: &Path, next: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Pos.tla"), module(next))?;
    std::fs::write(
        dir.join("Pos.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request =
        CheckRequest::new(dir.join("Pos.tla"), dir.join("Pos.cfg"), Strategy::Symbolic);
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
        file: dir.join("Pos.tla"),
        config: Some(dir.join("Pos.cfg")),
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

/// The symbolic route succeeds with Core's distinct and generated counts
/// and depth.
fn agrees(dir: &Path, label: &str) -> Checked {
    let core = core(dir)?;
    assert_eq!(core["verdict"], "success", "{label}: {core}");
    let (status, row) = symbolic(dir)?;
    assert_eq!(status, Status::Success, "{label}: {row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{label}: {key}");
    }
    Ok(())
}

#[test]
fn overlapping_arms_in_action_position_count_as_core_does() -> Checked {
    let dir = folder("counted")?;
    for next in COUNTED {
        write(&dir.0, next)?;
        agrees(&dir.0, next)?;
    }
    Ok(())
}

#[test]
fn a_disjunction_read_as_a_value_counts_once_as_core_does() -> Checked {
    let dir = folder("values")?;
    for next in VALUES {
        write(&dir.0, next)?;
        agrees(&dir.0, next)?;
    }
    Ok(())
}

/// After the last assignment, two true arms still give one successor.
#[test]
fn a_guard_after_every_assignment_is_one_test() -> Checked {
    let dir = folder("assigned")?;
    write(&dir.0, r"\E i \in P : Step(i) /\ Ok(i)")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    // Pinned TLC at one worker on this exact ordering.
    for (key, expected) in [("distinct", 12_u64), ("generated", 21), ("depth", 7)] {
        assert_eq!(field(&row, key)?, &Json::from(expected), "{key}: {row:?}");
        assert_eq!(number(&core, key)?, Json::from(expected), "{key}: {core}");
    }
    Ok(())
}

#[test]
fn a_completed_step_short_circuits_the_remaining_guard() -> Checked {
    let dir = folder("short-circuit")?;
    write(&dir.0, r"UNCHANGED <<x, f>> /\ (TRUE \/ 1 \div 0 = 1)")?;
    agrees(&dir.0, "short circuit")?;
    write(&dir.0, r"UNCHANGED <<x, f>> /\ (FALSE \/ 1 \div 0 = 1)")?;
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(field(&row, "reason")?, &Json::from("division by zero"));
    Ok(())
}

/// A LET value used as an action keeps both witnesses wherever the arms overlap.
#[test]
fn a_let_named_disjunction_counts_each_arm() -> Checked {
    let dir = folder("let-named")?;
    write(
        &dir.0,
        "\\E i \\in P : (LET ok == i = 1 \\/ x # 2 IN ok) /\\ Step(i)",
    )?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    // Pinned TLC at one worker counts the initial state, three steps
    // from each state at x = 0 and 1, and one from each state at x = 2.
    for (key, expected) in [("distinct", 12_u64), ("generated", 29), ("depth", 7)] {
        assert_eq!(field(&row, key)?, &Json::from(expected), "{key}: {row:?}");
        assert_eq!(number(&core, key)?, Json::from(expected), "{key}: {core}");
    }
    Ok(())
}

/// A disjunction nested inside an equality is not an action alternative.
#[test]
fn a_comparison_reads_the_boolean_value_of_each_operand() -> Checked {
    let dir = folder("comparison")?;
    for test in ["ok = TRUE", "FALSE # ok"] {
        let next = format!(r"(LET ok == TRUE \/ (1 \div 0 = 1) IN {test}) /\ UNCHANGED <<x, f>>");
        write(&dir.0, &next)?;
        agrees(&dir.0, &next)?;
        write(&dir.0, &next.replace("ok == TRUE", "ok == FALSE"))?;
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Unsupported, "{test}: {row:?}");
        assert_eq!(field(&row, "reason")?, &Json::from("division by zero"));
    }
    Ok(())
}
