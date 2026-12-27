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

fn division_error(status: Status, row: &Row, depth: u64) -> Checked {
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(row, "verdict")?, &Json::from("evaluation-error"));
    assert_eq!(
        field(row, "error_class")?,
        &Json::from("TLC_MODULE_DIVISION_BY_ZERO")
    );
    assert_eq!(field(row, "tlc_exit_status")?, &Json::from(255_u64));
    assert_eq!(field(row, "depth")?, &Json::from(depth));
    assert_eq!(field(row, "trace_validated")?, &Json::from(true));
    Ok(())
}

#[test]
fn a_completed_step_short_circuits_the_remaining_guard() -> Checked {
    let dir = folder("short-circuit")?;
    write(&dir.0, r"UNCHANGED <<x, f>> /\ (TRUE \/ 1 \div 0 = 1)")?;
    agrees(&dir.0, "short circuit")?;
    write(&dir.0, r"UNCHANGED <<x, f>> /\ (FALSE \/ 1 \div 0 = 1)")?;
    let (status, row) = symbolic(&dir.0)?;
    division_error(status, &row, 1)?;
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
        division_error(status, &row, 1)?;
        assert_eq!(field(&row, "reason")?, &Json::from("division by zero"));
    }
    Ok(())
}

/// Apply a function while x is unassigned in Next. The first state
/// has x = 0, and a successful guard toggles x.
fn inline_guard(
    dir: &Path,
    guard: &str,
    mutant: bool,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    stored_guard(dir, "", guard, mutant)
}

fn stored_guard(
    dir: &Path,
    definitions: &str,
    guard: &str,
    mutant: bool,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let source = format!(
        r"---- MODULE Pos ----
EXTENDS Integers
VARIABLE x
P == {{0,1}}
{definitions}
Init == x = 0
TypeOK == x \in P
Step == x' = 1-x
Inv == x = 0
Next == ({guard}) /\ Step
===="
    );
    std::fs::write(dir.join("Pos.tla"), source)?;
    let invariant = if mutant { "TypeOK Inv" } else { "TypeOK" };
    std::fs::write(
        dir.join("Pos.cfg"),
        format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT {invariant}\n"),
    )?;
    symbolic(dir)
}

#[test]
fn an_inline_function_walks_the_selected_body_in_its_environment() -> Checked {
    let dir = folder("inline")?;
    // Pinned TLC at one worker, including the initial state.
    for (guard, generated) in [
        (r"([k \in P |-> TRUE \/ TRUE])[0]", 5_u64),
        (r"([a |-> [b |-> [k \in P |-> x=0 \/ TRUE]]].a.b)[0]", 4),
        (r"\E j \in P : ([a |-> [k \in P |-> x=j \/ k=j]].a)[j]", 7),
        (r"LET j == x IN ([a |-> [k \in P |-> x=j \/ k=j]].a)[j]", 5),
        (
            r"([a |-> [k \in P |-> k=0 \/ x=0], b |-> [t \in P |-> 1 \div 0]].a)[x]",
            3,
        ),
        (
            r"([a |-> [k \in P |-> IF k=0 THEN x=0 \/ TRUE ELSE 1 \div 0=0]].a)[0]",
            4,
        ),
    ] {
        let (status, row) = inline_guard(&dir.0, guard, false)?;
        assert_eq!(status, Status::Success, "{guard}: {row:?}");
        for (key, expected) in [("generated", generated), ("distinct", 2), ("depth", 2)] {
            assert_eq!(field(&row, key)?, &Json::from(expected), "{guard}: {row:?}");
        }
    }
    Ok(())
}

/// A function no one applies is not computed, in the search or the replay.
/// Pinned TLC gives exit 12 at depth 2 for each guard.
#[test]
fn a_violation_beside_an_uncomputable_function_replays() -> Checked {
    let dir = folder("inline-stored")?;
    for guard in [
        r"[a |-> [k \in P |-> k = 0], b |-> [t \in P |-> 1 \div 0]].a[x]",
        r"[b |-> [t \in P |-> 1 \div 0], a |-> [k \in P |-> k = 0]].a[x]",
        r"[c |-> [a |-> [k \in P |-> k = 0], b |-> [t \in P |-> 1 \div 0]]].c.a[x]",
        r"[a |-> [k \in P |-> IF k = 0 THEN TRUE ELSE 1 \div 0 = 0]].a[x]",
    ] {
        let (status, row) = inline_guard(&dir.0, guard, true)?;
        assert_eq!(status, Status::Violation, "{guard}: {row:?}");
        assert_eq!(field(&row, "depth")?, &Json::from(2_u64), "{guard}");
        assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    }
    Ok(())
}

#[test]
fn an_inline_function_preserves_faults_and_the_violating_step() -> Checked {
    let dir = folder("inline-fault")?;
    // Pinned TLC gives exit 255 with these generated counts and depths. The second guard
    // takes its first disjunct's step before the error in the other one.
    for (guard, generated, depth) in [
        (
            r"([a |-> [k \in P |-> k=0 \/ x=0], b |-> 1 \div 0].a)[x]",
            1_u64,
            1,
        ),
        (r"([a |-> [k \in P |-> k=0 \/ 1 \div 0=0]].a)[0]", 2, 2),
    ] {
        let (status, row) = inline_guard(&dir.0, guard, false)?;
        division_error(status, &row, depth)?;
        assert_eq!(field(&row, "reason")?, &Json::from("division by zero"));
        assert_eq!(field(&row, "generated")?, &Json::from(generated), "{guard}");
    }
    let (status, row) = inline_guard(&dir.0, r"([a |-> [k \in P |-> x=0 \/ TRUE]].a)[x]", true)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "depth")?, &Json::from(2_u64));
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    Ok(())
}

#[test]
fn a_function_in_a_record_keeps_the_bindings_that_constructed_it() -> Checked {
    let dir = folder("stored")?;
    let state = r"Pick == [a |-> [k \in P |-> x=0 \/ TRUE]]";
    let fixed = r"Pick == [a |-> [k \in P |-> TRUE \/ TRUE]]";
    for (definitions, guard, generated) in [
        (state, "Pick.a[x]", 4_u64),
        (fixed, "Pick.a[x]", 3),
        (fixed, "LET y == Pick IN y.a[x]", 3),
        (
            r"Pick == [k \in P |-> IF k=0 THEN TRUE \/ TRUE ELSE 1 \div 0=1]",
            "Pick[0]",
            5,
        ),
        (
            r"Pick == [a |-> [k \in P |-> TRUE \/ 1 \div 0=1]]",
            "Pick.a[0]",
            3,
        ),
        (
            r"Pick == [a |-> [k \in P |-> IF k=0 THEN TRUE \/ TRUE ELSE 1 \div 0=1]]",
            "Pick.a[0]",
            5,
        ),
        (
            "",
            r"LET y == [a |-> [k \in P |-> x=0 \/ TRUE]] IN y.a[0]",
            4,
        ),
    ] {
        let (status, row) = stored_guard(&dir.0, definitions, guard, false)?;
        assert_eq!(status, Status::Success, "{guard}: {row:?}");
        for (key, expected) in [("generated", generated), ("distinct", 2), ("depth", 2)] {
            assert_eq!(field(&row, key)?, &Json::from(expected), "{guard}: {row:?}");
        }
    }
    let (status, row) = stored_guard(&dir.0, state, "Pick.a[x]", true)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    let fault = r"Pick == [a |-> [k \in P |-> x=0 \/ TRUE], b |-> 1 \div 0]";
    let (status, row) = stored_guard(&dir.0, fault, "Pick.a[x]", false)?;
    division_error(status, &row, 1)?;
    assert_eq!(field(&row, "reason")?, &Json::from("division by zero"));
    Ok(())
}
