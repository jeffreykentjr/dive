//! A finding whose replay reads an expression without a value (D-083).
//!
//! The symbolic strategies take a guard `\A m \in S : P(m)` as FALSE at the
//! first element that makes it so. Trace replay reads the elements in TLC's
//! order and can meet one without a value first. TLC stops there, so the
//! finding is neither confirmed nor wrong: an explicit strategy refuses it by
//! name and `auto` leaves the answer to Core.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `Act` is guarded by a `\A` that is FALSE at 1 and has no value at 3.
fn write(dir: &Path, act: &str, invariant: &str, deadlock: &str) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    std::fs::write(
        dir.join("M.tla"),
        format!(
            r"---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
f == [i \in {{0, 1, 2}} |-> IF i = 1 THEN 0 ELSE 1]
Act == /\ \A m \in {{0, 1, 2, 3}} : f[m] = 1
       /\ x' = x + 1
       /\ y' = y
Init == x = 0 /\ y = 0
Next == (x < 3 /\ x' = x + 1 /\ y' = y){act}
TypeOK == x \in 0..4 /\ y \in 0..1
Inv == {invariant}
====
"
        ),
    )?;
    std::fs::write(
        dir.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n{deadlock}"),
    )
}

fn request(dir: &Path, strategy: Strategy, compat_tlc: bool) -> CheckRequest {
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), strategy);
    request.proof_key = ProofKey::None;
    request.compat_tlc = compat_tlc;
    request
}

fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("M.tla"),
        config: Some(dir.join("M.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

#[test]
fn a_replay_that_meets_a_missing_value_is_refused_by_name() -> Checked {
    let off = "CHECK_DEADLOCK FALSE\n";
    for (name, act, invariant, deadlock) in [
        // Every state of the trace evaluates the invariant.
        ("violation", "", r"x < 2 /\ (ENABLED Act \/ TRUE)", off),
        // The deadlock claim needs every action of the last state.
        ("deadlock", r" \/ Act", "x < 5", ""),
    ] {
        let dir = Directory(std::env::temp_dir().join(format!(
            "dive-replay-no-value-{name}-{}",
            std::process::id()
        )));
        write(&dir.0, act, invariant, deadlock)?;
        let found = core(&dir.0)?;
        assert_eq!(found["verdict"], "evaluation-error", "{name}: {found}");
        for compat_tlc in [false, true] {
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
            ] {
                let mut rows = Vec::new();
                let request = request(&dir.0, strategy, compat_tlc);
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                let row = rows.pop().ok_or("no row")?;
                assert!(
                    matches!(outcome, Outcome::Done(Status::Unsupported)),
                    "{name}: {outcome:?} {row:?}"
                );
                let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
                // The finding is named, so that nobody reads "nothing found".
                for part in [
                    "found a counterexample",
                    "could not confirm",
                    "evaluation error",
                ] {
                    assert!(reason.contains(part), "{name}: {part}: {row:?}");
                }
            }
            let request = request(&dir.0, Strategy::auto(1), compat_tlc);
            let outcome = symbolic::check(&request, &mut |_| ())?;
            assert!(
                matches!(outcome, Outcome::UseCore { .. }),
                "{name}: {outcome:?}"
            );
        }
    }
    Ok(())
}

/// A violation that replay reaches without the guard is still reported.
#[test]
fn a_violation_before_the_guard_is_read_is_reported() -> Checked {
    let dir = Directory(
        std::env::temp_dir().join(format!("dive-replay-no-value-plain-{}", std::process::id())),
    );
    write(&dir.0, "", "x < 2", "CHECK_DEADLOCK FALSE\n")?;
    let mut rows = Vec::new();
    let request = request(&dir.0, Strategy::Symbolic, false);
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    assert!(
        matches!(outcome, Outcome::Done(Status::Violation)),
        "{outcome:?} {rows:?}"
    );
    Ok(())
}

/// A true violation whose replay cannot apply an `EXCEPT` function as an
/// action is refused by name, and `auto` leaves the answer to Core (#2586).
#[test]
fn an_applied_except_in_the_replay_is_refused_by_name() -> Checked {
    for (name, body, deadlock, verdict) in [
        (
            "except-deadlock",
            "Init == x = 1\nNext == x' = x /\\ [[k \\in 0..1 |-> x < 2] EXCEPT ![x] = FALSE][x]\nInv == TRUE",
            "",
            "deadlock",
        ),
        (
            "except-invariant",
            "Init == x \\in 0..1\nNext == x' = 1 - x\nInv == ENABLED (x' = 1 - x /\\ [[k \\in {0, 1} |-> x < 2] EXCEPT ![x] = x = 0][x]) \\/ x = 0",
            "CHECK_DEADLOCK FALSE\n",
            "invariant-violation",
        ),
    ] {
        let dir = Directory(
            std::env::temp_dir().join(format!("dive-replay-{name}-{}", std::process::id())),
        );
        std::fs::create_dir_all(&dir.0)?;
        std::fs::write(
            dir.0.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..2\n{body}\n====\n"
            ),
        )?;
        std::fs::write(
            dir.0.join("M.cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n{deadlock}"),
        )?;
        let found = core(&dir.0)?;
        assert_eq!(found["verdict"], verdict, "{found}");
        assert_eq!(
            found["counterexample"]["validation"], "undecided",
            "{found}"
        );
        for compat_tlc in [false, true] {
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let mut rows = Vec::new();
                let request = request(&dir.0, strategy, compat_tlc);
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                assert!(
                    matches!(outcome, Outcome::Done(Status::Unsupported)),
                    "{name}: {outcome:?} {rows:?}"
                );
                let row = rows.pop().ok_or("no row")?;
                let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
                for part in ["found a counterexample", "could not confirm"] {
                    assert!(reason.contains(part), "{name}: {part}: {row:?}");
                }
            }
            let request = request(&dir.0, Strategy::auto(1), compat_tlc);
            let outcome = symbolic::check(&request, &mut |_| ())?;
            assert!(
                matches!(outcome, Outcome::UseCore { .. }),
                "{name}: {outcome:?}"
            );
        }
    }
    Ok(())
}
