//! `--property-proof` and a guard with an element or a disjunct where it has
//! no value.
//!
//! While a variable is unassigned TLC walks a guard: it reads every element
//! of an `\E` and every disjunct, and stops at one without a value even where
//! another is TRUE. The proof reads the guard as one Boolean and must not
//! report `inductive-safety` there. Where TLC needs a value, it stops at the
//! first element that decides it, and the proof stands.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, ProofKey, Row, Status, Strategy};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `f` has no value at 3 and is 1 at 1 only.
fn module(steps: [&str; 3]) -> String {
    format!(
        r"---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
f == [i \in {{0, 1, 2}} |-> IF i = 1 THEN 1 ELSE 0]
S == {{0, 1, 2, 3}}
TypeInvariant == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Next == /\ {}
        /\ {}
        /\ {}
Inv == x < 2
====
",
        steps[0], steps[1], steps[2]
    )
}

const X: &str = "x' = 1 - x";
const Y: &str = "y' = y";

fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("M.tla"),
        config: Some(dir.join("M.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn proof(dir: &Path, compat_tlc: bool) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("M.tla"), dir.join("M.cfg"), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    request.compat_tlc = compat_tlc;
    request.mode = symbolic::Mode::PropertyProof {
        property: "Inv".to_owned(),
    };
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's verdict beside the proof of the same model in both profiles.
fn compare(name: &str, steps: [&str; 3], proved: bool) -> Checked {
    let dir = Directory(std::env::temp_dir().join(format!(
        "dive-property-walked-{name}-{}",
        std::process::id()
    )));
    std::fs::create_dir_all(&dir.0)?;
    std::fs::write(dir.0.join("M.tla"), module(steps))?;
    std::fs::write(
        dir.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let expected = if proved {
        "success"
    } else {
        "evaluation-error"
    };
    let found = core(&dir.0)?;
    assert_eq!(found["verdict"], expected, "{steps:?}: {found}");
    for compat_tlc in [false, true] {
        let (status, row) = proof(&dir.0, compat_tlc)?;
        if proved {
            assert_eq!(status, Status::Success, "{steps:?}: {row:?}");
            let proof = row.get("proof").and_then(Json::as_str);
            assert_eq!(proof, Some("inductive-safety"), "{steps:?}: {row:?}");
        } else {
            assert_eq!(status, Status::Unsupported, "{steps:?}: {row:?}");
        }
    }
    Ok(())
}

#[test]
fn a_walked_exists_is_read_at_every_element() -> Checked {
    for (index, guard) in [
        r"\E m \in S : f[m] = 1",
        r"\E m \in S : (LET k == m IN f[k] = 1)",
        r"\A n \in {y} : \E m \in S : f[m] = 1",
        r"(x = 9 \/ \E m \in S : f[m] = 1)",
    ]
    .into_iter()
    .enumerate()
    {
        compare(&format!("first-{index}"), [guard, X, Y], false)?;
        compare(&format!("middle-{index}"), [X, guard, Y], false)?;
    }
    Ok(())
}

/// No element with a value decides the guard, wherever it stands.
#[test]
fn an_undecided_exists_is_never_proved() -> Checked {
    let guard = r"\E m \in S : f[m] = 2";
    compare("undecided-first", [guard, X, Y], false)?;
    compare("undecided-last", [X, Y, guard], false)
}

/// After the last assignment, and under `~`, `<=>`, `=>` or an `IF`
/// condition, the quantifier is a value.
#[test]
fn an_evaluated_exists_stops_at_a_true_element() -> Checked {
    compare("last", [X, Y, r"\E m \in S : f[m] = 1"], true)?;
    for (index, guard) in [
        r"~~(\E m \in S : f[m] = 1)",
        r"((\E m \in S : f[m] = 1) <=> TRUE)",
        r"((\E m \in S : f[m] = 1) => x < 5)",
        r"(IF \E m \in S : f[m] = 1 THEN x < 5 ELSE x < 6)",
        r"\A n \in {y} : ~~(\E m \in S : f[m] = 1)",
    ]
    .into_iter()
    .enumerate()
    {
        compare(&format!("value-{index}"), [guard, X, Y], true)?;
    }
    Ok(())
}
