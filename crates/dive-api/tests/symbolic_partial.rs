//! Partial operators under the guard TLC has evaluated (#1659).
//!
//! `Head` of the empty sequence, `%` by zero and a missing record field
//! are evaluation errors in TLC only where it reaches them. The symbolic
//! routes read them under the conjuncts to their left, the enclosing `IF`
//! condition and the binding: guarded, the counts agree with Core's;
//! where TLC can reach the error, they refuse it by name. A disjunction in
//! action position has every disjunct read, as TLC's `getNextStates` does,
//! on the search and in `--property-proof` alike.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn module(pop: &str) -> String {
    format!(
        "---- MODULE Partial ----
EXTENDS Naturals, Sequences
VARIABLES q, n
TypeOK == q \\in {{<<>>, <<1>>, <<2>>}} /\\ n \\in {{0, 1, 2}}
Init == q = <<>> /\\ n = 0
Push == \\E a \\in {{1, 2}} : q = <<>> /\\ q' = <<a>> /\\ n' = n
Pop == {pop}
Next == Push \\/ Pop
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// Each partial operator behind the guard that protects it.
const GUARDED: &[&str] = &[
    "q # <<>> /\\ q' = <<>> /\\ n' = Head(q)",
    "q' = Tail(<<0>> \\o q) /\\ n' = (IF n > 0 THEN 2 % n ELSE 1)",
    "q # <<>> /\\ q' = <<>> /\\ n' = (IF n = 3 THEN [a |-> n].b ELSE Len(q))",
    "q' = <<>> /\\ n' = (IF (n = 3 => [a |-> n].b = 0) THEN 0 ELSE 1)",
    "q' = <<>> /\\ n' = (IF (q = <<>> \\/ Head(q) > 1) THEN 0 ELSE 1)",
];

/// The same reads where TLC reaches the error: unguarded, or guarded only
/// after the read.
const REACHED: &[(&str, &str)] = &[
    (
        "q' = <<>> /\\ n' = Head(q)",
        "SequencesHead of the empty sequence",
    ),
    (
        "Head(q) = 1 /\\ q # <<>> /\\ q' = <<>> /\\ n' = n",
        "SequencesHead of the empty sequence",
    ),
    (
        "q' = <<>> /\\ n' = (2 % n)",
        "modulus must be a positive integer",
    ),
    ("q' = <<>> /\\ n' = [a |-> n].b", "record lacks field b"),
];

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-partial-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, pop: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Partial.tla"), module(pop))?;
    std::fs::write(dir.join("Partial.cfg"), CONFIG)
}

fn symbolic(dir: &Path, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(dir.join("Partial.tla"), dir.join("Partial.cfg"), strategy);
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
        file: dir.join("Partial.tla"),
        config: Some(dir.join("Partial.cfg")),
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
fn guarded_partial_operators_agree_with_core() -> Checked {
    let dir = folder("guarded")?;
    for pop in GUARDED {
        write(&dir.0, pop)?;
        let core = core(&dir.0)?;
        assert_eq!(core["verdict"], "success", "{pop}: {core}");
        let (status, row) = symbolic(&dir.0, Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{pop}: {row:?}");
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(field(&row, key)?, &number(&core, key)?, "{pop}: {key}");
        }
        let path = Strategy::symbolic_path(vec![5], None, PathReceipt::default());
        let (status, row) = symbolic(&dir.0, path)?;
        assert_eq!(status, Status::Success, "{pop}: {row:?}");
    }
    Ok(())
}

#[test]
fn reachable_partial_operators_are_refused_by_name() -> Checked {
    let dir = folder("reached")?;
    for (pop, reason) in REACHED {
        write(&dir.0, pop)?;
        let core = core(&dir.0)?;
        assert_ne!(core["verdict"], "success", "{pop}: {core}");
        let path = Strategy::symbolic_path(vec![5], None, PathReceipt::default());
        for strategy in [Strategy::Symbolic, path] {
            let (status, row) = symbolic(&dir.0, strategy)?;
            assert_eq!(status, Status::Unsupported, "{pop}: {row:?}");
            assert_eq!(
                row.get("reason").and_then(Json::as_str),
                Some(*reason),
                "{pop}"
            );
        }
    }
    Ok(())
}

/// A module whose `Next` reads `2 % x` in action position at `x = 0`.
fn action_module(next: &str) -> String {
    format!(
        "---- MODULE Partial ----
EXTENDS Naturals
VARIABLES x
TypeInvariant == x \\in {{0, 1}}
Q == x = 0 \\/ (2 % x) = 0
P(c) == c /\\ x' = x
Init == x = 0
Next == {next}
====
"
    )
}

const ACTION_CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nCHECK_DEADLOCK FALSE\n";

/// Disjunctions in action position, where TLC's `getNextStates` explores
/// every disjunct: each reaches `2 % 0` although `x = 0` holds.
const EXPLORED: &[&str] = &[
    "(x = 0 \\/ (2 % x) = 0) /\\ x' = x",
    "\\E i \\in {2} : (x = 0 \\/ (i % x) = 0) /\\ x' = 1",
    "Q /\\ x' = x",
    "LET R == x = 0 \\/ (2 % x) = 0 IN R /\\ x' = x",
    "P(x = 0 \\/ (2 % x) = 0)",
];

/// The same disjunction in an expression, where TLC stops at `x = 0`.
const SHORT_CIRCUIT: &str = "x' = (IF (x = 0 \\/ (2 % x) = 0) THEN x ELSE 0)";

fn action_request(dir: &Path, proof: bool) -> CheckRequest {
    let mut request = CheckRequest::new(
        dir.join("Partial.tla"),
        dir.join("Partial.cfg"),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeInvariant".to_owned());
    if proof {
        request.mode = symbolic::Mode::PropertyProof {
            property: "TypeInvariant".to_owned(),
        };
    }
    request
}

fn last_row(request: &CheckRequest) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

#[test]
fn action_position_disjuncts_are_all_read() -> Checked {
    let dir = folder("explored")?;
    std::fs::write(dir.0.join("Partial.cfg"), ACTION_CONFIG)?;
    for next in EXPLORED {
        std::fs::write(dir.0.join("Partial.tla"), action_module(next))?;
        let core = core(&dir.0)?;
        assert_ne!(core["verdict"], "success", "{next}: {core}");
        for proof in [false, true] {
            let (status, row) = last_row(&action_request(&dir.0, proof))?;
            assert_eq!(
                status,
                Status::Unsupported,
                "{next} (proof {proof}): {row:?}"
            );
            assert_eq!(
                row.get("reason").and_then(Json::as_str),
                Some("modulus must be a positive integer"),
                "{next} (proof {proof})"
            );
        }
    }
    std::fs::write(dir.0.join("Partial.tla"), action_module(SHORT_CIRCUIT))?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = last_row(&action_request(&dir.0, false))?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    let (status, row) = last_row(&action_request(&dir.0, true))?;
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}
