//! Function-valued configured constants on the symbolic routes (#1727).
//!
//! The Apalache-style configurations bind constants to functions:
//! `Capacity <- CapacityVal` with `CapacityVal == [j \in JugVal |-> ...]`
//! (`APDieHarder`), and `Succ <- SuccVal` with a function from nodes to sets
//! (`APParReach`). Core writes a function whose domain is all strings as a
//! record. The symbolic engines read both forms as functions, and their
//! verdicts, counts and replayed counterexamples agree with Core's on the
//! same files. The Python engine (`scripts/symbolic/engine.py`) reads them
//! the same way.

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

/// Jugs filled and emptied up to their configured capacities, and a token
/// passed to a configured set of successors.
const ROOT: &str = "---- MODULE Jugs ----
EXTENDS Naturals
CONSTANTS Jug, Capacity, Succ
VARIABLES contents, at
Nodes == {\"n1\", \"n2\", \"n3\"}
TypeOK == contents \\in [Jug -> 0..5] /\\ at \\in Nodes
Init == contents = [j \\in Jug |-> 0] /\\ at = \"n1\"
Next == \\/ \\E j \\in Jug :
             /\\ contents[j] < Capacity[j]
             /\\ contents' = [contents EXCEPT ![j] = Capacity[j]]
             /\\ UNCHANGED at
        \\/ \\E j \\in Jug :
             /\\ contents[j] > 0
             /\\ contents' = [contents EXCEPT ![j] = 0]
             /\\ UNCHANGED at
        \\/ \\E n \\in Nodes : at = n /\\ \\E m \\in Succ[n] : at' = m /\\ UNCHANGED contents
Small == contents[\"big\"] # 5 \\/ at # \"n3\"
JugVal == {\"small\", \"big\"}
CapacityVal == [j \\in JugVal |-> IF j = \"small\" THEN 3 ELSE 5]
SuccVal == [n \\in Nodes |-> Nodes \\ {n}]
====
";

/// The functions bound through definitions: a record on strings and a
/// function on integers whose values are sets.
const BOUND: &str = "CONSTANTS\n  Jug <- JugVal\n  Capacity <- CapacityVal\n  Succ <- SuccVal\n\
                     INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

fn folder(name: &str, config: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-cfg-functions-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let folder = Directory(path);
    std::fs::write(folder.0.join("Jugs.tla"), ROOT)?;
    std::fs::write(folder.0.join("Jugs.cfg"), config)?;
    Ok(folder)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Jugs.tla"),
        dir.join("Jugs.cfg"),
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
        file: dir.join("Jugs.tla"),
        config: Some(dir.join("Jugs.cfg")),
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
fn function_constants_agree_with_core() -> Checked {
    let dir = folder("success", BOUND)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{key}");
    }
    Ok(())
}

#[test]
fn a_violation_under_function_constants_replays_at_cores_depth() -> Checked {
    let dir = folder("violation", &format!("{BOUND}INVARIANT Small\n"))?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}

/// Field selections on a function constant, and comparisons of one with a
/// record literal, answer as Core does, whether the invariant is a constant or
/// reads the state.
#[test]
fn record_forms_of_a_function_constant_agree_with_core() -> Checked {
    for (name, invariant, expected) in [
        ("select", "Form == Capacity.small = 3", Status::Success),
        (
            "compare",
            "Form == Capacity = [small |-> 3, big |-> 5]",
            Status::Success,
        ),
        (
            "select-state",
            "Form == contents[\"small\"] <= Capacity.small",
            Status::Success,
        ),
        (
            "select-broken",
            "Form == contents[\"big\"] < Capacity.big",
            Status::Violation,
        ),
        (
            "compare-broken",
            "Form == contents # [small |-> 3, big |-> 5] /\\ Capacity = [small |-> 3, big |-> 5]",
            Status::Violation,
        ),
    ] {
        let source = ROOT.replace("====", &format!("{invariant}\n===="));
        let dir = folder(name, &format!("{BOUND}INVARIANT Form\n"))?;
        std::fs::write(dir.0.join("Jugs.tla"), source)?;
        let core = core(&dir.0)?;
        let verdict = if expected == Status::Success {
            "success"
        } else {
            "invariant-violation"
        };
        assert_eq!(core["verdict"], verdict, "{name}: {core}");
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, expected, "{name}: {row:?}");
    }
    Ok(())
}
