//! `RECURSIVE` operators in the symbolic strategies, on the specification of
//! `conformance/corpus/symbolic-recursion`, against Core's counts.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

const SPEC: &str = include_str!(
    "../../../conformance/corpus/symbolic-recursion/specifications/Recursion/Recursion.tla"
);
const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n";

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `spec` with `invariant` configured beside the type invariant.
fn written(name: &str, spec: &str, invariant: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-recursion-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let dir = Directory(path);
    std::fs::write(dir.0.join("Recursion.tla"), spec)?;
    std::fs::write(
        dir.0.join("Recursion.cfg"),
        format!("{CONFIG}INVARIANT {invariant}\n"),
    )?;
    Ok(dir)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    run(
        dir.join("Recursion.tla"),
        dir.join("Recursion.cfg"),
        Strategy::Symbolic,
    )
}

fn run(
    spec: PathBuf,
    config: PathBuf,
    strategy: Strategy,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(spec, config, strategy);
    request.proof_key = ProofKey::None;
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
        file: dir.join("Recursion.tla"),
        config: Some(dir.join("Recursion.cfg")),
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
fn recursive_operators_agree_with_core() -> Checked {
    let dir = written("holds", SPEC, "Holds")?;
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
fn a_false_recursive_invariant_fails_at_core_depth() -> Checked {
    let dir = written("fails", SPEC, "Fails")?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}

/// The mutant that sums one too many per member exceeds the bound.
#[test]
fn a_changed_recursive_step_is_caught() -> Checked {
    let changed = SPEC.replace("e + Sum(S \\ {e})", "e + 1 + Sum(S \\ {e})");
    assert_ne!(changed, SPEC);
    let dir = written("changed", &changed, "Holds")?;
    assert_eq!(core(&dir.0)?["verdict"], "invariant-violation");
    assert_eq!(symbolic(&dir.0)?.0, Status::Violation);
    Ok(())
}

/// In a value position, all remaining states reach the base case.
/// Stopping before the last state would hide the failing invariant.
#[test]
fn boolean_operands_can_end_recursion() -> Checked {
    for (name, body) in [
        ("or", r"k = 0 \/ R(k - 1)"),
        ("implies", "k # 0 => R(k - 1)"),
        ("and", r"~(k # 0 /\ ~R(k - 1))"),
    ] {
        let source = format!(
            r"---- MODULE Recursion ----
EXTENDS Integers
VARIABLE x
RECURSIVE R(_)
R(k) == {body}
Init == x = 0
Next == x < 2 /\ x' = x + 1
TypeInvariant == x \in 0..2
Holds == R(x)
Fails == R(x) => x < 2
===="
        );
        for (inv, status) in [("Holds", Status::Success), ("Fails", Status::Violation)] {
            // The finite chain ends at x = 2. Match the TLC invariant run.
            let dir = written(name, &source, &format!("{inv}\nCHECK_DEADLOCK FALSE"))?;
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let (got, row) = run(
                    dir.0.join("Recursion.tla"),
                    dir.0.join("Recursion.cfg"),
                    strategy,
                )?;
                assert_eq!(got, status, "{name} {inv} {row:?}");
                assert_eq!(field(&row, "depth")?, &Json::from(3_u64));
                if inv == "Holds" {
                    for key in ["distinct", "generated"] {
                        assert_eq!(field(&row, key)?, &Json::from(3_u64));
                    }
                } else {
                    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
                }
            }
        }
    }
    Ok(())
}

/// A recursion nothing ends is refused by the operator's name, not cut short.
#[test]
fn an_endless_recursion_is_refused_by_name() -> Checked {
    let endless = SPEC.replace("ELSE k + Triangle(k - 1)", "ELSE k + Triangle(k)");
    assert_ne!(endless, SPEC);
    let dir = written("endless", &endless, "Holds")?;
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        field(&row, "reason")?,
        &Json::from("RECURSIVE operator Triangle does not end within the depth limit")
    );
    Ok(())
}

/// Both strategies must return the deadlock that TLC finds, including
/// the compiled strategy which obtains its witness from Core.
#[test]
fn a_deadlock_through_a_recursive_action() -> Checked {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-recursion/specifications/Countdown");
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = run(
            dir.join("Countdown.tla"),
            dir.join("Deadlock.cfg"),
            strategy,
        )?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(field(&row, "verdict")?, &Json::from("deadlock"));
        assert_eq!(field(&row, "depth")?, &Json::from(3_u64));
        assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    }
    Ok(())
}

const DESCENT: &str = r"---- MODULE Recursion ----
EXTENDS Naturals
VARIABLES leaf,x
TypeInvariant == leaf \in [0..1 -> BOOLEAN] /\ x \in 0..1
RECURSIVE Find(_)
Find(i) == IF leaf[i] THEN i ELSE Find(1-i)
Init == leaf = [i \in 0..1 |-> i=1] /\ x=0
Next == x=0 /\ x'=Find(x) /\ UNCHANGED leaf
Holds == Find(x) = 1
Bad == x=0
====";

#[test]
fn recursive_descent_requires_termination_at_every_reached_lookup() -> Checked {
    let dir = written("descent", DESCENT, "Holds\nCHECK_DEADLOCK FALSE")?;
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &Json::from(2_u64), "{row:?}");
    }
    let bad = written("bad-descent", DESCENT, "Holds Bad\nCHECK_DEADLOCK FALSE")?;
    let (status, row) = symbolic(&bad.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &Json::from(2_u64));
    let looped = DESCENT.replace("|-> i=1", "|-> FALSE");
    let stalled = DESCENT
        .replace("ELSE Find(1-i)", "ELSE Find(i)")
        .replace("Find(x) = 1", "x <= 1");
    for (name, spec) in [("cycle", &looped), ("stalled", &stalled)] {
        let cycle = written(name, spec, "Holds\nCHECK_DEADLOCK FALSE")?;
        let (status, row) = symbolic(&cycle.0)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(
            field(&row, "reason")?,
            &Json::from("RECURSIVE operator Find does not end within the depth limit")
        );
    }
    Ok(())
}
