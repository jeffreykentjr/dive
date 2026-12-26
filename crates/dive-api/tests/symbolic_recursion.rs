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

/// TLC stops at R(0) without walking another recursive call. A failing
/// invariant at the far end of the chain must still be reached.
#[test]
fn a_recursive_implication_can_stop_in_init() -> Checked {
    let source = r"---- MODULE Recursion ----
EXTENDS Integers
VARIABLE x
RECURSIVE R(_)
R(k) == k # 0 => R(k - 1)
Init == R(2) /\ x = 0
Next == x < 2 /\ x' = x + 1
TypeInvariant == x \in 0..2
Inv == x \in 0..2
Bad == x # 2
====";
    for (inv, status) in [("Inv", Status::Success), ("Bad", Status::Violation)] {
        let dir = written("init-implication", source, inv)?;
        std::fs::write(
            dir.0.join("Recursion.cfg"),
            format!("{CONFIG}INVARIANT {inv}\nCHECK_DEADLOCK FALSE\n"),
        )?;
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let (got, row) = run(
                dir.0.join("Recursion.tla"),
                dir.0.join("Recursion.cfg"),
                strategy,
            )?;
            assert_eq!(got, status, "{inv}: {row:?}");
            assert_eq!(field(&row, "depth")?, &Json::from(3_u64));
            if status == Status::Success {
                for key in ["distinct", "generated"] {
                    assert_eq!(field(&row, key)?, &Json::from(3_u64));
                }
            } else {
                assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
            }
        }
    }
    Ok(())
}

/// Pinned TLC reports `Bad` with exit 12 at depth 3 for each of these. The
/// counterexample replays although only a conclusion assigns in Init.
#[test]
fn a_violation_after_an_assigning_implication_replays() -> Checked {
    for initial in [
        "TRUE => x = 0",
        r"(TRUE => (x = 0 \/ x = 1)) /\ (x = 1 => FALSE)",
        r"(FALSE => x = 2) /\ x = 0",
        r"TRUE => \E i \in {0} : x = i",
    ] {
        let source = format!(
            r"---- MODULE Recursion ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..2
Init == {initial}
Next == x < 2 /\ x' = x + 1
Bad == x # 2
===="
        );
        let dir = written("init-violation", &source, "Bad")?;
        std::fs::write(
            dir.0.join("Recursion.cfg"),
            format!("{CONFIG}INVARIANT Bad\nCHECK_DEADLOCK FALSE\n"),
        )?;
        // `auto` may leave the model to Core, never fail its own replay.
        let mut request = CheckRequest::new(
            dir.0.join("Recursion.tla"),
            dir.0.join("Recursion.cfg"),
            Strategy::auto(1),
        );
        request.proof_key = ProofKey::None;
        match symbolic::check(&request, &mut |_| {})? {
            Outcome::Done(status) => assert_eq!(status, Status::Violation, "{initial}"),
            Outcome::UseCore { .. } => {
                assert_eq!(core(&dir.0)?["verdict"], "invariant-violation", "{initial}");
            }
            other => return Err(format!("{initial}: {other:?}").into()),
        }
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let (status, row) = run(
                dir.0.join("Recursion.tla"),
                dir.0.join("Recursion.cfg"),
                strategy.clone(),
            )?;
            assert_eq!(status, Status::Violation, "{initial} {strategy:?}: {row:?}");
            assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
            assert_eq!(field(&row, "depth")?, &Json::from(3_u64), "{initial}");
        }
    }
    Ok(())
}

/// An implication can itself supply an assignment or multiple witnesses.
/// The right arm of a disjunction is a test only after x is assigned.
#[test]
fn a_true_initial_premise_walks_its_conclusion() -> Checked {
    for (initial, generated) in [
        (r"TRUE => x = 0", 3_u64),
        (r"(TRUE => (TRUE \/ TRUE)) /\ x = 0", 4),
        (r"(FALSE => x = 2) /\ x = 0", 3),
        (r"x = 0 /\ (TRUE => (TRUE \/ (1 \div 0 = 1)))", 3),
    ] {
        let source = format!(
            r"---- MODULE Recursion ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..2
Init == {initial}
Next == x < 2 /\ x' = x+1
Inv == x \in 0..2
===="
        );
        let dir = written("initial-choices", &source, "Inv")?;
        std::fs::write(
            dir.0.join("Recursion.cfg"),
            format!("{CONFIG}INVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        )?;
        let (status, row) = symbolic(&dir.0)?;
        assert_eq!(status, Status::Success, "{initial}: {row:?}");
        assert_eq!(
            field(&row, "generated")?,
            &Json::from(generated),
            "{initial}"
        );
        for key in ["distinct", "depth"] {
            assert_eq!(field(&row, key)?, &Json::from(3_u64), "{initial}");
        }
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
