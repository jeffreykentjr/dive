//! A proof failure must identify a concretely checked premise. It need
//! not be a reachable error in the configured state graph.

use serde_json::Value;
use std::path::Path;
use std::process::{Command, Output};

type Checked = Result<(), Box<dyn std::error::Error>>;

const MODEL: &str = r"---- MODULE Trial ----
EXTENDS Naturals
VARIABLE x
Layout == x \in 0..2
Init == x=0
Stay == UNCHANGED x
Move == x<2 /\ x'=x+1
Next == Stay \/ Move
Step == x'=0 \/ x'=1
Multi == x' \in {0,1}
One == x=1
Zero == x=0
Small == x<2
Safe == x<=2
====
";

fn invoke(dir: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(dir)
        .env_remove("DIVE_COMPAT")
        .args([
            "check",
            "Trial.tla",
            "--strategy",
            "symbolic",
            "--prove-inductive",
            "--type-invariant",
            "Layout",
        ])
        .args(args)
        .output()
}

fn prove(dir: &Path, candidate: &str, property: &str, profile: &str) -> std::io::Result<Output> {
    invoke(
        dir,
        &[
            "--candidate",
            candidate,
            "--property",
            property,
            "--compat",
            profile,
        ],
    )
}

#[test]
fn named_obligations_check_concrete_states_and_edges() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-induction-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Trial.tla"), MODEL)?;
    for (next, candidate, property, kind, failed, action, values) in [
        ("Stay", "Zero", "Safe", "", "", "", &[][..]),
        ("Stay", "One", "Safe", "initiation", "One", "", &[0]),
        ("Stay", "One", "One", "initial-safety", "One", "", &[0]),
        ("Stay", "Safe", "Small", "implication", "Small", "", &[2]),
        (
            "Next",
            "Zero",
            "Safe",
            "consecution",
            "Zero",
            "Move",
            &[0, 1],
        ),
        (
            "Next",
            "Zero",
            "Zero",
            "consecution",
            "Zero",
            "Move",
            &[0, 1],
        ),
        (
            "Next",
            "Small",
            "Safe",
            "consecution",
            "Small",
            "Move",
            &[1, 2],
        ),
        (
            "Step",
            "Zero",
            "Safe",
            "consecution",
            "Zero",
            "Next[2]",
            &[0, 1],
        ),
        (
            "Multi",
            "Zero",
            "Safe",
            "consecution",
            "Zero",
            "Next",
            &[0, 1],
        ),
    ] {
        std::fs::write(
            dir.join("Trial.cfg"),
            format!("INIT Init\nNEXT {next}\nINVARIANT Layout Safe\n"),
        )?;
        for profile in ["dive", "tlc"] {
            let result = prove(&dir, candidate, property, profile)?;
            assert_eq!(
                result.status.code(),
                Some(if kind.is_empty() { 0 } else { 3 }),
                "{result:?}"
            );
            let row: Value = serde_json::from_slice(&result.stdout)?;
            assert_eq!(row["profile"], profile);
            assert_eq!(row["property"], property);
            assert_eq!(row["candidate"], candidate);
            assert_eq!(row["property_proved"], kind.is_empty());
            assert!(row.get("trace").is_none());
            if kind.is_empty() {
                assert_eq!(row["verdict"], "inductive-safety");
                assert!(row["proof"].is_object());
                assert!(row.get("states").is_none());
            } else {
                assert_eq!(row["verdict"], "induction-inconclusive", "{row}");
                assert_eq!(row["obligation"], kind);
                assert_eq!(row["failed_predicate"], failed);
                assert_eq!(row["witness_validated"], true);
                assert_eq!(row["action"].as_str().unwrap_or_default(), action);
                let states = row["states"].as_array().ok_or("states")?;
                assert_eq!(states.len(), values.len());
                for (state, x) in states.iter().zip(values) {
                    assert_eq!(state["values"]["x"], *x);
                }
            }
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn missing_and_conflicting_obligations_do_not_prove_anything() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-induction-refused-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Trial.tla"), MODEL)?;
    std::fs::write(
        dir.join("Trial.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Layout Safe\n",
    )?;
    for args in [
        &["--candidate", "Zero"][..],
        &["--property", "Safe"],
        &["--candidate", "Miss", "--property", "Safe"],
        &["--candidate", "Zero", "--property", "Missing"],
        &["--candidate", "Zero", "--property", "Safe\nNEXT Stay"],
        &[
            "--candidate",
            "Zero",
            "--property",
            "Safe",
            "--trace",
            "bad.json",
        ],
        &[
            "--candidate",
            "Zero",
            "--property",
            "Safe",
            "--candidate",
            "Safe",
        ],
    ] {
        let out = invoke(&dir, args)?;
        assert!(!out.status.success(), "{out:?}");
        assert!(!String::from_utf8_lossy(&out.stdout).contains("witness_validated"));
        assert!(!dir.join("bad.json").exists());
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

const ORDINARY: &str = r"---- MODULE Ordinary ----
EXTENDS Naturals
VARIABLE x
Layout == x \in 0..5
Init == x = 0
Stay == UNCHANGED x
Move == x < 4 /\ x' = x + 1
Next == Stay \/ Move
Forward == x < 3 /\ x' = x + 1
Not3 == x # 3
Later == x > 0
Low == x < 4
====
";

fn ordinary(dir: &Path, config: &str, args: &[&str]) -> std::io::Result<Output> {
    std::fs::write(dir.join("Ordinary.cfg"), config)?;
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(dir)
        .env_remove("DIVE_COMPAT")
        .args([
            "check",
            "Ordinary.tla",
            "--strategy",
            "symbolic",
            "--prove-inductive",
        ])
        .args(args)
        .output()
}

/// Induction on the configured invariants shows the state or step on which
/// it fails, and keeps its verdict and exit code.
#[test]
fn ordinary_induction_shows_a_replayed_failing_state() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-induction-plain-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Ordinary.tla"), ORDINARY)?;
    for (config, failed, obligation, broken, values, sentence) in [
        (
            "INIT Init\nNEXT Next\nINVARIANT Layout Not3\n",
            "Next closure",
            "consecution",
            Some("Not3"),
            &[2, 3][..],
            "a step from this state, which satisfies the invariants, breaks Not3. It may be \
             unreachable, so it is not a counterexample.",
        ),
        (
            "INIT Init\nNEXT Next\nINVARIANT Layout Later\n",
            "Init inclusion",
            "initiation",
            Some("Later"),
            &[0],
            "Later is false in an initial state.",
        ),
        (
            // Only 3 is stuck and satisfies the invariants.
            "INIT Init\nNEXT Forward\nINVARIANT Layout Low\n",
            "deadlock",
            "deadlock",
            None,
            &[3],
            "this state satisfies the invariants and has no successor. It may be unreachable, \
             so it is not a counterexample.",
        ),
    ] {
        for profile in ["dive", "tlc"] {
            let done = ordinary(&dir, config, &["--compat", profile, "--run-dir", "run"])?;
            assert_eq!(done.status.code(), Some(3), "{done:?}");
            let row: Value = serde_json::from_slice(&done.stdout)?;
            assert_eq!(row["proof"], "inconclusive", "{row}");
            assert_eq!(row["failed_obligation"], failed, "{row}");
            assert_eq!(row["obligation"], obligation, "{row}");
            assert_eq!(row["witness_validated"], true, "{row}");
            assert_eq!(
                row.get("failed_predicate").and_then(Value::as_str),
                broken,
                "{row}"
            );
            let states = row["states"].as_array().ok_or("states")?;
            let shown: Vec<_> = states.iter().map(|state| &state["values"]["x"]).collect();
            assert_eq!(shown, values, "{row}");
            if values.len() == 2 {
                assert_eq!(states[1]["action"]["name"], "Move", "{row}");
            }
            // It is no counterexample: no trace, and no files for one.
            assert!(row.get("trace").is_none() && row.get("trace_validated").is_none());
            assert!(!dir.join("run").exists());
        }
        let done = ordinary(&dir, config, &["--output", "human"])?;
        assert_eq!(done.status.code(), Some(3), "{done:?}");
        let text = String::from_utf8(done.stdout)?;
        assert!(text.contains("Result: inconclusive"), "{text}");
        assert!(text.contains(sentence), "{text}");
        assert!(!text.contains("Error:"), "{text}");
        for value in values {
            assert!(text.contains(&format!("x = {value}")), "{text}");
        }
    }
    let done = ordinary(&dir, "INIT Init\nNEXT Next\nINVARIANT Layout\n", &[])?;
    assert_eq!(done.status.code(), Some(0), "{done:?}");
    let row: Value = serde_json::from_slice(&done.stdout)?;
    assert_eq!(row["proof"], "inductive-safety", "{row}");
    assert!(row.get("states").is_none() && row.get("obligation").is_none());
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

/// A solver for this test's scripts: it tries every value of the constants,
/// with integers from 0 to 5.
#[cfg(unix)]
const SOLVER: &str = r#"#!/usr/bin/env python3
import itertools, re, sys

def parse(text):
    stack = [[]]
    for token in re.findall(r"[()]|[^\s()]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    return stack[0]

def value(term, env):
    if isinstance(term, str):
        return env[term] if term in env else {"true": True, "false": False}.get(term, term) \
            if not term.isdigit() else int(term)
    op, args = term[0], term[1:]
    if op == "ite":
        return value(args[1] if value(args[0], env) else args[2], env)
    args = [value(arg, env) for arg in args]
    return {
        "and": lambda: all(args),
        "or": lambda: any(args),
        "not": lambda: not args[0],
        "=>": lambda: not args[0] or args[1],
        "=": lambda: args[0] == args[1],
        "+": lambda: sum(args),
        "-": lambda: args[0] - args[1] if len(args) == 2 else -args[0],
        "<": lambda: args[0] < args[1],
        "<=": lambda: args[0] <= args[1],
        ">": lambda: args[0] > args[1],
        ">=": lambda: args[0] >= args[1],
    }[op]()

def solve(script):
    names = [(c[1], range(6) if c[-1] == "Int" else (False, True))
             for c in script if c[0] == "declare-const"]
    for values in itertools.product(*(domain for _, domain in names)):
        env = dict(zip((name for name, _ in names), values))
        for command in script:
            if command[0] == "define-fun":
                env[command[1]] = value(command[-1], env)
            elif command[0] == "assert" and not value(command[1], env):
                break
        else:
            return env
    return None

active, marks, model = [], [], None
for command in parse(sys.stdin.read()):
    if command[0] == "push":
        marks.append(len(active))
    elif command[0] == "pop":
        del active[marks.pop():]
    elif command[0] == "check-sat":
        model = solve(active)
        print("unsat" if model is None else "sat")
    elif command[0] == "get-value":
        print("(" + " ".join(f"({name} {str(model[name]).lower()})" for name in command[1]) + ")")
    else:
        active.append(command)
"#;

/// SMT induction shows the step or stuck state that breaks it.
#[cfg(unix)]
#[test]
fn smt_induction_shows_a_replayed_failing_state() -> Checked {
    use std::os::unix::fs::PermissionsExt;

    let dir = std::env::temp_dir().join(format!("dive-induction-smt-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Ordinary.tla"), ORDINARY)?;
    let solver = dir.join("solver.py");
    std::fs::write(&solver, SOLVER)?;
    std::fs::set_permissions(&solver, std::fs::Permissions::from_mode(0o755))?;
    let solver = solver.to_str().ok_or("path")?;
    for (config, obligation, broken, values, reason, sentence) in [
        (
            "INIT Init\nNEXT Next\nINVARIANT Layout Not3\n",
            "consecution",
            Some("Not3"),
            &[2, 3][..],
            "the invariants are not inductive: a step from a state satisfying them breaks Not3",
            "It may be unreachable, so it is not a counterexample.",
        ),
        (
            "INIT Init\nNEXT Forward\nINVARIANT Layout Low\n",
            "deadlock",
            None,
            &[3],
            "a state satisfying the invariants can have no successor; strengthen them or check \
             for deadlock another way",
            "this state satisfies the invariants and has no successor.",
        ),
    ] {
        std::fs::write(dir.join("Ordinary.cfg"), config)?;
        let run = |output: &str| {
            Command::new(env!("CARGO_BIN_EXE_dive"))
                .current_dir(&dir)
                .env_remove("DIVE_COMPAT")
                .args(["check", "Ordinary.tla", "--strategy", "smt"])
                .args(["--prove-inductive", "--solver", solver, "--output", output])
                .output()
        };
        let done = run("json")?;
        assert_eq!(done.status.code(), Some(3), "{done:?}");
        let row: Value = serde_json::from_slice(&done.stdout)?;
        assert_eq!(row["verdict"], "inconclusive", "{row}");
        assert_eq!(row["reason"], reason, "{row}");
        assert_eq!(row["obligation"], obligation, "{row}");
        assert_eq!(row["witness_validated"], true, "{row}");
        assert_eq!(
            row.get("failed_predicate").and_then(Value::as_str),
            broken,
            "{row}"
        );
        let states = row["states"].as_array().ok_or("states")?;
        let shown: Vec<_> = states.iter().map(|state| &state["values"]["x"]).collect();
        assert_eq!(shown, values, "{row}");
        let done = run("human")?;
        assert_eq!(done.status.code(), Some(3), "{done:?}");
        let text = String::from_utf8(done.stdout)?;
        assert!(text.contains(sentence), "{text}");
        assert!(text.contains(&format!("x = {}", values[0])), "{text}");
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
