//! A union of a set that stays lazy, such as `[{"a", "b"} -> 1..3]`, and an
//! element of another kind. In the default profile Core finds the violation and
//! the independent validator lists the same union, although TLC's comparison
//! cannot order a function and a string. A claim that holds has exit 0.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Checks `Inv == x = 1 => claim`, with `x` going from 0 to 2.
fn check(name: &str, claim: &str, exit: i32) -> TestResult {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-lazy-union-kinds-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
             S == [{{\"a\", \"b\"}} -> 1..3]\nT == [{{\"a\", \"b\"}} -> 1..2]\n\
             R == [a : 1..3, b : 1..3]\n\
             Init == x = 0\nNext == x < 2 /\\ x' = x + 1\n\
             Inv == x = 1 => ({claim})\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--config", "M.cfg", "--output", "json"])
        .output()?;
    assert_eq!(output.status.code(), Some(exit), "{name}: {output:?}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    let confirmed = report["counterexample"]["validation"].as_str();
    assert_eq!(
        confirmed,
        (exit != 0).then_some("valid"),
        "{name}: {report}"
    );
    Ok(())
}

#[test]
fn a_violation_that_lists_the_union_is_confirmed() -> TestResult {
    for (name, claim) in [
        ("string", r#"(S \cup {"a"}) \subseteq T"#),
        ("string-first", r#"({"a"} \cup S) \subseteq T"#),
        ("boolean", r"(S \cup {TRUE}) \subseteq T"),
        ("number", r"(S \cup {x}) \subseteq T"),
        ("set", r"(S \cup {{x}}) \subseteq T"),
        ("records", r#"(R \cup {"a"}) \subseteq T"#),
        ("quantifier", r#"\A e \in S \cup {"a"} : e \in T"#),
        ("powerset", r#"(S \cup {"a"}) \in SUBSET T"#),
        ("filter", r#"{e \in S \cup {"a"} : e \in S} \subseteq T"#),
        ("difference", r#"(S \cup {"a"}) \ T = {}"#),
        ("size", r#"Cardinality(S \cup {"a"}) = 9"#),
        (
            "every-reading",
            r"IsFiniteSet([Nat -> (({x, TRUE} \X {x}) \cup ({3} \X {x}))])",
        ),
    ] {
        check(name, claim, 12)?;
    }
    Ok(())
}

#[test]
fn the_claims_that_hold_pass() -> TestResult {
    for (name, claim) in [
        ("inclusion", r#"T \subseteq (S \cup {"a"})"#),
        ("size", r#"Cardinality(S \cup {"a"}) = 10"#),
        ("quantifier", r#"\E e \in S \cup {"a"} : e = "a""#),
    ] {
        check(name, claim, 0)?;
    }
    Ok(())
}
