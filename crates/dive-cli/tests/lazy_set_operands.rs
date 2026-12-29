//! Membership in a set that TLC keeps lazy, where an operand of the set has no
//! value and the answer does not depend on it. TLC evaluates every operand
//! before it tests the element, so `--compat=tlc` stops with TLC's error or
//! refuses. It never answers.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// The output of `dive check --compat=tlc` on a module `M`.
fn run(name: &str, module: &str, config: &str) -> Result<Output, Box<dyn std::error::Error>> {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-lazy-set-operands-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(folder.0.join("M.tla"), module)?;
    fs::write(folder.0.join("M.cfg"), config)?;
    Ok(Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--compat=tlc", "--workers=1"])
        .output()?)
}

/// Checks a model whose `Next` is guarded by `guard`, with `x` from 0 to 2,
/// under `--compat=tlc`. `1 \div x` has no value in the first state.
fn check(name: &str, guard: &str, exits: &[i32]) -> TestResult {
    let output = run(
        name,
        &format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nId(p) == p\n\
             Init == x = 0\nNext == x < 2 /\\ {guard} /\\ x' = x + 1\n====\n"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )?;
    assert!(
        output.status.code().is_some_and(|c| exits.contains(&c)),
        "{name}: {output:?}"
    );
    Ok(())
}

const S: &str = r"SUBSET (1..2)";

#[test]
fn an_operand_without_a_value_is_not_passed_over() -> TestResult {
    for (name, set) in [
        ("direct", format!(r"({S} \cup ({{1 \div x}} \cup {S}))")),
        ("left", format!(r"(({S} \cup {{1 \div x}}) \cup {S})")),
        (
            "filter",
            format!(r"({S} \cup {{e \in ({S} \cup {{1 \div x}}) : TRUE}})"),
        ),
        (
            "let",
            format!(r"(LET d == ({S} \cup {{1 \div x}}) IN {S} \cup d)"),
        ),
        (
            "parameter",
            format!(r"Id({S} \cup ({{1 \div x}} \cup {S}))"),
        ),
        (
            "parameter-of-parameter",
            format!(r"Id({S} \cup Id({S} \cup {{1 \div y : y \in {{x}}}}))"),
        ),
        ("powerset", r"({{1}} \cup SUBSET {1 \div x})".to_string()),
        (
            "conditional",
            format!(r"({S} \cup (IF x < 5 THEN {S} \cup {{1 \div x}} ELSE {S}))"),
        ),
        (
            "enumerated",
            format!(r"({S} \cup {{e \in {{{{1}}, {{2}}}} : 1 \in e \/ 1 \div x = 1}})"),
        ),
        (
            "big-union",
            format!(r"({S} \cup UNION {{{S} \cup {{1 \div x}}}})"),
        ),
    ] {
        check(
            &format!("{name}-in"),
            &format!(r"{{1}} \in {set}"),
            &[255, 3],
        )?;
        check(
            &format!("{name}-notin"),
            &format!(r"({{1}} \notin {set} \/ TRUE)"),
            &[255, 3],
        )?;
    }
    for (name, test) in [
        (
            "cap",
            format!(r"{{3}} \notin ({S} \cap ({S} \cup {{1 \div x}}))"),
        ),
        (
            "minus",
            format!(r"{{3}} \notin ({S} \ ({S} \cup {{1 \div x}}))"),
        ),
    ] {
        check(name, &test, &[255, 3])?;
    }
    Ok(())
}

#[test]
fn operands_with_values_are_answered() -> TestResult {
    for (name, test) in [
        (
            "union",
            format!(r"{{1}} \in ({S} \cup ({{{{x}}}} \cup {S}))"),
        ),
        (
            "let",
            format!(r"{{1}} \in (LET d == ({S} \cup {{{{x}}}}) IN {S} \cup d)"),
        ),
        // The predicate runs only on the element.
        (
            "predicate",
            format!(r"{{1}} \in {{e \in {S} : 1 \in e \/ 1 \div x = 1}}"),
        ),
        // The arm not taken is not evaluated.
        (
            "arm",
            format!(r"{{1}} \in ({S} \cup (IF x > 5 THEN {S} \cup {{1 \div 0}} ELSE {S}))"),
        ),
    ] {
        check(name, &test, &[0])?;
    }
    Ok(())
}

/// TLC evaluates the condition of a lazy set once, however the set is used.
#[test]
fn a_condition_is_evaluated_once() -> TestResult {
    let counted = r"(IF TLCSet(1, TLCGet(1) + 1) THEN Nat \cup {-1} ELSE Nat)";
    let printed = r#"PrintT("asked")"#;
    let toggled =
        r"(IF TLCSet(1, 1 - TLCGet(1)) /\ TLCGet(1) = 0 THEN Nat \cup {-1} ELSE {7} \cup {-1})";
    for (name, inv, exits, prints) in [
        (
            "third",
            format!(r"(x + 5 \in {counted}) /\ TLCGet(1) # 3"),
            &[12, 3][..],
            0,
        ),
        (
            "exact",
            format!(r"(x + 5 \in {counted}) /\ TLCGet(1) = x + 1"),
            &[0],
            0,
        ),
        ("toggle", format!(r"x + 5 \in {toggled}"), &[12, 3], 0),
        (
            "if",
            format!(r"x \in (IF {printed} THEN Nat \cup {{-1}} ELSE Nat)"),
            &[0],
            5,
        ),
        (
            "case",
            format!(r"x \in (CASE {printed} -> Nat \cup {{-1}} [] OTHER -> Nat)"),
            &[0],
            5,
        ),
        (
            "let",
            format!(r"LET s == IF {printed} THEN Nat \cup {{-1}} ELSE Nat IN x \in s"),
            &[0],
            5,
        ),
    ] {
        let output = run(
            &format!("once-{name}"),
            &format!(
                "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
                 Init == x = 0 /\\ TLCSet(1, 0)\nNext == x < 4 /\\ x' = x + 1\nInv == {inv}\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )?;
        assert!(
            output.status.code().is_some_and(|c| exits.contains(&c)),
            "{name}: {output:?}"
        );
        if output.status.code() == Some(0) {
            let text = String::from_utf8_lossy(&output.stdout).into_owned()
                + &String::from_utf8_lossy(&output.stderr);
            assert_eq!(text.matches("\"asked\"").count(), prints, "{name}: {text}");
        }
    }
    Ok(())
}

/// A set that stands twice in the next one, 40 times over, is built and asked
/// once at each level.
#[test]
fn a_shared_set_is_built_once() -> TestResult {
    use std::fmt::Write as _;
    let mut chain = String::from(r"LET a0 == Nat \cup {y - x : y \in 1..100} IN ");
    for i in 1..=40 {
        write!(chain, r"LET a{i} == a{p} \cup a{p} IN ", p = i - 1)?;
    }
    check("chain", &format!(r"({chain} -200 \notin a40)"), &[0])
}
