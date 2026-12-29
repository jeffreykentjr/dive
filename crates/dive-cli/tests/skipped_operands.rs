//! Membership in a lazy set, in the default profile, where one operand decides
//! and another has no value. The run stops with that operand's error, as TLC
//! does. An operand that is no set, or that nothing asks to evaluate, does not
//! change the answer.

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

/// The exit code of `dive check` for a model with `x` from 0 to 2.
fn check(name: &str, guard: &str, inv: &str) -> Result<Option<i32>, Box<dyn std::error::Error>> {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-skipped-operands-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nId(p) == p\n\
             Init == x = 0\nNext == x < 2 /\\ {guard} /\\ x' = x + 1\nInv == {inv}\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--config", "M.cfg"])
        .output()?;
    Ok(output.status.code())
}

/// `S` holds `{1}`, and `{3}` is not in it.
const S: &str = r"SUBSET (1..2)";

#[test]
fn an_operand_without_a_value_stops_the_run() -> TestResult {
    for (name, test) in [
        ("minus", format!(r"{{3}} \in ({S} \ {{1 \div x}})")),
        ("head", format!(r"{{3}} \in ({S} \ Head(<<>>))")),
        (
            "map",
            format!(r"{{1}} \in ({S} \ ({S} \cup {{y \div x : y \in 1..2}}))"),
        ),
        ("cup", format!(r"{{1}} \in ({S} \cup ({S} \ {{1 \div x}}))")),
        ("cap", format!(r"{{3}} \in ({S} \cap ({S} \ Head(<<>>)))")),
        (
            "let",
            format!(r"{{1}} \in Id({S} \ (LET d == Head(<<>>) IN {S} \cup d))"),
        ),
        (
            "parameter",
            format!(r"{{1}} \in ({S} \ Id({S} \cup Head(<<>>)))"),
        ),
        (
            "domain",
            format!(r"{{3}} \in {{e \in {S} \ {{1 \div x}} : TRUE}}"),
        ),
        (
            "arm",
            format!(r"{{3}} \in ({S} \ (IF x = 0 THEN Head(<<>>) ELSE {S}))"),
        ),
    ] {
        let guard = check(&format!("{name}-guard"), &format!("~({test})"), "TRUE")?;
        assert_eq!(guard, Some(255), "~({test}) as a guard");
        for inv in [test.clone(), format!("~({test})")] {
            let exit = check(&format!("{name}-inv"), "TRUE", &inv)?;
            assert_eq!(exit, Some(75), "{inv} as an invariant");
        }
    }
    Ok(())
}

#[test]
fn an_operand_that_cannot_change_the_answer_is_passed_over() -> TestResult {
    for (name, inv) in [
        ("no-set", format!(r"{{1}} \in ({S} \cup ({S} \ x))")),
        ("no-set-minus", format!(r"{{3}} \notin ({S} \ x)")),
        ("infinite", format!(r"{{1}} \in ({S} \cup ({S} \ Nat))")),
        ("open", format!(r"{{1}} \notin ({S} \ ({S} \cup {{x}}))")),
        (
            "untaken",
            format!(r"{{3}} \notin ({S} \ (IF x > 5 THEN Head(<<>>) ELSE {S}))"),
        ),
        (
            "predicate",
            format!(r"{{3}} \notin {{e \in {S} : 1 \div x = 1}}"),
        ),
        (
            "union",
            format!(r"{{3}} \notin ({S} \ UNION {{{S}, {S} \cup Nat}})"),
        ),
    ] {
        assert_eq!(check(name, "TRUE", &inv)?, Some(0), "{inv}");
    }
    Ok(())
}

/// A set used twice is built and asked once. Doing so per use would take 2^30
/// steps here.
#[test]
fn a_chain_of_definitions_is_evaluated_once() -> TestResult {
    let mut set = format!(r"{S} \ {{{{x}}}}");
    for i in 0..30 {
        set = format!(r"LET d{i} == {set} IN d{i} \cup d{i}");
    }
    let inv = format!(r"{{3}} \notin ({set})");
    assert_eq!(check("chain", "TRUE", &inv)?, Some(0));
    Ok(())
}
