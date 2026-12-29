//! Membership in `UNION {S, T}` where TLC cannot compare `S` with `T`. TLC
//! sorts the sets in the braces before it tests the element and stops with an
//! error, so `--compat=tlc` refuses. Sets it can compare are answered.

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

fn check(name: &str, inv: &str, exits: &[i32]) -> TestResult {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-union-incomparable-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nCONSTANT NULL\nVARIABLE f\n\
             RECURSIVE Tick(_)\n\
             Tick(n) == IF n = 0 THEN TLCSet(1, 0) ELSE Tick(n - 1)\n\
             Init == f = [i \\in 0..1 |-> 0]\nNext == f' = f\nInv == {inv}\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT NULL = NULL\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--compat=tlc"])
        .output()?;
    assert!(
        output.status.code().is_some_and(|c| exits.contains(&c)),
        "{name}: {output:?}"
    );
    Ok(())
}

#[test]
fn sets_tlc_cannot_compare_are_refused() -> TestResult {
    for (name, element, sets) in [
        (
            "functions",
            "f",
            r"{[0..1 -> UNION {Int \cup {NULL}}], [0..1 -> Int]}",
        ),
        ("same", "f", r"{[0..1 -> Int], [0..1 -> Int]}"),
        ("numbers", "f[1]", r"{0..2, Nat}"),
        ("one-number", "f[1]", r"{{0}, Nat}"),
        ("state", "f[1]", r"{{f[0]}, Nat}"),
        (
            "computed",
            "f[1]",
            r"{IF i = 0 THEN {0} ELSE Nat : i \in 0..1}",
        ),
        // TLC runs the predicate on every element to sort the filter.
        (
            "filter",
            "{0}",
            r"{SUBSET {0, 1} \cup {e \in SUBSET {0, 1} : 1 \in e \/ 1 \div f[0] = 1}, SUBSET {0}}",
        ),
        (
            "filter-of-infinite",
            "{0}",
            r"{SUBSET {0}, {e \in (SUBSET {0} \cup (SUBSET {0} \cup Nat)) \cap SUBSET {0} : TRUE}}",
        ),
        ("kinds", "{0}", r#"{SUBSET {0}, {"a", "b"}}"#),
        // Sorting runs the predicate, which sets a register, and testing runs it again.
        (
            "counting",
            "{0}",
            r"{SUBSET {0, 1}, {e \in SUBSET {0, 1} : Tick(1)}}",
        ),
    ] {
        check(
            &format!("{name}-in"),
            &format!(r"{element} \in UNION {sets}"),
            &[255, 75, 3],
        )?;
        check(
            &format!("{name}-notin"),
            &format!(r"{element} \notin UNION {sets}"),
            &[255, 75, 3],
        )?;
    }
    Ok(())
}

#[test]
fn sets_tlc_can_compare_are_answered() -> TestResult {
    for (name, inv) in [
        ("single", r"f[1] \in UNION {Nat}"),
        ("functions", r"f \in UNION {[0..1 -> 0..3], [0..1 -> 5..6]}"),
        (
            "powersets",
            r"{f[0]} \in UNION {SUBSET {0, 1}, SUBSET {f[0], 7}}",
        ),
        (
            "records",
            r#"[t |-> "a", n |-> f[0]] \in UNION {[t : {"a"}, n : {0}], [t : {"b"}, m : {f[0]}]}"#,
        ),
        (
            "products",
            r"<<f[0], 1>> \in UNION {{f[0]} \X {1}, {2} \X {3}}",
        ),
    ] {
        check(name, inv, &[0])?;
    }
    Ok(())
}
