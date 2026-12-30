//! An error in the condition of a filter, in a test whether a value is an
//! element (#2838). Where TLC keeps the filter lazy, `SetPredValue.member`
//! raises a general error in place of the condition's own, and TLC exits
//! with 75; a filter TLC lists keeps the error and its exit.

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

/// The exit code and output of `dive check` for a model whose step has the
/// guard `guard`.
fn check(
    name: &str,
    guard: &str,
    compat: &str,
) -> Result<(Option<i32>, String), Box<dyn std::error::Error>> {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-filter-member-{name}-{compat}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\nVARIABLE x\n\
             Init == x = 0\nNext == ({guard}) /\\ x < 2 /\\ x' = x + 1\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--config", "M.cfg", "--compat", compat])
        .output()?;
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    Ok((output.status.code(), text))
}

#[test]
fn an_error_in_a_membership_test_has_the_exit_of_tlc() -> TestResult {
    let head = "Attempted to apply Head to the empty sequence";
    for (name, guard, exit, cause) in [
        (
            "subsets",
            "{1} \\in {s \\in SUBSET (1..16) : Head(<<>>)}",
            75,
            head,
        ),
        // Too large to build.
        (
            "large",
            "SUBSET (1..2) \\subseteq {s \\in SUBSET (1..26) : s # {1} \\/ Head(<<>>)}",
            75,
            head,
        ),
        ("infinite", "x \\in {n \\in Nat : Head(<<>>)}", 75, head),
        (
            "division",
            "x \\in {n \\in Nat : n \\div 0 = 1}",
            75,
            "The second argument of \\div is 0",
        ),
        // Exit 14 where it stands alone.
        (
            "assert",
            "x \\in {n \\in Nat : Assert(FALSE, \"no\")}",
            75,
            "no",
        ),
        (
            "nested",
            "x \\in {n \\in Nat : n \\in {m \\in Nat : Head(<<>>)}}",
            75,
            head,
        ),
        // TLC lists the set, and the error keeps its own class.
        ("listed", "1 \\in {n \\in 1..3 : Head(<<>>)}", 255, head),
        ("alone", "Head(<<>>)", 255, head),
    ] {
        for compat in ["tlc", "dive"] {
            let (code, text) = check(name, guard, compat)?;
            assert_eq!(code, Some(exit), "{name}, {compat}: {text}");
            assert!(text.contains(cause), "{name}, {compat}: {text}");
        }
    }
    Ok(())
}

/// A limit reached in the condition is a stop, not an error of the test.
#[test]
fn a_time_limit_in_a_membership_test_is_a_stop() -> TestResult {
    let folder = Folder(
        std::env::temp_dir().join(format!("dive-filter-member-limit-{}", std::process::id())),
    );
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
         ASSUME 0 \\in {n \\in Nat : \\E k \\in 1..1000000000 : k + n = -1}\n\
         Init == x = 0\nNext == x' = x\n====\n",
    )?;
    fs::write(folder.0.join("M.cfg"), "INIT Init\nNEXT Next\n")?;
    for compat in ["tlc", "dive"] {
        let output = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(["check", "M.tla", "--compat", compat, "--output", "json"])
            .args(["--time-limit", "1s"])
            .output()?;
        let what = format!("{compat}: {output:?}");
        assert_eq!(output.status.code(), Some(5), "{what}");
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
        assert_eq!(report["verdict"], "stopped", "{what}");
        assert_eq!(report["stopped"]["resource"], "time", "{what}");
    }
    Ok(())
}
