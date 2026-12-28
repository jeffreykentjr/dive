//! Membership in an empty set that TLC keeps lazy, such as
//! `({x, 2} \X {}) \cup {}`. With `--compat=tlc`, Core stops with TLC's error
//! where TLC cannot test the element, and answers where TLC answers. The exit
//! codes are the pinned TLC's. The default profile gives TLA+'s answer.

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

/// Checks `Inv == claim => x = 0`, with `x` going from 0 to 1.
fn check(name: &str, claim: &str, tlc: i32, default: i32) -> TestResult {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-empty-lazy-membership-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
             None == ({{1, 2}} \\X {{}}) \\cup {{}}\nInit == x = 0\nNext == x' = 1 - x\n\
             Inv == ({claim}) => x = 0\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    for (route, exit) in [
        (&["--compat=tlc"][..], tlc),
        (&["--strategy", "auto", "--compat=tlc"], tlc),
        (&[], default),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(["check", "M.tla"])
            .args(route)
            .output()?;
        assert_eq!(
            output.status.code(),
            Some(exit),
            "{name} {route:?}: {output:?}"
        );
    }
    Ok(())
}

#[test]
fn an_element_of_another_kind_is_tlcs_error() -> TestResult {
    for (name, claim, default) in [
        (
            "union",
            r"IsFiniteSet((({x, 2} \X {}) \cup {}) \cap {x})",
            12,
        ),
        (
            "same-union",
            r"IsFiniteSet((({x, 2} \X {}) \cup ({x, 2} \X {})) \cap {x})",
            12,
        ),
        ("product", r"IsFiniteSet({x} \cap ({x, 2} \X {}))", 12),
        ("functions", r"IsFiniteSet({x} \cap [{1} -> {}])", 12),
        ("records", r"IsFiniteSet({x} \ [a : {}])", 12),
        (
            "filter",
            r"IsFiniteSet({x} \ {e \in {x, 2} \X {} : TRUE})",
            12,
        ),
        (
            "conditional",
            r"IsFiniteSet({x} \cap (IF x = 0 THEN {x, 2} \X {} ELSE {2} \X {}))",
            12,
        ),
        ("constant", r"x \in None", 0),
        ("subset", r"{x} \subseteq None", 0),
    ] {
        check(name, claim, 75, default)?;
    }
    Ok(())
}

#[test]
fn an_element_tlc_can_test_is_answered() -> TestResult {
    for (name, claim, exit) in [
        // TLC asks `{x}` first in either order.
        ("held-right", r"x \in (({x, 2} \X {}) \cup {x})", 12),
        ("held-left", r"x \in ({x} \cup ({x, 2} \X {}))", 12),
        ("tuple", r"IsFiniteSet({<<x, 1>>} \cap None)", 12),
        ("tuple-member", r"<<x, 1>> \in None", 0),
        ("equal", r"None = {}", 12),
    ] {
        check(name, claim, exit, exit)?;
    }
    Ok(())
}
