//! Effects in a set that TLC keeps lazy, under `--compat=tlc` (#2756). TLC
//! evaluates a `LET` definition or an operator argument once, however often
//! membership in it is tested.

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

/// The exit code and output of `dive check --compat=tlc` for `inv`, over `x`
/// from 0 to 3.
fn check(name: &str, inv: &str) -> Result<(Option<i32>, String), Box<dyn std::error::Error>> {
    let folder = Folder(
        std::env::temp_dir().join(format!("dive-lazy-effects-{name}-{}", std::process::id())),
    );
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLE x\n\
             Twice(a, S) == a \\in S /\\ a + 1 \\in S\n\
             RECURSIVE Say(_)\nSay(n) == IF n = 0 THEN PrintT(\"asked\") ELSE Say(n - 1)\n\
             RECURSIVE Quiet(_)\nQuiet(n) == IF n = 0 THEN TRUE ELSE Quiet(n - 1)\n\
             Init == x = 0 /\\ TLCSet(1, 0)\nNext == x < 3 /\\ x' = x + 1\nInv == {inv}\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--config", "M.cfg", "--compat=tlc"])
        .output()?;
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    Ok((output.status.code(), text))
}

const COUNT: &str = "IF TLCSet(1, TLCGet(1) + 1) THEN Nat \\cup {-1} ELSE Nat";
const ASK: &str = "PrintT(\"asked\")";

#[test]
fn an_effect_that_tlc_performs_once_is_refused_by_name() -> TestResult {
    let uses = "x \\in s /\\ x + 1 \\in s";
    for (name, inv) in [
        (
            "counter",
            format!("(LET s == ({COUNT}) IN {uses}) /\\ TLCGet(1) # 3"),
        ),
        (
            "quantifier",
            format!("(LET s == ({COUNT}) IN \\A y \\in 1..3 : x + y \\in s) /\\ TLCGet(1) # 3"),
        ),
        ("argument", format!("Twice(x, {COUNT}) /\\ TLCGet(1) # 3")),
        (
            "print",
            format!("LET s == IF {ASK} THEN Nat \\cup {{-1}} ELSE Nat IN {uses}"),
        ),
        (
            "case",
            format!("LET s == CASE {ASK} -> Nat \\cup {{-1}} [] OTHER -> Nat IN {uses}"),
        ),
        (
            "call",
            format!("LET s == IF Say(2) THEN Nat \\cup {{-1}} ELSE Nat IN {uses}"),
        ),
        // One use that tests several values.
        (
            "subset",
            format!("(LET s == ({COUNT}) IN 0..2 \\subseteq s) /\\ TLCGet(1) # 2"),
        ),
        (
            "alias",
            format!("(LET s == ({COUNT}) t == s IN 0..2 \\subseteq t) /\\ TLCGet(1) # 2"),
        ),
        // Any reader other than one membership test.
        (
            "subsets",
            format!("LET s == IF {ASK} THEN Nat \\cup {{-1}} ELSE Nat IN {{x, 1}} \\in SUBSET s"),
        ),
        // No definition: the operator itself tests several values.
        (
            "subset-plain",
            format!("0..2 \\subseteq ({COUNT}) /\\ TLCGet(1) # 2"),
        ),
        (
            "intersection-plain",
            format!("({{x, 1}} \\cap ({COUNT})) # {{}} /\\ TLCGet(1) # 2"),
        ),
        (
            "difference-plain",
            format!("({{x, 1}} \\ ({COUNT})) = {{}} /\\ TLCGet(1) # 2"),
        ),
    ] {
        let (exit, text) = check(name, &inv)?;
        assert_eq!(exit, Some(3), "{name}: {text}");
        assert!(
            text.contains("used other than in a single membership test"),
            "{name}: {text}"
        );
    }
    Ok(())
}

#[test]
fn an_effect_that_dive_performs_as_often_as_tlc_is_not_refused() -> TestResult {
    let uses = "x \\in s /\\ x + 1 \\in s";
    for (name, inv, lines) in [
        (
            "once",
            format!("LET s == IF {ASK} THEN Nat \\cup {{-1}} ELSE Nat IN x \\in s"),
            4,
        ),
        (
            "once-alias",
            format!("LET s == IF {ASK} THEN Nat \\cup {{-1}} ELSE Nat t == s IN x \\in t"),
            4,
        ),
        // One value in each state.
        (
            "level",
            format!("LET s == IF TLCGet(\"level\") > 0 THEN Nat \\cup {{-1}} ELSE Nat IN {uses}"),
            0,
        ),
        // The set is listed, once.
        (
            "listed",
            format!("LET s == IF {ASK} THEN 0..9 ELSE 0..8 IN {uses}"),
            4,
        ),
        (
            "functions",
            format!(
                "LET s == [1..2 -> IF {ASK} THEN Nat ELSE Int] IN <<x, x>> \\in s /\\ <<x, 1>> \\in s"
            ),
            4,
        ),
        // No definition is around the set.
        (
            "plain",
            format!("x \\in (IF {ASK} THEN Nat \\cup {{-1}} ELSE Nat)"),
            4,
        ),
        // The call reaches no effect.
        (
            "quiet-call",
            format!("LET s == IF Quiet(2) THEN Nat \\cup {{-1}} ELSE Nat IN {uses}"),
            0,
        ),
    ] {
        let (exit, text) = check(name, &inv)?;
        assert_eq!(exit, Some(0), "{name}: {text}");
        assert_eq!(text.matches("asked").count(), lines, "{name}: {text}");
    }
    Ok(())
}
