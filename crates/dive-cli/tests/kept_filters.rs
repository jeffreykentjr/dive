//! A filter or a set image inside a set that TLC keeps lazy, as in
//! `LET s == Nat \ {k \in 1..60 : P}`, is listed once for each value of its
//! `LET`, definition or argument, not for each membership test (#2872).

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

/// The exit code of `dive check` for a model with `x` from 0 to 4, and how
/// many `LET` values it evaluated.
fn check(
    name: &str,
    defs: &str,
    init: &str,
    inv: &str,
    compat: &str,
) -> Result<(Option<i32>, u64), Box<dyn std::error::Error>> {
    let folder = Folder(
        std::env::temp_dir().join(format!("dive-kept-filters-{name}-{}", std::process::id())),
    );
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
             Div(k, m) == LET r == k % (m + 2) IN r = 0 /\\ r < 1\n{defs}\n\
             Init == x = 0 /\\ {init}\nNext == x < 4 /\\ x' = x + 1\nInv == {inv}\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--workers", "1", "--output", "json"])
        .args(["--compat", compat])
        .output()?;
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    let forced = report["core"]["metrics"]["thunks"]["forced"].as_u64();
    Ok((output.status.code(), forced.unwrap_or(u64::MAX)))
}

/// The filter, and the test of each `n` against a set without it.
const BAD: &str = r"{k \in 1..60 : Div(k, x)}";
const ALL: &str = r"\A n \in 1..60 : n \in Good <=> n % (x + 2) # 0";

#[test]
fn a_filter_in_a_lazy_set_is_listed_once() -> TestResult {
    let good = format!(r"Nat \ {BAD}");
    for (name, defs, inv) in [
        ("let", String::new(), format!("LET Good == {good} IN {ALL}")),
        ("definition", format!("Good == {good}"), ALL.to_owned()),
        (
            "argument",
            format!("All(Good) == {ALL}"),
            format!("All({good})"),
        ),
        (
            "operator",
            r"Bad(m) == {k \in 1..60 : Div(k, m)}".to_owned(),
            format!(r"LET Good == Nat \ Bad(x) IN {ALL}"),
        ),
        (
            "inner",
            String::new(),
            format!(r"LET Good == Nat \ (LET b == {BAD} IN b \cup b) IN {ALL}"),
        ),
        (
            "union",
            String::new(),
            format!(r"LET Good == Nat \ ({{0}} \cup {BAD}) IN {ALL}"),
        ),
        (
            "domain",
            String::new(),
            format!(r"LET Good == {{m \in {good} : m >= 0}} IN {ALL}"),
        ),
        (
            "image",
            r"Img(m) == {IF Div(k, m) THEN k ELSE 0 : k \in 1..60}".to_owned(),
            format!(r"LET Good == Nat \ Img(x) IN {ALL}"),
        ),
        (
            "branch",
            String::new(),
            format!(r"LET Good == IF x < 9 THEN {good} ELSE Nat IN {ALL}"),
        ),
    ] {
        for compat in ["dive", "tlc"] {
            let (code, forced) = check(name, &defs, "TRUE", &inv, compat)?;
            assert_eq!(code, Some(0), "{name}, {compat}");
            // 5 states with 60 elements each, and a few values for each state;
            // 18,000 when each test lists the filter.
            assert!(
                (300..1500).contains(&forced),
                "{name}, {compat}: {forced} values"
            );
            let (code, _) = check(name, &defs, "TRUE", &format!("~({inv})"), compat)?;
            assert_eq!(code, Some(12), "{name}, {compat}");
        }
    }
    Ok(())
}

/// The value is evaluated again where what it reads has changed.
#[test]
fn a_kept_filter_follows_what_it_reads() -> TestResult {
    let per_m = r"x >= 0 /\ \A m \in 0..3 : LET Good == Nat \ {k \in 1..12 : Div(k, m)}
                  IN \A n \in 1..12 : n \in Good <=> n % (m + 2) # 0";
    let query = r"x >= 0 /\ \A m \in 0..2 : LET Good == Nat \ {k \in 1..12 : Div(k, x)}
                  IN ENABLED (x' = m /\ \A n \in 1..12 : n \in Good <=> n % (x + 2) # 0)";
    let nested = r"x >= 0 /\ LET f(m) == LET Good == Nat \ {k \in 1..12 : Div(k, m)} IN 6 \in Good
                   IN f(0) = FALSE /\ f(1) = FALSE /\ f(2) = TRUE /\ f(3) = TRUE";
    for (name, text) in [("bound", per_m), ("query", query), ("calls", nested)] {
        for (init, inv, exit) in [
            ("TRUE", text.to_owned(), 0),
            ("TRUE", format!("~({text})"), 12),
            (text, "x = 0 \\/ x > 0".to_owned(), 0),
        ] {
            let init = format!("({init})");
            for compat in ["dive", "tlc"] {
                let (code, _) = check(name, "", &init, &inv, compat)?;
                assert_eq!(code, Some(exit), "{compat}: {init} {inv}");
            }
        }
    }
    Ok(())
}

/// The condition is still evaluated on every element.
#[test]
fn an_error_in_a_kept_filter_stops_the_run() -> TestResult {
    let bad = r"{k \in 1..9 : k # 5 \/ 1 \div x = 1}";
    for inv in [
        format!(r"LET Good == Nat \ {bad} IN 20 \in Good"),
        format!(r"LET Good == Nat \ {bad} IN \A n \in 10..12 : n \in Good"),
    ] {
        for compat in ["dive", "tlc"] {
            let (code, _) = check("error", "", "TRUE", &inv, compat)?;
            assert_eq!(code, Some(75), "{compat}: {inv}");
        }
    }
    Ok(())
}
