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

/// A filter or a set image written in the test itself is listed again only
/// when something that it reads has changed (#2904).
#[test]
fn a_filter_written_in_the_test_is_listed_once() -> TestResult {
    let all = |good: &str| format!(r"\A n \in 1..60 : n \in {good} <=> n % (x + 2) # 0");
    let image = r"{IF Div(k, x) THEN k ELSE 0 : k \in 1..60}";
    for (name, inv) in [
        ("inline", all(&format!(r"Nat \ {BAD}"))),
        ("inline-image", all(&format!(r"Nat \ {image}"))),
        ("inline-union", all(&format!(r"Nat \ ({{0}} \cup {BAD})"))),
        (
            "inline-domain",
            all(&format!(r"{{m \in Nat \ {BAD} : m >= 0}}")),
        ),
        (
            "inline-bound",
            r"\A m \in x..x : \A n \in 1..60 :
                n \in Nat \ {k \in 1..60 : Div(k, m)} <=> n % (m + 2) # 0"
                .to_owned(),
        ),
    ] {
        for compat in ["dive", "tlc"] {
            let (code, forced) = check(name, "", "TRUE", &inv, compat)?;
            assert_eq!(code, Some(0), "{name}, {compat}");
            // Listed twice for each of the 5 states: the first value is freed
            // with its test. 18,000 when each test lists the filter.
            assert!(
                (300..1500).contains(&forced),
                "{name}, {compat}: {forced} values"
            );
            let (code, _) = check(name, "", "TRUE", &format!("~({inv})"), compat)?;
            assert_eq!(code, Some(12), "{name}, {compat}");
        }
    }
    Ok(())
}

/// The kept value is that of the bound values, the state and the successor
/// that the test reads.
#[test]
fn a_filter_written_in_the_test_follows_what_it_reads() -> TestResult {
    let test =
        |m: &str| format!(r"n \in Nat \ {{k \in 1..12 : Div(k, {m})}} <=> n % ({m} + 2) # 0");
    let (m, both) = (test("m"), test("(m + x)"));
    for (name, text) in [
        (
            "in-outer",
            format!(r"\A m \in 0..3 : \A n \in 1..12 : {both}"),
        ),
        (
            "in-inner",
            format!(r"\A n \in 1..12 : \A m \in 0..3 : {both}"),
        ),
        (
            "in-values",
            r"\A s \in SUBSET (1..4), n \in 1..4 :
                n \in Nat \ {k \in 1..4 : LET r == k IN r \in s /\ r > 0} <=> n \notin s"
                .to_owned(),
        ),
        (
            "in-tuples",
            r"\A p \in {<<i, {i, j}>> : i, j \in 1..4}, n \in 1..4 :
                n \in Nat \ {k \in 1..4 : LET r == k IN r \in p[2] /\ r > 0} <=> n \notin p[2]"
                .to_owned(),
        ),
        (
            "in-query",
            format!(r"\A m \in 0..2 : ENABLED (x' = m /\ \A n \in 1..12 : {both})"),
        ),
        (
            "in-successor",
            r"\A m \in 0..2 : ENABLED (x' = m /\ \A n \in 1..12 :
                n \in Nat \ {k \in 1..12 : Div(k, x')} <=> n % (m + 2) # 0)"
                .to_owned(),
        ),
        (
            "in-calls",
            format!(r"LET F[m \in 0..3] == (\A n \in 1..12 : {m}) /\ (m = 0 \/ F[m - 1]) IN F[3]"),
        ),
    ] {
        let whole = format!(r"x >= 0 /\ {text}");
        for (init, inv, exit) in [
            ("TRUE", whole.clone(), 0),
            ("TRUE", format!("~({whole})"), 12),
            (whole.as_str(), "x < 4".to_owned(), 12),
        ] {
            let init = format!("({init})");
            for compat in ["dive", "tlc"] {
                let (code, _) = check(name, "", &init, &inv, compat)?;
                assert_eq!(code, Some(exit), "{name}, {compat}: {init} {inv}");
            }
        }
    }
    Ok(())
}

/// An element that is not asked about still stops the run, at the first test
/// and at a later one.
#[test]
fn an_error_in_a_filter_written_in_the_test_stops_the_run() -> TestResult {
    for inv in [
        r"\A n \in 10..12 : n \in Nat \ {k \in 1..9 : k # 5 \/ 1 \div x = 1}",
        r"\A n \in 10..12 : n \in Nat \ {k \in 1..9 : k # 5 \/ 1 \div (12 - n) = 1}",
    ] {
        for compat in ["dive", "tlc"] {
            let (code, _) = check("inline-error", "", "TRUE", inv, compat)?;
            assert_eq!(code, Some(75), "{compat}: {inv}");
        }
    }
    Ok(())
}

/// A condition on integers that cannot fail needs no listing in the default
/// profile, whatever the bound value and the state are. One that may divide by
/// zero is evaluated on every element.
#[test]
fn a_condition_that_cannot_fail_is_not_evaluated_on_every_element() -> TestResult {
    for (inv, exit) in [
        (
            r"\A n \in 1..9 : n \in Nat \ {k \in 1..2000000000 : k % (x + 2) = 0} <=> n % (x + 2) # 0",
            0,
        ),
        (
            r"\A n \in 1..9 : n \in Nat \ {k \in 1..2000000000 : 24 % k = 0} <=> 24 % n # 0",
            0,
        ),
        (
            r"\A n \in 1..9, m \in 1..9 : n \in Nat \ {k \in 1..2000000000 : (k + x) % (m * m) = 0} <=> (n + x) % (m * m) # 0",
            0,
        ),
        (
            r"\A n \in 1..9, m \in 1..9 : n \in Nat \ {k \in 1..20 : (k + x) % (m * m) = 0} <=> (n + x) % m # 0",
            12,
        ),
        (r"5 \in Nat \ {k \in 1..9 : 7 % (k - x) = 9}", 76),
        (r"5 \in Nat \ {k \in 1..9 : 7 \div (x - k) = 9}", 76),
        (r"5 \in Nat \ {k \in -3..9 : 7 % (k * k) = 9}", 76),
    ] {
        let inv = format!("x = 0 \\/ ({inv})");
        let (code, _) = check("certain", "", "TRUE", &inv, "dive")?;
        assert_eq!(code, Some(exit), "{inv}");
    }
    Ok(())
}
