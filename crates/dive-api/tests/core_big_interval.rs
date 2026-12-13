//! Intervals whose ends lie outside the core's inline 61-bit range (#1761).
//!
//! In the default profile integers are unbounded, so `a..b` is a set of
//! mathematical integers for any ends: membership, `Cardinality`, equality
//! and subset decide from the ends, and enumeration yields big integers.
//! `--compat=tlc` keeps TLC's 32-bit overflow errors.

#![allow(clippy::expect_used, reason = "test fixtures")]

use serde_json::Value;

struct Directory(std::path::PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Checks `body` (the definitions after `EXTENDS`) with `cfg`.
fn check(name: &str, body: &str, cfg: &str, compat_tlc: bool) -> Value {
    let folder = Directory(std::env::temp_dir().join(format!(
        "dive-big-interval-{name}-{compat_tlc}-{}",
        std::process::id()
    )));
    let _ = std::fs::remove_dir_all(&folder.0);
    std::fs::create_dir_all(&folder.0).expect("temporary directory");
    let module = folder.0.join(format!("{name}.tla"));
    let config = folder.0.join(format!("{name}.cfg"));
    std::fs::write(
        &module,
        format!("---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\n{body}\n====\n"),
    )
    .expect("module");
    std::fs::write(&config, cfg).expect("config");
    let request = dive_api::CheckRequest {
        file: module,
        config: Some(config),
        workers: Some(1),
        seed: Some(0),
        compat_tlc,
        ..dive_api::CheckRequest::default()
    };
    dive_api::check_file(&request)
        .expect("check runs")
        .to_json()
}

fn counts(v: &Value) -> (Value, Value, Value, Value) {
    (
        v["verdict"].clone(),
        v["statistics"]["generated"].clone(),
        v["statistics"]["distinct"].clone(),
        v["statistics"]["depth"].clone(),
    )
}

const FACTS: &str = r"CONSTANT C
VARIABLE x
B == 2^64
BigC == 2^63
Init == x \in C..C+2
Next == UNCHANGED x
Inv ==
    /\ x \in C..C+2
    /\ x \notin (C+3)..(C+9)
    /\ B \in 0..B /\ B + 1 \notin 0..B /\ -1 \notin 0..B
    /\ 0 \in (-B)..B /\ -B \in (-B)..B /\ -B - 1 \notin (-B)..B
    /\ Cardinality(1..10^40) = 10^40
    /\ Cardinality(C..C+2) = 3
    /\ Cardinality(B..(B-1)) = 0
    /\ (0..B) = (0..B)
    /\ (0..B) # (0..(B+1))
    /\ (0..B) # (0..5)
    /\ (B..(B-1)) = {}
    /\ (B..(B-1)) = (5..4)
    /\ (C..C+2) = {C, C+1, C+2}
    /\ (C..C+2) # {C, C+2}
    /\ (1..B) \subseteq (0..(B+1))
    /\ ~((0..(B+1)) \subseteq (1..B))
    /\ (B..(B-1)) \subseteq (0..1)
    /\ (0..B) \subseteq Nat
    /\ ~(((-B)..0) \subseteq Nat)
    /\ ((-B)..B) \subseteq Int
    /\ {C+1} \subseteq C..C+2
    /\ ~({C+3} \subseteq C..C+2)
    /\ (C..C+2) \subseteq {C, C+1, C+2, 0}
    /\ \E y \in C..C+2 : y = x
    /\ \A y \in C..C+2 : y >= C
    /\ {y - C : y \in C..C+2} = 0..2
    /\ {y - B : y \in B..(B+1000)} = 0..1000
    /\ Cardinality({y \in B..(B+1000) : y % 2 = 0}) = 501
    /\ (CHOOSE y \in C..C+2 : y > C) = C + 1
";

/// Every fact holds, and each of the three initial states (big integers,
/// drawn from `C..C+2` for `C <- BigC`) is its own successor.
#[test]
fn big_interval_operations_decide_exactly() {
    let report = check(
        "BigFacts",
        FACTS,
        "CONSTANT C <- BigC\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        false,
    );
    assert_eq!(
        counts(&report),
        (
            Value::from("success"),
            Value::from(6),
            Value::from(3),
            Value::from(1)
        ),
        "{report:#}"
    );
}

/// The same facts with `C` read from the cfg file, which holds integers of
/// any size in the default profile (D-052). Under `--compat=tlc` the cfg
/// reader rejects the numeral as TLC does: `GENERAL`, exit 255.
#[test]
fn a_big_cfg_constant_bounds_an_interval() {
    let cfg = "CONSTANT C = 9223372036854775808\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let report = check("BigCfgFacts", FACTS, cfg, false);
    assert_eq!(
        counts(&report),
        (
            Value::from("success"),
            Value::from(6),
            Value::from(3),
            Value::from(1)
        ),
        "{report:#}"
    );
    let tlc = check("BigCfgFacts", FACTS, cfg, true);
    assert_eq!(tlc["tlc"]["name"], "GENERAL", "{tlc:#}");
    assert_eq!(tlc["tlc"]["verified"], true, "{tlc:#}");
    assert_eq!(tlc["exit"], 255, "{tlc:#}");
}

/// A false fact about a big interval is a violation, not a refusal.
#[test]
fn a_false_big_interval_fact_is_a_violation() {
    let report = check(
        "BigFalse",
        "VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
         Inv == Cardinality(0..2^64) = 2^64\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        false,
    );
    assert_eq!(report["verdict"], "invariant-violation", "{report:#}");
}

/// `--compat=tlc` keeps TLC's 32-bit integers: the end `2^64` overflows.
#[test]
fn compat_tlc_keeps_the_overflow_error() {
    let report = check(
        "BigCompat",
        "VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == 2^64 \\in 0..2^64\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        true,
    );
    assert_ne!(report["verdict"], "success", "{report:#}");
    assert_ne!(report["verdict"], "unsupported", "{report:#}");
    assert!(report.to_string().contains("Overflow"), "{report:#}");
}
