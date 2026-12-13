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
        file: module.clone(),
        config: Some(config.clone()),
        workers: Some(1),
        seed: Some(0),
        compat_tlc,
        ..dive_api::CheckRequest::default()
    };
    let checked = dive_api::check_file(&request).expect("check runs");
    let mut report = checked.to_json();
    report["exit"] = Value::from(checked.exit_code());
    // Every counterexample passes the independent validator (dive-trace).
    if !report["counterexample"]["trace"].is_null() {
        let model = dive_api::trace::SpecModel::load(
            &module,
            &config,
            &dive_api::trace::TraceOptions {
                compat_tlc,
                run: Some((0, 0)),
                ..Default::default()
            },
        )
        .expect("trace model");
        let trace = dive_api::trace::TraceDoc::from_json(&report["counterexample"]["trace"])
            .expect("trace document");
        assert_eq!(
            model.validate(&trace).validation,
            dive_api::trace::Validation::Valid,
            "{report:#}"
        );
    }
    report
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

/// A false state-level fact about a big interval is a violation, not a
/// refusal, and its counterexample validates.
#[test]
fn a_false_big_interval_fact_is_a_violation() {
    let report = check(
        "BigFalse",
        "VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
         Inv == Cardinality(0..(2^64 + x)) = 2^64 + x\n",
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

/// `Cardinality` is exact at and past `2^63`, where it once saturated to
/// `2^63 - 1`: in constant expressions (an `ASSUME` and a constant
/// invariant) and in state-level ones.
#[test]
fn cardinality_is_exact_around_2_63() {
    let report = check(
        "BigCard",
        r"VARIABLE x
M == 2^63
Init == x \in {0, 1}
Next == UNCHANGED x
ASSUME /\ Cardinality(1..(M-1)) = M-1
       /\ Cardinality(1..M) = M
       /\ Cardinality(1..(2*M-1)) = 2*M-1
       /\ Cardinality(1..M) # M-1
Const == /\ Cardinality(1..(M-1)) = M-1
         /\ Cardinality(1..M) = M
         /\ Cardinality(1..(2*M-1)) = 2*M-1
         /\ Cardinality(1..M) # M-1
State == /\ Cardinality(1..(M-1+x)) = M-1+x
         /\ Cardinality(1..(M+x)) = M+x
         /\ Cardinality(1..(2*M-1-x)) = 2*M-1-x
         /\ Cardinality(1..(M+x)) # M-1+x",
        "INIT Init\nNEXT Next\nINVARIANT Const\nINVARIANT State\n",
        false,
    );
    assert_eq!(
        counts(&report),
        (
            Value::from("success"),
            Value::from(4),
            Value::from(2),
            Value::from(1)
        ),
        "{report:#}"
    );
}

/// A state-level `Cardinality` past `2^63` reaches its violation, and the
/// validator agrees with the counterexample.
#[test]
fn a_cardinality_past_2_63_violation_validates() {
    let report = check(
        "BigCardFalse",
        "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
         Inv == Cardinality(0..(2^63 + x)) < 2^63 + 3\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        false,
    );
    assert_eq!(report["verdict"], "invariant-violation", "{report:#}");
    assert_eq!(report["counterexample"]["length"], 3, "{report:#}");
}

/// Subset violations decided from interval ends validate: against `Nat`
/// with a big end, and between inline intervals too wide to enumerate.
#[test]
fn subset_violations_from_interval_ends_validate() {
    for (name, body, length) in [
        (
            "BigSubNat",
            "VARIABLE x\nInit == x = 2\nNext == x' = x - 1\n\
             Inv == (x..2^62) \\subseteq Nat\n",
            4,
        ),
        (
            "BigSubInterval",
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
             Inv == (0..(2^59 + x)) \\subseteq (0..(2^59 + 2))\n",
            4,
        ),
    ] {
        let report = check(name, body, "INIT Init\nNEXT Next\nINVARIANT Inv\n", false);
        assert_eq!(
            report["verdict"], "invariant-violation",
            "{name}: {report:#}"
        );
        assert_eq!(
            report["counterexample"]["length"], length,
            "{name}: {report:#}"
        );
    }
}

/// `CHOOSE` and `{y \in S : P}` stream an interval TLC could enumerate,
/// past the 2^24 materialization cap, in both profiles.
#[test]
fn choose_and_filter_stream_a_20_million_interval() {
    for compat_tlc in [false, true] {
        for (name, inv) in [
            (
                "Choose20M",
                "(CHOOSE y \\in 1..(20000000 + x) : y = 19999999) = 19999999",
            ),
            ("Filter20M", "{y \\in 1..(20000000 + x) : y = 1} = {1}"),
        ] {
            let report = check(
                name,
                &format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n"),
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                compat_tlc,
            );
            assert_eq!(
                counts(&report),
                (
                    Value::from("success"),
                    Value::from(2),
                    Value::from(1),
                    Value::from(1)
                ),
                "{name} {compat_tlc}: {report:#}"
            );
        }
    }
}

/// Above dive's enumeration limit of 2^31 - 1 elements, a filter over an
/// interval, inline or big, refuses by name from its ends, as `\A` does.
/// `CHOOSE` finds an early witness there, in the interval or its powerset;
/// it refuses only after 2^31 - 1 candidates without one (a unit test of
/// `CandidateCap` in dive-core covers that at a lowered cap).
#[test]
fn past_the_enumeration_limit_filters_refuse_and_choose_streams() {
    let run = |name: &str, inv: &str| {
        check(
            name,
            &format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            false,
        )
    };
    for (name, hi) in [("Inline", "2^31"), ("Big", "2^62")] {
        let filtering = "filtering an interval larger than dive's enumeration limit";
        let report = run(
            &format!("Filter{name}"),
            &format!("{{y \\in x..(x + {hi}) : y < 3}} = 0..2"),
        );
        assert_eq!(report["verdict"], "unsupported", "{name}: {report:#}");
        assert!(
            report["message"]
                .as_str()
                .is_some_and(|m| m.contains(filtering)),
            "{name}: {report:#}"
        );
        // `CHOOSE` searches such an interval, and its powerset (the empty
        // set first), in order as on main: an early witness is exact.
        let empty = run(
            &format!("ChooseEmpty{name}"),
            &format!("(CHOOSE s \\in SUBSET (x..(x + {hi})) : s = {{}}) = {{}}"),
        );
        assert_eq!(empty["verdict"], "success", "{name}: {empty:#}");
        let early = run(
            &format!("ChooseEarly{name}"),
            &format!("(CHOOSE y \\in x..(x + {hi}) : y = x) = 0"),
        );
        assert_eq!(early["verdict"], "success", "{name}: {early:#}");
        let forall = run(
            &format!("Forall{name}"),
            &format!("\\A y \\in x..(x + {hi}) : y >= x"),
        );
        assert_eq!(forall["verdict"], "unsupported", "{name}: {forall:#}");
    }
}

/// `CHOOSE y \in 2^62..2^63 : y = 2^62` finds its first candidate.
#[test]
fn choose_finds_an_early_witness_in_a_big_interval() {
    let report = check(
        "ChooseBigEarly",
        "VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
         Inv == (CHOOSE y \\in (2^62 + x)..(2^63 + x) : y = 2^62 + x) = 2^62\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        false,
    );
    assert_eq!(report["verdict"], "success", "{report:#}");
}
