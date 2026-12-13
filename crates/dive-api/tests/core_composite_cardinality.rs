//! `Cardinality` of a function, record, product or powerset set is computed
//! from its operands' sizes, never by enumerating the set (#1772): exactly
//! in the default profile, within TLC's 32-bit sizes under `--compat=tlc`.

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
        "dive-composite-card-{name}-{compat_tlc}-{}",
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

/// Checks `Inv` over `x = 0` with `Next == UNCHANGED x`.
fn holds(name: &str, inv: &str, compat_tlc: bool) -> Value {
    check(
        name,
        &format!("VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        compat_tlc,
    )
}

/// Sets far too large to enumerate are sized exactly, and small ones, with
/// empty operands, keep their sizes.
#[test]
fn composite_sets_are_sized_exactly() {
    for (name, inv) in [
        ("Fcn", "Cardinality([1..(64 + x) -> BOOLEAN]) = 2^64"),
        (
            "Rec",
            "Cardinality([a : 1..(2^40 + x), b : BOOLEAN]) = 2^41",
        ),
        ("Prod", "Cardinality((1..(2^20 + x)) \\X (1..2^20)) = 2^40"),
        ("Powerset", "Cardinality(SUBSET (1..(64 + x))) = 2^64"),
        (
            "Nested",
            "Cardinality([1..(2 + x) -> SUBSET (1..40)]) = 2^80",
        ),
        (
            "Small",
            "Cardinality([1..(3 + x) -> 1..2]) = 8 /\\ Cardinality(SUBSET {1, 2, 3 + x}) = 8",
        ),
        (
            "Empty",
            "Cardinality([{} -> 1..(2 + x)]) = 1 /\\ Cardinality([1..(2 + x) -> {}]) = 0 \
             /\\ Cardinality([a : {}, b : 1..(2 + x)]) = 0",
        ),
    ] {
        let report = holds(name, inv, false);
        assert_eq!(report["verdict"], "success", "{name}: {report:#}");
    }
}

/// A state-level size reaches its violation, and the counterexample
/// validates.
#[test]
fn a_composite_size_violation_validates() {
    let report = check(
        "FcnFalse",
        "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
         Inv == Cardinality([1..(40 + x) -> BOOLEAN]) < 2^41\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        false,
    );
    assert_eq!(report["verdict"], "invariant-violation", "{report:#}");
    assert_eq!(report["counterexample"]["length"], 2, "{report:#}");
}

/// Under `--compat=tlc` a size within 32 bits is computed without
/// enumerating, and a larger one refuses by name instead of aborting.
#[test]
fn compat_tlc_sizes_within_32_bits_and_refuses_beyond() {
    let report = holds(
        "TlcFcn",
        "Cardinality([1..(30 + x) -> BOOLEAN]) = 2^30",
        true,
    );
    assert_eq!(report["verdict"], "success", "{report:#}");
    for (name, inv) in [
        ("TlcBigFcn", "Cardinality([1..(64 + x) -> BOOLEAN]) > 0"),
        ("TlcBigPowerset", "Cardinality(SUBSET (1..(64 + x))) > 0"),
    ] {
        let report = holds(name, inv, true);
        assert_eq!(report["verdict"], "unsupported", "{name}: {report:#}");
    }
}

/// A size with more than 2^20 bits refuses by name.
#[test]
fn an_astronomical_size_refuses_by_name() {
    let report = holds("Huge", "Cardinality(SUBSET (1..(2^30 + x))) > 0", false);
    assert_eq!(report["verdict"], "unsupported", "{report:#}");
    assert!(
        report["message"]
            .as_str()
            .is_some_and(|m| m.contains("more than 2^(2^20) elements")),
        "{report:#}"
    );
}

/// Emptiness decides before any operand is sized, so an empty factor,
/// field, domain or range answers even beside an operand too large to size.
#[test]
fn an_empty_operand_decides_before_the_size_cap() {
    for (name, inv) in [
        (
            "EmptyFactor",
            "Cardinality((SUBSET (1..(2^20 + x))) \\X {}) = 0",
        ),
        (
            "EmptyDomain",
            "Cardinality([{} -> SUBSET SUBSET (1..(30 + x))]) = 1",
        ),
        (
            "EmptyIntervalDomain",
            "Cardinality([1..x -> SUBSET (1..(2^21 + x))]) = 1",
        ),
        (
            "EmptyField",
            "Cardinality([a : SUBSET SUBSET (1..(30 + x)), c : {}]) = 0",
        ),
    ] {
        let report = holds(name, inv, false);
        assert_eq!(report["verdict"], "success", "{name}: {report:#}");
    }
}
