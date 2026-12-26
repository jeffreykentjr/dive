//! Split roles retain uncaptured operator substitutions without running them.
use crate::agreed;
const AGREED: &str = include_str!("fixtures/agreed/core_split_operators.json");
use dive_api::trace::{Check, SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::json;
use std::path::PathBuf;

#[test]
fn split_operator_substitutions_preserve_verdicts_counts_and_words()
-> Result<(), Box<dyn std::error::Error>> {
    let root =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/core-split-operators");
    // Pinned TLC 2026.10.06.014338 confirms holding 4/3/3, the step
    // violation 2/2/2 (code 2110), and the initial violation's code 2107.
    for compat_tlc in [false, true] {
        for (config, verdict, generated, distinct, depth, code) in [
            ("Holding", "success", 4, 3, 3, 2193),
            ("Violation", "invariant-violation", 2, 2, 2, 2110),
            ("InitialViolation", "invariant-violation", 1, 1, 1, 2107),
        ] {
            let request = CheckRequest {
                file: root.join("SplitOperators.tla"),
                config: Some(root.join(format!("{config}.cfg"))),
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                compat_tlc,
                ..Default::default()
            };
            let reference = check_file(&request)?;
            let report = check_file(&request)?;
            let doc = report.to_json();
            assert_eq!(doc["engine"], "core");
            assert_eq!(doc["verdict"], verdict, "{config}: {doc}");
            assert_eq!(doc["statistics"]["generated"], generated);
            assert_eq!(doc["statistics"]["distinct"], distinct);
            assert_eq!(doc["statistics"]["depth"], depth);
            assert_eq!(doc["tlc"]["code"], code);
            assert_eq!(
                report.exit_code_for(ExitConvention::Tlc),
                if code == 2193 { 0 } else { 12 }
            );
            for field in ["verdict", "statistics", "property", "tlc"] {
                agreed::check_eq(
                    AGREED,
                    "split_operator_substitutions_preserve_verdicts_counts_and_words/0",
                    &(doc[field]),
                    &(reference.to_json()[field]),
                );
            }
            assert_eq!(doc["output"], json!([]), "unused callbacks stay unused");
            if code != 2193 {
                let model = SpecModel::load(
                    &request.file,
                    request.config.as_ref().ok_or("config")?,
                    &TraceOptions {
                        compat_tlc,
                        run: Some((0, 0)),
                        ..Default::default()
                    },
                )?;
                let trace = &doc["counterexample"]["trace"];
                assert_eq!(
                    model.validate(&TraceDoc::from_json(trace)?).validation,
                    Validation::Valid
                );
                let mut wrong_initial = trace.clone();
                wrong_initial["states"][0]["values"]["x"] = json!(9);
                assert!(matches!(
                    model.validate(&TraceDoc::from_json(&wrong_initial)?).validation,
                    Validation::Invalid(ref error) if error.check == Check::Init
                ));
                if code == 2110 {
                    let mut wrong_next = trace.clone();
                    wrong_next["states"][1]["values"]["x"] = json!(2);
                    assert!(matches!(
                        model.validate(&TraceDoc::from_json(&wrong_next)?).validation,
                        Validation::Invalid(ref error) if error.check == Check::Next
                    ));
                }
                let mut false_ending = trace.clone();
                false_ending["ending"]["name"] = json!("Inv");
                let holding = SpecModel::load(
                    &request.file,
                    &root.join("Holding.cfg"),
                    &TraceOptions {
                        compat_tlc,
                        run: Some((0, 0)),
                        ..Default::default()
                    },
                )?;
                assert!(
                    matches!(holding.validate(&TraceDoc::from_json(&false_ending)?).validation,
                    Validation::Invalid(ref error) if error.check == Check::Ending)
                );
            }
        }
    }
    Ok(())
}

/// Pinned TLC reaches 0, 1 and 2 through each of the three operators.
/// The forwarded call violates Low at the last of those states.
#[test]
fn comparisons_survive_splitting_and_replay() -> Result<(), Box<dyn std::error::Error>> {
    let root =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/core-split-operators");
    for compat_tlc in [false, true] {
        for action in ["Direct", "Nested", "Indirect"] {
            let config = root.join(format!("{action}.cfg"));
            let request = CheckRequest {
                file: root.join("Compare.tla"),
                config: Some(config.clone()),
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                compat_tlc,
                ..Default::default()
            };
            let report = check_file(&request)?;
            let row = report.to_json();
            assert_eq!(row["engine"], "core");
            for field in ["generated", "distinct", "depth"] {
                assert_eq!(row["statistics"][field], 3, "{action} {row}");
            }
            if action == "Indirect" {
                assert_eq!(row["verdict"], "invariant-violation");
                assert_eq!(row["property"], "Low");
                assert_eq!(report.exit_code_for(ExitConvention::Tlc), 12);
                let model = SpecModel::load(
                    &request.file,
                    &config,
                    &TraceOptions {
                        compat_tlc,
                        run: Some((0, 0)),
                        ..Default::default()
                    },
                )?;
                let trace = TraceDoc::from_json(&row["counterexample"]["trace"])?;
                assert_eq!(model.validate(&trace).validation, Validation::Valid);
            } else {
                assert_eq!(row["verdict"], "success");
                assert_eq!(report.exit_code_for(ExitConvention::Tlc), 0);
            }
        }
    }
    Ok(())
}

#[test]
fn captured_operator_substitutions_keep_their_named_refusal()
-> Result<(), Box<dyn std::error::Error>> {
    let root =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/core-split-operators");
    for compat_tlc in [false, true] {
        let request = CheckRequest {
            file: root.join("CapturedOperators.tla"),
            config: Some(root.join("Captured.cfg")),
            workers: Some(1),
            seed: Some(0),
            fp: Some(0),
            compat_tlc,
            ..Default::default()
        };
        // Only the retired reference engine ran this (#791, #910).
        let core = check_file(&request)?;
        let report = core.to_json();
        assert_eq!(core.verdict(), "unsupported", "{report}");
        assert_eq!(
            report["message"],
            "an INSTANCE substitution of an operator by a non-top-level operator (M1 core)"
        );
        assert!(report["counterexample"].is_null());
        assert!(report["tlc"].is_null());
    }
    Ok(())
}

#[test]
fn repeated_split_calls_keep_parameters_guard_sites_and_replay()
-> Result<(), Box<dyn std::error::Error>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/core-split-bodies");
    for compat_tlc in [false, true] {
        let mut request = CheckRequest {
            file: root.join("SplitBodies.tla"),
            config: Some(root.join("Holding.cfg")),
            workers: Some(1),
            seed: Some(1),
            fp: Some(0),
            compat_tlc,
            ..Default::default()
        };
        let report = check_file(&request)?.to_json();
        assert_eq!(report["verdict"], "success");
        assert_eq!(report["statistics"]["distinct"], 4);
        assert_eq!(report["statistics"]["generated"], 21);
        assert_eq!(report["statistics"]["depth"], 2);
        let metrics = &report["core"]["metrics"];
        // The original expansion of these 32 calls emitted 801 value nodes.
        assert!(metrics["plan"]["nodes"].as_u64().is_some_and(|n| n < 200));
        let sites = metrics["memo"].as_array().ok_or("memo sites")?;
        assert_eq!(sites.len(), 64);
        for [source, order] in sites.as_chunks::<2>().0 {
            assert_eq!(source["site"], order["site"]);
            assert_eq!(source["lookups"], 4);
            assert_eq!(order["lookups"], 1);
        }

        let cfg = root.join("Violation.cfg");
        request.config = Some(cfg.clone());
        let report = check_file(&request)?.to_json();
        assert_eq!(report["verdict"], "invariant-violation");
        assert_eq!(report["property"], "Bound");
        assert_eq!(report["statistics"]["generated"], 6);
        assert_eq!(report["statistics"]["distinct"], 4);
        assert_eq!(report["statistics"]["depth"], 2);
        let model = SpecModel::load(
            &request.file,
            &cfg,
            &TraceOptions {
                compat_tlc,
                run: Some((1, 0)),
                ..Default::default()
            },
        )?;
        let trace = TraceDoc::from_json(&report["counterexample"]["trace"])?;
        assert_eq!(model.validate(&trace).validation, Validation::Valid);
    }
    Ok(())
}

#[test]
fn intervening_actions_can_change_function_application_compilation()
-> Result<(), Box<dyn std::error::Error>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/core-split-bodies");
    // The first Partial is disabled. Total registers a definition thunk at
    // an offset also used by Partial's LET. Reusing the first Partial's
    // eager function application for the second occurrence forces 1 / 0.
    for compat_tlc in [false, true] {
        let report = check_file(&CheckRequest {
            file: root.join("Interleaved.tla"),
            config: Some(root.join("Next.cfg")),
            workers: Some(1),
            seed: Some(1),
            fp: Some(0),
            compat_tlc,
            ..Default::default()
        })?
        .to_json();
        assert_eq!(report["verdict"], "success", "{report}");
        assert_eq!(report["statistics"]["distinct"], 2);
        assert_eq!(report["statistics"]["generated"], 5);
        assert_eq!(report["statistics"]["depth"], 2);
    }
    Ok(())
}

#[test]
fn split_occurrences_still_cross_the_plan_fold_budget() -> Result<(), Box<dyn std::error::Error>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/core-split-bodies");
    let report = check_file(&CheckRequest {
        file: root.join("FoldBudget.tla"),
        config: Some(root.join("Next.cfg")),
        workers: Some(1),
        seed: Some(1),
        fp: Some(0),
        ..Default::default()
    })?
    .to_json();
    assert_eq!(report["verdict"], "success");
    assert_eq!(report["statistics"]["distinct"], 2);
    assert_eq!(report["statistics"]["generated"], 483);
    // The near-boundary occurrences reuse completed folds. Recompiling
    // whenever less than one full per-fold allowance remained spent 96,504.
    assert!(
        report["core"]["metrics"]["plan"]["fold_fuel"]
            .as_u64()
            .is_some_and(|fuel| fuel < dive_core::compile::FOLD_FUEL)
    );
    // The last 37 occurrences force the unfolded LET once in each state.
    assert_eq!(report["core"]["metrics"]["thunks"]["forced"], 74);
    Ok(())
}

const SPLIT_SETS: &str = r"---- MODULE SplitSets ----
EXTENDS Naturals
CONSTANT K
VARIABLE x
Accept == {n \in Nat : n = 0}
Reject == {n \in Nat : n = 1}
Init == x = 0
Step == x < 2 /\ x' = x + 1
Act(s) == 0 \in s /\ Step
Guard(s) == (x < 0 => s # {}) /\ Step
Outer(s) == LET Inner(a) == a = 1 /\ 0 \in s /\ Step IN Inner(1)
Unreached == Guard(Accept)
Negative == Act(Reject)
First == Act(Reject) \/ Act(Accept)
Last == Act(Accept) \/ Act(Reject)
Flat == Act({}) \/ Act(Accept)
Twice == Act(Accept) \/ Act(Accept)
Deep == Outer(Accept)
Alias == Reject
Configured == Act(K)
Redirect == Act(Alias)
Local == Act(LET L == Accept IN L)
Inline == Act({n \in Nat : n = 1}) \/ Act({n \in Nat : n = 0})
Multi(s) == (0 \in s /\ Step) \/ (0 \in s /\ x = 1 /\ x' = 8)
Both == Multi({n \in Nat : n = 1}) \/ Multi({n \in Nat : n = 0})
Reverse == Multi({n \in Nat : n = 0}) \/ Multi({n \in Nat : n = 1})
Capture(m) == Multi({n \in Nat : n = m})
Captured == Capture(1) \/ Capture(0)
Give(s,m) == (m = 1 /\ 0 \in s /\ Step) \/ (0 \in s /\ m = 1 /\ x = 1 /\ x' = 8)
Take(m,flag) == Give({n \in Nat : flag /\ n = m}, 1)
Shadow == Take(0, TRUE)
RejectBoth == Take(0, FALSE) \/ Take(1, TRUE)
Still(s) == (0 \in s /\ Step) \/ (0 \in s /\ UNCHANGED x)
Stutter == Still({n \in Nat : TRUE})
Bad == x < 8
Small == x < 2
====";

/// Keep a filter over Nat lazy even when its split action has the same
/// expression and parameter slots as another occurrence with a different
/// argument. A regression here fails without allocating an enormous set.
#[test]
fn split_actions_keep_distinct_lazy_arguments() -> Result<(), Box<dyn std::error::Error>> {
    let source = SPLIT_SETS;
    let dir = std::env::temp_dir().join(format!("dive-split-sets-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("SplitSets.tla");
    let config = dir.join("SplitSets.cfg");
    std::fs::write(&file, source)?;
    for (next, generated, distinct) in [
        ("Unreached", 3, 3),
        ("Negative", 1, 1),
        ("First", 3, 3),
        ("Last", 3, 3),
        ("Flat", 3, 3),
        ("Twice", 5, 3),
        ("Deep", 3, 3),
        ("Configured", 3, 3),
        ("Redirect", 3, 3),
        ("Local", 3, 3),
        ("Inline", 3, 3),
        ("Both", 4, 4),
        ("Reverse", 4, 4),
        ("Stutter", 6, 3),
        ("Captured", 4, 4),
        ("Shadow", 4, 4),
        ("RejectBoth", 1, 1),
    ] {
        let multi = matches!(next, "Both" | "Reverse" | "Captured" | "Shadow");
        let violation = multi || matches!(next, "First" | "Inline");
        let property = if multi { "Bad" } else { "Small" };
        let mut cfg = format!(
            "CONSTANT K <- Accept\nCONSTANT Alias <- Accept\nINIT Init\nNEXT {next}\nCHECK_DEADLOCK FALSE\n"
        );
        if violation {
            use std::fmt::Write;
            writeln!(cfg, "INVARIANT {property}")?;
        }
        std::fs::write(&config, &cfg)?;
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(config.clone()),
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                compat_tlc,
                ..Default::default()
            })?;
            let status = report.exit_code_for(ExitConvention::Tlc);
            let doc = report.to_json();
            assert_eq!(status, if violation { 12 } else { 0 }, "{next}: {doc}");
            assert_eq!(doc["statistics"]["generated"], generated, "{next}");
            assert_eq!(doc["statistics"]["distinct"], distinct, "{next}");
            assert_eq!(
                doc["statistics"]["depth"],
                if multi { 3 } else { distinct },
                "{next}"
            );
            if violation {
                assert_eq!(doc["property"], property);
                let model = SpecModel::from_source(
                    "SplitSets.tla",
                    source,
                    &cfg,
                    &TraceOptions {
                        compat_tlc,
                        run: Some((0, 0)),
                        ..Default::default()
                    },
                )?;
                let mut trace = doc["counterexample"]["trace"].clone();
                assert_eq!(
                    model.validate(&TraceDoc::from_json(&trace)?).validation,
                    Validation::Valid
                );
                trace["states"][1]["values"]["x"] = json!(2);
                assert!(matches!(
                    model.validate(&TraceDoc::from_json(&trace)?).validation,
                    Validation::Invalid(ref e) if e.check == Check::Next
                ));
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
#[allow(clippy::expect_used, reason = "fixed split action fixture")]
fn only_pure_single_leaf_calls_can_replace_split_bindings() {
    let source = r#"---- MODULE Bindings ----
EXTENDS Naturals, TLC
VARIABLE x
CONSTANT K
Init == x = 0
Pure == 1
Effect == Print(1, 1)
Alias == 1
Act(s, k) == k = 1 /\ 0 \in s /\ x' = x + 1
Branch(s) == (0 \in s /\ x' = 0) \/ (1 \in s /\ x' = 1)
One == Act({n \in Nat : TRUE}, K)
ByName == Act({n \in Nat : TRUE}, Alias)
Two == Branch({n \in Nat : TRUE})
Capture(m) == Branch({n \in Nat : n = m})
Captured == Capture(0)
Composite == Capture(<<0>>)
ViaConst == Branch({n \in Nat : n = K})
ViaDef == Branch({n \in Nat : n = Alias})
Read(key) == Print(key, 1)
ViaStd == Branch({n \in Nat : n = TLCGet("config")})
===="#;
    let analysis =
        dive_sema::analyze_source("Bindings.tla", source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = std::sync::Arc::new(dive_ir::lower(&analysis).expect("IR"));
    for (next, target, leaves, recompile) in [
        ("One", "Pure", 1, true),
        ("One", "Effect", 1, false),
        ("ByName", "Effect", 1, false),
        ("Two", "Pure", 2, false),
        ("Captured", "Pure", 2, false),
        ("Composite", "Pure", 2, false),
        ("ViaConst", "Effect", 2, false),
        ("ViaDef", "Effect", 2, false),
        ("ViaStd", "Pure", 2, false),
    ] {
        let extra = if next == "ViaStd" {
            "CONSTANT TLCGet <- Read\n"
        } else {
            ""
        };
        let cfg = dive_config::parse(&format!(
            "INIT Init\nNEXT {next}\nCONSTANT K <- {target}\nCONSTANT Alias <- {target}\n{extra}"
        ))
        .into_config()
        .expect("config");
        for opts in [
            dive_model::BindOptions::dive(),
            dive_model::BindOptions::tlc(),
        ] {
            let model = dive_model::bind(ir.clone(), &cfg, &opts).expect("bind");
            assert_eq!(model.actions.len(), leaves);
            if let [first, second] = &model.actions[..] {
                assert_ne!(first.id(), second.id());
                assert_ne!(first.expr(), second.expr());
                assert_ne!(first.label(), second.label());
                for action in [first, second] {
                    let slot = dive_ir::LocalRef {
                        up: 0,
                        slot: dive_ir::Slot(0),
                    };
                    let value = model.evaluator.scope_slot(&action.scope(), slot);
                    let value = match value {
                        dive_eval::SlotView::Value(value) => Some(value),
                        _ => None,
                    }
                    .expect("bound filter");
                    assert_eq!(
                        model.evaluator.split_filter_origin(&value).is_some(),
                        next == "Two",
                        "{next} with {target}"
                    );
                    assert_eq!(
                        model.evaluator.split_filter_parameters(&value).is_some(),
                        matches!(next, "Two" | "Captured"),
                        "{next} with {target}"
                    );
                }
            }
            for action in &model.actions {
                assert_eq!(
                    action.compilation_predicate().0 != action.expr(),
                    recompile,
                    "{next} with {target}"
                );
            }
        }
    }
}
