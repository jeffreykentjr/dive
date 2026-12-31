//! Fresh serialized proof of primitive Next errors before temporal row completion.
use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, check_file};
use serde_json::json;
use std::path::PathBuf;
type TestResult = Result<(), Box<dyn std::error::Error>>;
fn fixture() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/core-liveness/GenError/GenError.tla")
}

#[test]
fn a_later_next_error_is_reported_where_core_reaches_it() -> TestResult {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
        "../../conformance/corpus/next-error-temporal/specifications/LaterTableauNextError/LaterTableauNextError.tla",
    );
    let config = file.with_extension("cfg");
    let load = |compat_tlc| {
        SpecModel::load(
            &file,
            &config,
            &TraceOptions {
                compat_tlc,
                run: Some((0, 0)),
                ..TraceOptions::default()
            },
        )
    };
    let (model, compat) = (load(false)?, load(true)?);
    for workers in [1, 4] {
        let check = |compat_tlc| {
            check_file(&CheckRequest {
                file: file.clone(),
                config: Some(config.clone()),
                compat_tlc,
                seed: Some(0),
                fp: Some(0),
                workers: Some(workers),
                ..CheckRequest::default()
            })
        };
        // `--compat=tlc`: TLC's tableau check of `x = 0` may fail first.
        let refused = check(true)?.to_json();
        assert_eq!(refused["verdict"], "unsupported", "{refused}");
        {
            let report = check(false)?;
            // D-053: Core reports the Next error it reaches at `x = 0`
            // (division by zero, 2179, exit 255). TLC names the tableau
            // check of `x = 0` from `x = 3` first.
            assert_eq!(report.exit_code_for(dive_api::ExitConvention::Tlc), 255);
            let json = report.to_json();
            assert_eq!(json["verdict"], "evaluation-error", "{json}");
            assert_eq!(json["error_site"], "next-state", "{json}");
            assert_eq!(json["tlc"]["code"], 2179, "{json}");
            assert_eq!(json["statistics"]["distinct"], 2, "{json}");
            assert_eq!(json["statistics"]["generated"], 2, "{json}");
            assert_eq!(json["statistics"]["left_on_queue"], 0, "{json}");
            assert_eq!(json["statistics"]["depth"], 2, "{json}");
            let wire = &json["counterexample"]["trace"];
            assert_eq!(wire["states"].as_array().map(Vec::len), Some(2), "{json}");
            let proof = model.try_validate(&TraceDoc::from_json(wire)?)?;
            assert_eq!(proof.validation, Validation::Valid, "{proof:?}");
            tableau_successor_word(&model, wire)?;
            tableau_successor_word(&compat, wire)?;
        }
    }
    Ok(())
}

/// D-053: a spec with several evaluation errors. The default profile reports
/// the later Next error Core reaches, with a word the validator confirms;
/// TLC may report another error first. `--compat=tlc` refuses by name unless
/// no other error can come first. A Next error on an initial state keeps its
/// own refusal in both profiles.
#[test]
#[allow(
    clippy::too_many_lines,
    reason = "one table of review repros, each checked in both profiles"
)]
fn a_later_next_error_among_several_errors_is_reported_by_default_and_refused_in_compat()
-> TestResult {
    let scratch = std::env::temp_dir().join(format!("dive-d053-{}", std::process::id()));
    std::fs::create_dir_all(&scratch)?;
    let file = scratch.join("Probe.tla");
    let config = file.with_extension("cfg");
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )?;
    let level_two = "\\/ x = 0 /\\ x' \\in {1, 2}\n        \\/ x = 1 /\\ x' = 3\n        \\/ x = 2 /\\ x' = 1 \\div (x - 2)\n        \\/ x = 3 /\\ x' = 3";
    for (name, init, next, extra, live, initial) in [
        // TLC checks `Q` on 3, the successor of the earlier sibling 1.
        (
            "L2Assert",
            "x = 0",
            level_two,
            "",
            "<>(Assert(x # 3, \"tab\") /\\ x = 7)",
            false,
        ),
        (
            "L2Dom",
            "x = 0",
            level_two,
            "f == [i \\in {0, 1, 2} |-> 0]\n",
            "<>(f[x] = 1)",
            false,
        ),
        (
            "GtD2Assert",
            "x = 0",
            level_two,
            "",
            "<>(IF x = 3 THEN Assert(x # 3, \"q\") ELSE FALSE)",
            false,
        ),
        // TLC reports the tuple error on 1 -> 5 -> 6 first.
        (
            "TwoInit",
            "x \\in {1, 2}",
            "\\/ x = 1 /\\ x' = 5\n        \\/ x = 5 /\\ x' = 6\n        \\/ x = 6 /\\ x' = 6\n        \\/ x = 2 /\\ x' = 0\n        \\/ x = 0 /\\ x' = 1 \\div x",
            "",
            "<>(IF x = 6 THEN <<1>>[x] = 1 ELSE FALSE)",
            false,
        ),
        // Next fails an Assert (exit 14); TLC's tableau error is 2179 (255).
        (
            "AssertNext",
            "x = 3",
            "x' = IF x = 3 THEN 0 ELSE IF Assert(FALSE, \"boom\") THEN 1 ELSE 2",
            "",
            "<>(1 \\div x = 1)",
            false,
        ),
        (
            "AssertTab",
            "x = 3",
            "x' = IF x = 3 THEN 0 ELSE 1 \\div x",
            "",
            "<>(Assert(x # 0, \"tab\") /\\ x = 7)",
            false,
        ),
        (
            "DomTab",
            "x = 3",
            "x' = IF x = 3 THEN 0 ELSE 1 \\div x",
            "f == [i \\in {3} |-> 0]\n",
            "<>(f[x] = 1)",
            false,
        ),
        (
            "DepthThree",
            "x = 3",
            "x' = IF x = 3 THEN 4 ELSE IF x = 4 THEN 0 ELSE 1 \\div x",
            "",
            "<>(1 \\div x = 1)",
            false,
        ),
        // The tableau check fails on the initial state itself.
        (
            "InitialTab",
            "x = 0",
            "x' = 1 \\div x",
            "",
            "<>(1 \\div x = 1)",
            true,
        ),
    ] {
        std::fs::write(
            &file,
            format!(
                "---- MODULE Probe ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{extra}Init == {init}\nNext == {next}\nSpec == Init /\\ [][Next]_x\nLive == {live}\n====\n"
            ),
        )?;
        for compat_tlc in [false, true] {
            let model = SpecModel::load(
                &file,
                &config,
                &TraceOptions {
                    compat_tlc,
                    run: Some((0, 0)),
                    ..TraceOptions::default()
                },
            )?;
            for workers in [1, 4] {
                let json = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(config.clone()),
                    compat_tlc,
                    seed: Some(0),
                    fp: Some(0),
                    workers: Some(workers),
                    ..CheckRequest::default()
                })?
                .to_json();
                if initial {
                    // TLC reports the tableau error before any successor (#1716).
                    assert_eq!(json["verdict"], "evaluation-error", "{name}: {json}");
                    assert_eq!(json["tlc"]["code"], 1000, "{name}: {json}");
                    assert_eq!(
                        json["error_site"], "temporal-initial-state",
                        "{name}: {json}"
                    );
                } else if compat_tlc {
                    assert_eq!(json["verdict"], "unsupported", "{name}: {json}");
                    assert!(
                        json["message"].as_str().is_some_and(|message| message
                            .contains("a later Next error where the state predicates")),
                        "{name}: {json}"
                    );
                } else {
                    assert_ne!(json["verdict"], "unsupported", "{name}: {json}");
                    assert_eq!(json["error_site"], "next-state", "{name}: {json}");
                    let wire = &json["counterexample"]["trace"];
                    let proof = model.try_validate(&TraceDoc::from_json(wire)?)?;
                    assert_eq!(proof.validation, Validation::Valid, "{name}: {proof:?}");
                }
            }
        }
    }
    std::fs::remove_dir_all(scratch)?;
    Ok(())
}

/// The `tableau-successor` ending validates TLC's report for the same spec:
/// `x = 3`, whose successor `x = 0` fails `1 \div x = 1`.
fn tableau_successor_word(model: &SpecModel, next_word: &serde_json::Value) -> TestResult {
    let mut wire = next_word.clone();
    wire["states"].as_array_mut().ok_or("states")?.truncate(1);
    wire["length"] = json!(1);
    wire["ending"] = json!({
        "kind": "error",
        "ec": "TLC_MODULE_DIVISION_BY_ZERO",
        "endpoint": {
            "stage": "tableau-successor",
            "source": {
                "module": "LaterTableauNextError",
                "start": 163,
                "end": 171,
                "instance": null
            }
        }
    });
    let proof = model.try_validate(&TraceDoc::from_json(&wire)?)?;
    assert_eq!(proof.validation, Validation::Valid, "{proof:?} {wire}");
    // Forged words: a different state, error class or source, a longer word
    // (its last state's successor is outside the reachable tableau check),
    // or a claimed property.
    for (pointer, value) in [
        ("/states/0/values/x", json!(2)),
        ("/ending/ec", json!("TLC_MODULE_EVALUATING")),
        ("/ending/endpoint/source/start", json!(0)),
        ("/ending/endpoint/source/module", json!("Wrong")),
    ] {
        let mut bad = wire.clone();
        *bad.pointer_mut(pointer).ok_or("word field")? = value;
        assert_ne!(
            model.try_validate(&TraceDoc::from_json(&bad)?)?.validation,
            Validation::Valid,
            "{bad}"
        );
    }
    let mut longer = wire.clone();
    longer["states"]
        .as_array_mut()
        .ok_or("states")?
        .push(next_word["states"][1].clone());
    longer["length"] = json!(2);
    assert_ne!(
        model
            .try_validate(&TraceDoc::from_json(&longer)?)?
            .validation,
        Validation::Valid,
        "{longer}"
    );
    let mut claimed = wire.clone();
    claimed["properties"] = json!(["Live"]);
    assert_ne!(
        model
            .try_validate(&TraceDoc::from_json(&claimed)?)?
            .validation,
        Validation::Valid
    );
    Ok(())
}

#[test]
fn primitive_temporal_next_words_require_fresh_execution_of_both_sources() -> TestResult {
    let file = fixture();
    for case in ["General", "Nested", "Record", "Tuple"] {
        let config = file.with_file_name(format!("{case}.cfg"));
        for compat_tlc in [false, true] {
            let model = SpecModel::load(
                &file,
                &config,
                &TraceOptions {
                    compat_tlc,
                    run: Some((0, 0)),
                    ..TraceOptions::default()
                },
            )?;
            {
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(config.clone()),
                    compat_tlc,
                    seed: Some(0),
                    fp: Some(0),
                    workers: Some(1),
                    ..CheckRequest::default()
                })?
                .to_json();
                assert_eq!(report["tlc"]["code"], 2179);
                assert_eq!(report["tlc"]["exit_status"], 255);
                assert_eq!(report["statistics"]["distinct"], 2);
                assert_eq!(report["statistics"]["generated"], 2);
                let wire = &report["counterexample"]["trace"];
                assert_eq!(wire["version"], 1);
                let doc = TraceDoc::from_json(wire)?;
                let proof = model.try_validate(&doc)?;
                assert_eq!(
                    proof.validation,
                    Validation::Valid,
                    "{case}/{compat_tlc}: {proof:?}"
                );
                for (pointer, value) in [
                    ("/states/0/values/n", json!(3)),
                    ("/states/1/values/n", json!(3)),
                    ("/ending/ec", json!("GENERAL")),
                    ("/ending/endpoint/reported", json!(1000)),
                    ("/ending/endpoint/deciding", json!(2103)),
                    ("/ending/endpoint/source/module", json!("Wrong")),
                ] {
                    let mut bad = wire.clone();
                    *bad.pointer_mut(pointer).ok_or("word field")? = value;
                    assert_ne!(
                        model.try_validate(&TraceDoc::from_json(&bad)?)?.validation,
                        Validation::Valid,
                        "{bad}"
                    );
                }
                if case == "Record" && compat_tlc {
                    controlled_reads(&model, &config, &doc)?;
                }
                let mut bad = wire.clone();
                bad["properties"] = json!(["P"]);
                assert_ne!(
                    model.try_validate(&TraceDoc::from_json(&bad)?)?.validation,
                    Validation::Valid
                );
            }
        }
    }
    Ok(())
}
#[test]
fn temporal_row_shape_and_exception_lifetime_are_not_assumed() -> TestResult {
    let file = fixture();
    let config = file.with_file_name("Record.cfg");
    let original = std::fs::read_to_string(&file)?;
    let config_text = std::fs::read_to_string(&config)?;
    for compat_tlc in [false, true] {
        let report = check_file(&CheckRequest {
            file: file.clone(),
            config: Some(config.clone()),
            compat_tlc,
            seed: Some(0),
            fp: Some(0),
            workers: Some(1),
            ..CheckRequest::default()
        })?
        .to_json();
        let doc = TraceDoc::from_json(&report["counterexample"]["trace"])?;
        // D-053: when only the property changes, so that TLC's tableau order
        // is unproved, the same reachable Next error is still valid; the
        // property is a bystander.
        for source in [
            original.replace("P == []<>(n = 0)", "P == []<>(n = 5)"),
            original.replace("P == []<>(n = 0)", "P == []<>(1 \\div n = 0)"),
        ] {
            assert_ne!(source, original);
            let model = SpecModel::from_source(
                "GenError.tla",
                &source,
                &config_text,
                &TraceOptions {
                    compat_tlc,
                    run: Some((0, 0)),
                    ..TraceOptions::default()
                },
            )?;
            let validation = model.try_validate(&doc)?.validation;
            assert_eq!(validation, Validation::Valid, "{source}");
        }
        // The claim is checked, not trusted: another initial state or
        // successor moves Next's failing expression, and a CHOOSE raises a
        // different error.
        for source in [
            original.replace("Init == n = 0", "Init == n \\in 0..1"),
            original.replace("n' = n + 1", "(n' = n + 1 \\/ n' = n + 2)"),
            original.replace("ELSE 1 \\div 0", "ELSE CHOOSE v \\in {} : TRUE"),
        ] {
            assert_ne!(source, original);
            let model = SpecModel::from_source(
                "GenError.tla",
                &source,
                &config_text,
                &TraceOptions {
                    compat_tlc,
                    run: Some((0, 0)),
                    ..TraceOptions::default()
                },
            )?;
            let validation = model.try_validate(&doc)?.validation;
            assert!(
                matches!(validation, Validation::Invalid(_)),
                "{validation:?}\n{source}"
            );
        }
    }
    Ok(())
}

#[derive(Debug)]
struct StopAfter {
    polls: std::sync::atomic::AtomicUsize,
    limit: usize,
}
impl dive_eval::HostControl for StopAfter {
    fn check(&self) -> Result<(), dive_eval::Interrupted> {
        if self.polls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) >= self.limit {
            Err(dive_eval::Interrupted::new(737))
        } else {
            Ok(())
        }
    }
}
fn controlled_reads(model: &SpecModel, config: &std::path::Path, doc: &TraceDoc) -> TestResult {
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    let config = dive_config::parse(&std::fs::read_to_string(config)?)
        .into_config()
        .ok_or("config")?;
    let session = dive_trace::Session::new(
        dive_model::Recipe::new(
            model.model().ir.clone(),
            config,
            dive_eval::Options::tlc(),
            false,
        ),
        None,
    );
    let complete = Arc::new(StopAfter {
        polls: AtomicUsize::new(0),
        limit: usize::MAX,
    });
    assert_eq!(
        session.read_controlled(doc, complete.clone())?.0.validation,
        Validation::Valid
    );
    let polls = complete.polls.load(Ordering::SeqCst);
    assert!(polls > 2);
    for limit in [0, polls / 2, polls - 1] {
        assert!(matches!(
            session.read_controlled(
                doc,
                Arc::new(StopAfter {
                    polls: AtomicUsize::new(0),
                    limit,
                })
            ),
            Err(dive_trace::ValidationRunError::Interrupted { .. })
        ));
    }
    Ok(())
}

/// #1700: an incomplete successor of the initial state is reported (2109)
/// only where TLC's temporal work on the initial states cannot fail
/// first; where `Live == <>S` divides by zero on `x = 0`, TLC reports that
/// error first (GENERAL, exit 255), and so do both profiles (#1716). An
/// incomplete successor of a later state is reported by default once
/// `dive-trace` confirms its word (D-053); `--compat=tlc` refuses it, since
/// other states lie outside Init.
#[test]
fn an_incomplete_successor_behind_an_initial_tableau_error_is_refused() -> TestResult {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/next-error-temporal/specifications");
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            for (name, verdict) in [
                ("PartialErringLive", "evaluation-error"),
                ("PartialFirstLive", "incomplete-state"),
                (
                    "PartialLaterLive",
                    if compat_tlc {
                        "unsupported"
                    } else {
                        "incomplete-state"
                    },
                ),
            ] {
                let file = corpus.join(name).join(format!("{name}.tla"));
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(file.with_extension("cfg")),
                    compat_tlc,
                    seed: Some(0),
                    fp: Some(0),
                    workers: Some(workers),
                    ..CheckRequest::default()
                })?;
                let json = report.to_json();
                assert_eq!(json["verdict"], verdict, "{name}: {json}");
                if verdict == "evaluation-error" {
                    assert_eq!(json["tlc"]["code"], 1000, "{json}");
                    assert_eq!(json["tlc"]["exit_status"], 255, "{json}");
                    assert_eq!(json["error_site"], "temporal-initial-state", "{json}");
                    assert!(json["counterexample"].is_null(), "{json}");
                } else if verdict == "unsupported" {
                    assert_eq!(report.exit_code(), 3, "{name}: {json}");
                    assert_eq!(json["verdict"], "unsupported", "{json}");
                    assert!(json["counterexample"].is_null(), "{json}");
                    assert!(
                        json["notes"]
                            .to_string()
                            .contains("Observed incomplete successor"),
                        "{json}"
                    );
                } else {
                    assert_eq!(json["verdict"], "incomplete-state", "{json}");
                    assert_eq!(json["tlc"]["code"], 2109, "{json}");
                    // The check keeps the D-053 note only once dive-trace
                    // has confirmed the word.
                    assert_eq!(
                        json["notes"].to_string().contains("(D-053)"),
                        name == "PartialLaterLive",
                        "{json}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// A spec over `x` and `y` for #1700: name, Init, Next, Spec, Live, the
/// CONSTRAINT (empty for none) and Core's verdict in both profiles.
type Case = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
);

const INIT: &str = "Init == x = 0 /\\ y = 0";
const TWO: &str = "Init == x \\in {0, 1} /\\ y = 0";
const NEXT: &str = "Next == x' = x + 1";
const SPEC: &str = "Spec == Init /\\ [][Next]_v";
const FAIR: &str = "Spec == Init /\\ [][Next]_v /\\ WF_v(x' = 1 \\div x)";

/// Where pinned TLC reports a temporal error on the initial states before
/// an incomplete successor (exit 255), Core reports it when it is the `S` of
/// a property `<>S` (#1716). Otherwise `--compat=tlc` refuses by name, and
/// the default profile reports the incomplete successor with a confirmed word
/// (D-053). Where TLC
/// reports the incomplete successor (2109, exit 75) or the temporal error
/// itself, Core reports the same.
const CASES: &[Case] = &[
    (
        "ErrSecond",
        TWO,
        NEXT,
        SPEC,
        "<>(1 \\div (1 - x) = 1)",
        "",
        "evaluation-error",
    ),
    (
        "ErrSecondSet",
        "Init == x \\in {{}, {1}} /\\ y = 0",
        "Next == x' = x",
        SPEC,
        "<>(1 \\div (1 - Cardinality(x)) = 1)",
        "",
        "evaluation-error",
    ),
    (
        "NonBooleanSecond",
        TWO,
        NEXT,
        SPEC,
        "<>(IF x = 0 THEN FALSE ELSE 7)",
        "",
        "unsupported",
    ),
    (
        "EnabledErr",
        INIT,
        NEXT,
        SPEC,
        "<>(ENABLED (x' = 1 \\div x))",
        "",
        "unsupported",
    ),
    (
        "LeadsErr",
        INIT,
        NEXT,
        SPEC,
        "(1 \\div x = 1) ~> (x = 5)",
        "",
        "unsupported",
    ),
    (
        "BoxOrErr",
        INIT,
        NEXT,
        SPEC,
        "[]<>(x = 5) \\/ [](1 \\div x = 1)",
        "",
        "unsupported",
    ),
    (
        "StringSecond",
        "Init == x \\in {\"b\", \"a\"} /\\ y = 0",
        "Next == IF x = \"b\" THEN x' = x ELSE x' = x /\\ y' = y",
        SPEC,
        "<>(x = \"c\")",
        "",
        "unsupported",
    ),
    (
        "TwoInit",
        TWO,
        NEXT,
        SPEC,
        "<>(x = 5)",
        "",
        "incomplete-state",
    ),
    (
        "FairEnabledErr",
        INIT,
        NEXT,
        FAIR,
        "<>(x = 5)",
        "",
        "incomplete-state",
    ),
    (
        "DiamondBoxErr",
        INIT,
        NEXT,
        SPEC,
        "<>[](1 \\div x = 1)",
        "",
        "incomplete-state",
    ),
    (
        "BoxDiamondErr",
        INIT,
        NEXT,
        SPEC,
        "[]<>(1 \\div x = 1) /\\ <>(x = 5)",
        "",
        "incomplete-state",
    ),
    (
        "ConstrainedOut",
        TWO,
        NEXT,
        SPEC,
        "<>(1 \\div (1 - x) = 1)",
        "x = 0",
        "incomplete-state",
    ),
    (
        "StringFirst",
        "Init == x \\in {\"b\", \"a\"} /\\ y = 0",
        "Next == IF x = \"a\" THEN x' = x ELSE x' = x /\\ y' = y",
        SPEC,
        "<>(x = \"c\")",
        "",
        "incomplete-state",
    ),
    // Live divides by zero on the initial state, and TLC reports that
    // error (2179, exit 75) before any successor; Core does too.
    (
        "BoxFairErr",
        INIT,
        NEXT,
        "Spec == Init /\\ [][Next]_v /\\ WF_v(Next)",
        "[](1 \\div x = 1)",
        "",
        "evaluation-error",
    ),
];

/// Whether the default profile refuses the case.
fn check_case(dir: &std::path::Path, case: &Case) -> Result<bool, Box<dyn std::error::Error>> {
    let mut refused = false;
    let &(name, init, next, spec, live, constraint, verdict) = case;
    let file = dir.join(format!("{name}.tla"));
    let constraint_def = if constraint.is_empty() {
        String::new()
    } else {
        format!("C == {constraint}\n")
    };
    std::fs::write(
        &file,
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets\nVARIABLES x, y\n\
             v == <<x, y>>\n{init}\n{next}\n{spec}\nLive == {live}\n{constraint_def}====\n"
        ),
    )?;
    let constraint_cfg = if constraint.is_empty() {
        ""
    } else {
        "CONSTRAINT C\n"
    };
    std::fs::write(
        file.with_extension("cfg"),
        format!("SPECIFICATION Spec\nPROPERTY Live\n{constraint_cfg}"),
    )?;
    for compat_tlc in [false, true] {
        let report = check_file(&CheckRequest {
            file: file.clone(),
            config: Some(file.with_extension("cfg")),
            compat_tlc,
            seed: Some(0),
            fp: Some(0),
            workers: Some(1),
            ..CheckRequest::default()
        })?;
        let json = report.to_json();
        let verdict = match verdict {
            // A constant part that is not a Boolean ends the check before
            // Init, as in TLC.
            "unsupported"
                if !compat_tlc
                    && (json["verdict"] == "unsupported"
                        || (json["verdict"] == "evaluation-error"
                            && json["statistics"].is_null())) =>
            {
                refused = true;
                continue;
            }
            "unsupported" if !compat_tlc => "incomplete-state",
            verdict => verdict,
        };
        assert_eq!(json["verdict"], verdict, "{name} ({compat_tlc}): {json}");
        if verdict == "incomplete-state" {
            assert_eq!(json["tlc"]["code"], 2109, "{name}: {json}");
            assert_eq!(
                json["counterexample"]["validation"], "valid",
                "{name}: {json}"
            );
        }
    }
    Ok(refused)
}

#[test]
fn incomplete_successors_follow_tlcs_initial_temporal_order() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dive-incomplete-temporal-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let mut refused = Vec::new();
    for case in CASES {
        if check_case(&dir, case)? {
            refused.push(case.0);
        }
    }
    assert_eq!(
        refused,
        ["NonBooleanSecond", "EnabledErr", "LeadsErr", "BoxOrErr"]
    );
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
