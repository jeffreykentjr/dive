//! Private startup and witness-independent initial membership controls.
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use std::sync::Arc;

use dive_api::trace::{Ending, SpecModel, TraceDoc, TraceOptions, Validation};
use dive_eval::St;
use dive_value::Value;
use serde_json::json;

fn model(assume: &str, init: &str, next: &str, inv: &str, extra: &str) -> SpecModel {
    let source = format!(
        "---- MODULE Audit ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{assume}\nInit == {init}\nNext == {next}\nInv == {inv}\n{extra}\n====\n"
    );
    SpecModel::from_source(
        "Audit.tla",
        &source,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &TraceOptions {
            compat_tlc: true,
            run: Some((0, 0)),
            ..TraceOptions::default()
        },
    )
    .expect("model")
}

fn doc(xs: &[i64], lossy: bool) -> TraceDoc {
    let doc = if lossy {
        TraceDoc::from_json(&json!({"vars":["x"],"counterexample":{"action":[],"state":xs.iter().enumerate().map(|(i,x)|json!([i+1,{"x":x}])).collect::<Vec<_>>()}})).expect("TLC doc")
    } else {
        TraceDoc::behavior(xs.iter().map(|x| json!({"x":x})).collect()).expect("doc")
    };
    doc.with_ending(Ending::Invariant("Inv".into()))
}

fn eval(model: &SpecModel, name: &str) -> Result<Value, dive_eval::EvalError> {
    let m = model.model();
    m.evaluator.eval_def(
        m.ir.root_def(name).expect("definition"),
        &St::state(Arc::from([Some(Value::Int(0))])),
    )
}

#[test]
fn private_replay_skips_only_unreachable_pure_startup_values() {
    let m = SpecModel::from_source(
        "Audit.tla",
        "---- MODULE Audit ----\nEXTENDS TLC, Naturals\nCONSTANT Peers\nVARIABLE x\nUnused == Permutations(Peers)\nSelected == Permutations(Peers)\nASSUME Selected /= {}\nInit == x=0\nNext == x'=x+1\nInv == x<1\n====",
        "CONSTANT Peers={a,b,c}\nINIT Init\nNEXT Next\nINVARIANT Inv",
        &TraceOptions::default(),
    ).expect("model");
    let bound = m.model();
    let present = |name| {
        let id = bound.ir.root_def(name).expect("definition");
        bound.evaluator.precomputed(id).is_some()
    };
    assert!(!present("Unused"));
    assert!(present("Selected"));
    assert_eq!(
        m.validate(&doc(&[0, 1], false)).validation,
        Validation::Valid
    );
    assert!(matches!(
        m.validate(&doc(&[0, 2], false)).validation,
        Validation::Invalid(_)
    ));
}

#[test]
fn startup_registers_validate_both_formats_and_keep_caller_isolated() {
    let m = model(
        "ASSUME TLCSet(1,42)",
        "x=0 /\\ TLCGet(1)=42",
        "x'=(x+1)%10",
        "TLCGet(\"level\")<4",
        "Seed == x=0 /\\ TLCSet(1,99)\nRead == IF x=0 THEN TLCGet(1) ELSE 0",
    );
    assert!(eval(&m, "Read").is_err());
    assert_eq!(eval(&m, "Seed").expect("seed"), Value::TRUE);
    for lossy in [false, true] {
        for _ in 0..2 {
            assert_eq!(
                m.validate(&doc(&[0, 1, 2, 3], lossy)).validation,
                Validation::Valid
            );
            assert!(matches!(
                m.validate(&doc(&[0, 1, 3], lossy)).validation,
                Validation::Invalid(_)
            ));
        }
    }
    assert_eq!(eval(&m, "Read").expect("caller read"), Value::Int(99));
    let (_, trace) = m.read(&doc(&[0, 1, 2, 3], false));
    assert_eq!(
        m.validate_trace(&trace.expect("trace")).validation,
        Validation::Valid
    );
}

#[test]
fn caller_registers_and_cached_startup_values_are_not_authority() {
    let m = model(
        "",
        "x=0 /\\ TLCGet(1)=42",
        "x'=x+1",
        "x<2",
        "Seed == x=0 /\\ TLCSet(1,42)",
    );
    eval(&m, "Seed").expect("seed");
    assert!(matches!(
        m.validate(&doc(&[0, 1, 2], false)).validation,
        Validation::Unsupported(_)
    ));
    let m = model(
        "",
        "x=0 /\\ TLCGet(1)=42",
        "x'=x+1",
        "x<2",
        "Unused == TLCSet(1,42) /\\ (1=FALSE)",
    );
    // Failed constant pre-evaluation does not publish its register writes.
    // Pinned TLC reports TLCGet(1) undefined before generating any state.
    for lossy in [false, true] {
        assert!(matches!(
            m.validate(&doc(&[0, 1, 2], lossy)).validation,
            Validation::Unsupported(reason) if reason.contains("TLCGet(1) was undefined.")
        ));
    }
    let m = model(
        "ASSUME TLCSet(1,42)",
        "x=0 /\\ TLCGet(1)=42",
        "x'=x+1",
        "x<2",
        "Unused == TLCSet(1,42) /\\ (1=FALSE)",
    );
    // An ordinary ASSUME supplies startup state independently of the failed body.
    for lossy in [false, true] {
        assert_eq!(
            m.validate(&doc(&[0, 1, 2], lossy)).validation,
            Validation::Valid
        );
        assert!(matches!(
            m.validate(&doc(&[0, 2], lossy)).validation,
            Validation::Invalid(_)
        ));
    }
}

#[test]
fn effectful_init_determines_values_before_comparing_the_witness() {
    let m = model(
        "ASSUME TLCSet(1,42)",
        "x=TLCGet(1) /\\ TLCSet(1,x+1) /\\ TLCGet(1)=43",
        "x'=x+1",
        "x<43",
        "",
    );
    assert_eq!(
        m.validate(&doc(&[42, 43], false)).validation,
        Validation::Valid
    );
    assert!(matches!(
        m.validate(&doc(&[7, 43], false)).validation,
        Validation::Invalid(_)
    ));
    for init in [
        "(x=0 /\\ TLCGet(1)=42) \\/ (x=1 /\\ TLCSet(1,99))",
        "TLCGet(1)=42 /\\ x=x",
        "x \\in {0,1} /\\ TLCSet(1,x) /\\ TLCGet(1)=x",
    ] {
        let m = model("ASSUME TLCSet(1,42)", init, "x'=x+1", "x<2", "");
        assert!(
            matches!(
                m.validate(&doc(&[0, 1, 2], false)).validation,
                Validation::Unsupported(_)
            ),
            "{init}"
        );
    }
}

/// An `Init` that reads no register has the same states whatever an `ASSUME`
/// or a constant definition did with the registers.
/// Pinned TLC on the first three forms that set the register, with
/// `CONSTRAINT x < 3`: exit 12 and the states 1, 2 for `Inv == x < 2`, exit 0
/// for `Inv == x # 7`.
#[test]
fn registers_used_before_init_do_not_matter_to_an_init_that_reads_none() {
    for (assume, extra) in [
        ("ASSUME TLCSet(1,42)", ""),
        ("ASSUME TLCSet(1,42) /\\ TLCGet(1)=42", ""),
        ("", "Unused == TLCGet(1)"),
    ] {
        for init in [
            "x \\in {0,1}",
            "x \\in {0,1} /\\ TLCSet(1,x)",
            "x=0 \\/ (x=1 /\\ TLCSet(1,99))",
            "\\E y \\in {0,1}: x=y /\\ TLCSet(1,y)",
            "x \\in Nat /\\ x<2 /\\ PrintT(x)",
        ] {
            let m = model(assume, init, "x'=x+1", "x<2", extra);
            for lossy in [false, true] {
                let word = |xs: &[i64]| m.validate(&doc(xs, lossy)).validation;
                let at = format!("{assume} {extra} {init} {lossy}");
                assert_eq!(word(&[0, 1, 2]), Validation::Valid, "{at}");
                assert_eq!(word(&[1, 2]), Validation::Valid, "{at}");
                assert!(matches!(word(&[2]), Validation::Invalid(_)), "{at}");
                assert!(matches!(word(&[0, 2]), Validation::Invalid(_)), "{at}");
            }
        }
    }
    // A read that a constant's binding hides is refused when it is reached.
    let source = "---- MODULE Audit ----\nEXTENDS Naturals, TLC\nCONSTANT C(_)\nVARIABLE x\n\
        Read(k) == TLCGet(k)\nASSUME TLCSet(1,1)\nInit == x \\in {0,C(1)}\nNext == x'=x+1\nInv == x<2\n====\n";
    let m = SpecModel::from_source(
        "Audit.tla",
        source,
        "CONSTANT C <- Read\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        &TraceOptions::default(),
    )
    .expect("model");
    for xs in [&[1, 2][..], &[5]] {
        let outcome = m.validate(&doc(xs, false)).validation;
        assert!(matches!(outcome, Validation::Unsupported(_)), "{outcome:?}");
    }
}

#[test]
fn every_register_read_after_init_and_generic_startup_effects_stay_refused() {
    for (next, inv, extra) in [
        ("x'=x+1 /\\ TLCSet(1,x') /\\ TLCGet(1)=x'", "x<2", ""),
        ("x'=x+1 /\\ TLCSet(1,x')", "TLCGet(1)>x", ""),
        ("x'=x+1 /\\ TLCSet(\"s:n\",x')", "x<2", ""),
        ("x'=IF TLCGet(1)=42 THEN x+1 ELSE x", "x<2", ""),
        ("x'=x+1", "TLCGet(1)=42", ""),
        ("x'=x+1", "x<2", "Unused == RandomElement({7})"),
        ("x'=x+1", "x<2", "Unused == TLCSet(\"pause\",FALSE)"),
    ] {
        let m = model("ASSUME TLCSet(1,42)", "x=0", next, inv, extra);
        for lossy in [false, true] {
            assert!(
                matches!(
                    m.validate(&doc(&[0, 1, 2], lossy)).validation,
                    Validation::Unsupported(_)
                ),
                "{next}; {inv}; {extra}"
            );
        }
    }
    // A register that is only written has no influence on the behavior.
    let m = model(
        "ASSUME TLCSet(1,42)",
        "x=0",
        "x'=x+1 /\\ TLCSet(1,x')",
        "x<2",
        "",
    );
    for lossy in [false, true] {
        let word = |xs: &[i64]| m.validate(&doc(xs, lossy)).validation;
        assert_eq!(word(&[0, 1, 2]), Validation::Valid);
        assert!(matches!(word(&[0, 2]), Validation::Invalid(_)));
    }
    let m = model("ASSUME TLCGet(\"generated\")=0", "x=0", "x'=x+1", "x<2", "");
    assert!(matches!(
        m.validate(&doc(&[0, 1, 2], false)).validation,
        Validation::Unsupported(_)
    ));
    let next = "(x=0 /\\ x'=1) \\/ (x=0 /\\ x'=2 /\\ TLCSet(1,43)) \\/ (x=1 /\\ x'=IF TLCGet(1)=42 THEN 3 ELSE 1) \\/ (x=2 /\\ x'=2)";
    let m = model("ASSUME TLCSet(1,42)", "x=0", next, "x<3", "");
    assert!(matches!(
        m.validate(&doc(&[0, 1, 3], false)).validation,
        Validation::Unsupported(_)
    ));
}

#[test]
fn source_instances_and_config_keep_the_real_startup_lifecycle() {
    let source = "---- MODULE Audit ----\nEXTENDS Naturals,TLC\nVARIABLE x\n---- MODULE Inner ----\nEXTENDS Naturals\nVARIABLE v\nInit == v=0\n====\nI == INSTANCE Inner WITH v <- x\nASSUME TLCSet(1,42) /\\ TLCGet(\"config\").worker=1\nInit == I!Init /\\ TLCGet(1)=42\nNext == x'=x+1\nInv == x<2\n====\n";
    let m = SpecModel::from_source(
        "Audit.tla",
        source,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &TraceOptions {
            compat_tlc: true,
            run: Some((0, 0)),
            ..TraceOptions::default()
        },
    )
    .expect("instance model");
    assert_eq!(
        m.validate(&doc(&[0, 1, 2], false)).validation,
        Validation::Valid
    );
}

#[test]
fn lossy_failed_interpretations_get_fresh_registers_and_names() {
    let m = model(
        "ASSUME TLCSet(1,42)",
        "x = <<0,1>> /\\ TLCSet(1,TLCGet(1)+1) /\\ TLCGet(1)=43",
        "x'=x",
        "x # x",
        "",
    );
    let doc = TraceDoc::from_json(
        &json!({"vars":["x"],"counterexample":{"action":[],"state":[[1,{"x":[0,1]}]]}}),
    )
    .expect("ambiguous TLC doc")
    .with_ending(Ending::Invariant("Inv".into()));
    for _ in 0..3 {
        assert_eq!(m.validate(&doc).validation, Validation::Valid);
    }
    let foreign = TraceDoc::behavior(vec![json!({"x":"new name"})])
        .expect("foreign name")
        .with_ending(Ending::Invariant("Inv".into()));
    assert!(matches!(
        m.validate(&foreign).validation,
        Validation::Unsupported(_)
    ));
    assert_eq!(m.validate(&doc).validation, Validation::Valid);
}

#[test]
fn post_init_constraints_properties_labels_and_liveness_are_refused() {
    let source = "---- MODULE Audit ----\nEXTENDS Naturals,TLC\nVARIABLE x\nASSUME TLCSet(1,42)\nInit==x=0\nNext==x'=x+1\nInv==x<2\nConstraint==TLCGet(1)=42\nActionConstraint==x'=x+1 /\\ TLCGet(1)=42\nInitialProperty==x=0 /\\ TLCGet(1)=42\nLabel==x'=x+1 /\\ TLCGet(1)=42\nLive==[] (TLCGet(1)=42)\n====\n";
    for config in [
        "CONSTRAINT Constraint\n",
        "ACTION_CONSTRAINT ActionConstraint\n",
        "PROPERTY InitialProperty\n",
        "PROPERTY Live\n",
        "",
    ] {
        let config = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{config}");
        let m = SpecModel::from_source(
            "Audit.tla",
            source,
            &config,
            &TraceOptions {
                compat_tlc: true,
                run: Some((0, 0)),
                ..TraceOptions::default()
            },
        )
        .expect("stage model");
        let mut word = doc(&[0, 1, 2], false);
        if config.ends_with("Inv\n") {
            word.labels[1] = Some(dive_trace::Label {
                name: "Label".into(),
                location: None,
            });
        }
        if config.contains("PROPERTY Live") {
            word = doc(&[0], false)
                .with_ending(Ending::Stuttering)
                .with_properties(vec!["Live".into()]);
        }
        assert!(
            matches!(m.validate(&word).validation, Validation::Unsupported(_)),
            "{config}"
        );
    }
}

#[test]
fn assumptions_keep_false_and_undefined_error_identity_and_raw_api_refuses() {
    for assume in ["ASSUME TLCSet(1,42) /\\ FALSE", "ASSUME TLCGet(1)=42"] {
        let m = model(assume, "x=0", "x'=x+1", "x<2", "");
        let Validation::Invalid(failure) = m.validate(&doc(&[0, 1, 2], false)).validation else {
            panic!("assumption must fail")
        };
        assert_eq!(failure.check, dive_trace::Check::Assumption);
    }
    let m = model(
        "ASSUME TLCSet(1,42)",
        "x=0 /\\ TLCGet(1)=42",
        "x'=x+1",
        "x<2",
        "",
    );
    assert!(matches!(
        dive_trace::validate_doc(m.model(), &doc(&[0, 1, 2], false), &[])
            .0
            .validation,
        Validation::Unsupported(_)
    ));
}

#[test]
fn conservative_fallback_claims_only_the_word_and_grants_no_register_authority() {
    let m = model(
        "",
        "(x=0 /\\ TRUE) \\/ (x=1 /\\ TLCSet(1,43)) \\/ (x=2 /\\ TLCGet(1)=43)",
        "x'=x",
        "x<0",
        "Seed == x=0 /\\ TLCSet(1,99)\nRead == IF x=0 THEN TLCGet(1) ELSE 0",
    );
    eval(&m, "Seed").expect("caller seed");
    for lossy in [false, true] {
        for _ in 0..2 {
            // Conservative predicate membership makes no register-schedule claim.
            assert_eq!(m.validate(&doc(&[0], lossy)).validation, Validation::Valid);
            assert_eq!(m.validate(&doc(&[1], lossy)).validation, Validation::Valid);
            assert!(matches!(
                m.validate(&doc(&[2], lossy)).validation,
                Validation::Unsupported(_)
            ));
        }
    }
    assert_eq!(eval(&m, "Read").expect("caller unchanged"), Value::Int(99));
    let m = model(
        "",
        "(x=0 /\\ TRUE) \\/ (x=1 /\\ TLCSet(1,43))",
        "x'=IF TLCGet(1)=42 THEN 2 ELSE 0",
        "x<2",
        "",
    );
    for lossy in [false, true] {
        assert!(matches!(
            m.validate(&doc(&[0, 2], lossy)).validation,
            Validation::Unsupported(_)
        ));
    }
}

#[test]
fn pure_predicate_membership_keeps_nondeterministic_initial_relations() {
    for init in [
        "x \\in {0,1}",
        "\\E y \\in {0,1}: x=y",
        "x=0 \\/ x=1",
        "IF TRUE THEN x=0 ELSE x=1",
    ] {
        let m = model("", init, "x'=x+1", "x<2", "");
        for lossy in [false, true] {
            assert_eq!(
                m.validate(&doc(&[0, 1, 2], lossy)).validation,
                Validation::Valid,
                "{init}"
            );
        }
    }
}

#[test]
fn named_and_aggregate_registers_share_the_startup_only_boundary() {
    let m = model(
        "ASSUME TLCSet(1,42) /\\ TLCSet(\"s:r\",42)",
        "x=0 /\\ TLCGet(\"s:r\")=42 /\\ TLCGet(\"all\")[1][1]=42 /\\ TLCGet(\"all:named\")[\"s:r\"][1]=42",
        "x'=x+1",
        "x<2",
        "",
    );
    for lossy in [false, true] {
        assert_eq!(
            m.validate(&doc(&[0, 1, 2], lossy)).validation,
            Validation::Valid
        );
    }
    let m = model(
        "ASSUME TLCSet(1,42)",
        "x=0",
        "x'=x+1",
        "TLCGet(\"all\")[1][1]=42",
        "",
    );
    assert!(matches!(
        m.validate(&doc(&[0, 1, 2], false)).validation,
        Validation::Unsupported(_)
    ));
}

#[test]
fn replay_startup_and_runtime_prints_keep_returns_without_caller_events() {
    let m = model(
        "",
        r"x=0 /\ PrintT(0)",
        "x'=Print(x,x+1)",
        "x<2",
        "Unused == PrintT(\"hello\")",
    );
    let before = m.model().evaluator.has_print_event();
    for lossy in [false, true] {
        for _ in 0..2 {
            assert_eq!(
                m.validate(&doc(&[0, 1, 2], lossy)).validation,
                Validation::Valid
            );
            assert_eq!(m.model().evaluator.has_print_event(), before);
            assert_eq!(m.model().evaluator.take_output(), Vec::<String>::new());
            assert!(matches!(
                m.validate(&doc(&[0, 42, 2], lossy)).validation,
                Validation::Invalid(_)
            ));
        }
    }
}
