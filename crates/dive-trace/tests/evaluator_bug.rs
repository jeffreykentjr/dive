//! A bug the evaluator reports in itself is not a statement about a trace,
//! wherever replay meets it, and an error of the specification is not a bug.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::sync::Arc;

use dive_model::Model;
use dive_trace::{Ending, Fault, Label, Report, TraceDoc, validate_doc};
use serde_json::{Value, json};

/// The literal that [`bound`] replaces.
const MARK: &str = "424242";

/// A module with `body`. With `bug`, the evaluator reports a bug in
/// itself where it reads [`MARK`]: an `@` outside `EXCEPT`, which no
/// specification can write.
fn bound(body: &str, cfg: &str, bug: bool) -> Model {
    let source =
        format!("---- MODULE Planted ----\nEXTENDS Integers, FiniteSets, TLC\n{body}\n====");
    let analysis =
        dive_sema::analyze_source("Planted.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let mut ir = serde_json::to_value(dive_ir::lower(&analysis).expect("lower")).expect("IR");
    let marked: Vec<&mut Value> = ir["exprs"]
        .as_array_mut()
        .expect("expressions")
        .iter_mut()
        .filter(|node| node["expr"] == json!({ "Num": MARK }))
        .collect();
    assert!(!marked.is_empty(), "{body}");
    if bug {
        for node in marked {
            node["expr"] = json!("ExceptAt");
        }
    }
    let ir = Arc::new(serde_json::from_value(ir).expect("the same shape"));
    let cfg = dive_config::parse(cfg).into_config().expect("config");
    dive_model::bind(ir, &cfg, &dive_model::BindOptions::tlc()).expect("bind")
}

fn report(model: &Model, states: &[i64], ending: Ending, property: Option<&str>) -> Report {
    let states = states.iter().map(|x| json!({ "x": x })).collect();
    let doc = TraceDoc::behavior(states)
        .expect("states")
        .with_ending(ending)
        .with_properties(property.map(str::to_owned).into_iter().collect());
    validate_doc(model, &doc, &[]).0
}

const ACT: &str = "Act == (@) /\\ x' = 7";

#[test]
fn only_the_class_of_an_error_makes_it_a_bug() {
    let cases = [
        // A step.
        (
            format!("VARIABLE x\n{ACT}\nInit == x = 0\nNext == Act\nInv == x < 5"),
            "INVARIANT Inv",
            vec![0, 7],
            Ending::Invariant("Inv".into()),
            None,
        ),
        // `ENABLED` for a deadlock, whose error is only a note.
        (
            format!("VARIABLE x\n{ACT}\nInit == x = 0\nNext == Act"),
            "",
            vec![0],
            Ending::Deadlock,
            None,
        ),
        // `ENABLED` in a temporal property.
        (
            format!("VARIABLE x\n{ACT}\nInit == x = 0\nNext == x' = 1 - x\nP == []<>(ENABLED Act)"),
            "PROPERTY P",
            vec![0, 1],
            Ending::Lasso { back_to: 0 },
            Some("P"),
        ),
    ];
    for (body, cfg, states, ending, property) in cases {
        let cfg = format!("INIT Init\nNEXT Next\n{cfg}\n");
        for text in [
            "x",
            "internal error: x",
            "internal evaluator error (a bug): x",
            "Nat is not enumerable",
            "violated temporal property Zed was omitted",
        ] {
            let body = body.replace('@', &format!("({MARK} = 0 \\/ Assert(FALSE, \"{text}\"))"));
            let model = bound(&body, &cfg, false);
            let read = report(&model, &states, ending.clone(), property);
            assert_eq!(read.bug(), None, "{body}: {read:?}");
            assert!(
                !matches!(read.fault, Some(Fault::NotEnumerable(_))),
                "{body}: {read:?}"
            );
            if property.is_none() {
                assert!(
                    read.no_value().is_some_and(|why| why.contains(text)),
                    "{body}: {read:?}"
                );
            }
            assert!(!read.validation.is_valid(), "{body}");
        }
        let body = body.replace('@', &format!("{MARK} = 0"));
        let read = report(&bound(&body, &cfg, true), &states, ending, property);
        assert!(
            read.bug()
                .is_some_and(|bug| bug.contains("@ outside EXCEPT")),
            "{body}: {read:?}"
        );
    }
}

#[test]
fn a_bug_in_a_loop_that_closes_on_the_view_is_a_bug() {
    let body = format!(
        "VARIABLES x, h\nInit == x = 0 /\\ h = 0\nNext == x' = 1 - x /\\ h' = h + 1\nSpec == Init /\\ [][Next]_<<x, h>> /\\ WF_<<x, h>>(Next)\nView == x\nP == []<>(x = {MARK})"
    );
    let cfg = "SPECIFICATION Spec\nVIEW View\nPROPERTY P\n";
    for bug in [false, true] {
        let model = bound(&body, cfg, bug);
        let states = [(0, 0), (1, 1), (0, 2)]
            .iter()
            .map(|(x, h)| json!({ "x": x, "h": h }))
            .collect::<Vec<_>>();
        let mut doc = TraceDoc::behavior(states)
            .expect("states")
            .with_ending(Ending::Lasso { back_to: 0 })
            .with_properties(vec!["P".into()]);
        doc.view_closure = true;
        doc.length = Some(2);
        let read = validate_doc(&model, &doc, &[]).0;
        assert_eq!(read.bug().is_some(), bug, "{read:?}");
        assert_eq!(read.validation.is_valid(), !bug, "{read:?}");
    }
}

/// The class of the error says why a check decided nothing, whatever words a
/// specification prints.
#[test]
fn an_undecided_check_says_what_stopped_it() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (guard, kind) in [
        ("\\A n \\in Nat : n * n >= n", "not enumerable"),
        ("Assert(FALSE, \"Nat is not enumerable\")", "no value"),
        ("Assert(FALSE, \" is not a boolean here: \")", "no value"),
        ("1 \\div 0 = 1", "no value"),
        (
            "IsFiniteSet({[Nat -> Nat] \\cap [Nat -> Nat]} \\cap {[Nat -> Nat] \\cap [Nat -> Nat]})",
            "lazy",
        ),
        ("x = 1", "false"),
        ("x = 1 /\\ Assert(FALSE, \"evaluating x\")", "false"),
    ] {
        let body = format!(
            "VARIABLE x\nInit == x = 0\nNext == {MARK} > 0 /\\ {guard} /\\ x' = x + 1\nInv == x < 1"
        );
        let read = report(
            &bound(&body, cfg, false),
            &[0, 1],
            Ending::Invariant("Inv".into()),
            None,
        );
        let found = match &read.fault {
            None => "false",
            Some(Fault::NotEnumerable(_)) => "not enumerable",
            Some(Fault::NoValue(_)) => "no value",
            Some(Fault::LazyElements(_)) => "lazy",
            Some(_) => "another fault",
        };
        assert_eq!(found, kind, "{guard}: {read:?}");
        assert_eq!(
            read.no_value().is_some(),
            matches!(kind, "not enumerable" | "no value" | "lazy"),
            "{guard}: {read:?}"
        );
        assert!(!read.validation.is_valid(), "{guard}: {read:?}");
        assert_eq!(read.contradicts(), kind == "false", "{guard}: {read:?}");
    }
    let body = format!(
        "VARIABLE x\nInit == x = 0\nNext == x' = {MARK}\nInv == x < 1\nCon == IF x = 0 THEN 5 ELSE TRUE"
    );
    let model = bound(&body, &format!("{cfg}CONSTRAINT Con\n"), false);
    let read = report(&model, &[0, 424_242], Ending::Invariant("Inv".into()), None);
    assert!(
        matches!(read.fault, Some(Fault::NotBoolean(_))) && read.no_value().is_none(),
        "{read:?}"
    );
}

/// A label whose definition has no value on the step is not checked. A bug
/// that the evaluator reports there is one all the same.
#[test]
fn a_bug_in_a_label_is_a_bug() {
    for (guard, bug) in [
        (format!("{MARK} > 0"), false),
        (format!("{MARK} \\div 0 = 0"), false),
        (format!("{MARK} > 0"), true),
    ] {
        let body = format!(
            "VARIABLE x\nInit == x = 0\nNext == x' = x + 1\nStep == {guard} /\\ x' = x + 1\nInv == x < 1"
        );
        let model = bound(&body, "INIT Init\nNEXT Next\nINVARIANT Inv\n", bug);
        let states = vec![json!({ "x": 0 }), json!({ "x": 1 })];
        let mut doc = TraceDoc::behavior(states)
            .expect("states")
            .with_ending(Ending::Invariant("Inv".into()));
        doc.labels = vec![
            None,
            Some(Label {
                name: "Step".into(),
                location: None,
            }),
        ];
        let read = validate_doc(&model, &doc, &[]).0;
        assert_eq!(read.bug().is_some(), bug, "{guard}: {read:?}");
        assert_eq!(read.validation.is_valid(), !bug, "{guard}: {read:?}");
    }
}
