//! Periodic words whose producer closes loops on concrete state equality
//! (`"closure": "concrete"`, simulation) validate under `VIEW` and
//! `SYMMETRY` exactly as without them; other periodic words keep refusing.
//! Every claim of a periodic word is judged, also beside an undecided one.
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use std::sync::Arc;

use dive_model::Model;
use dive_trace::{Check, Ending, TraceDoc, Validation, validate_doc};
use serde_json::json;

fn bound(source: &str, cfg: &str) -> Model {
    let name = source.split_whitespace().nth(2).expect("name");
    let a = dive_sema::analyze_source(
        &format!("{name}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    let ir = Arc::new(dive_ir::lower(&a).expect("lower"));
    let cfg = dive_config::parse(cfg).into_config().expect("config");
    dive_model::bind(ir, &cfg, &dive_model::BindOptions::tlc()).expect("bind")
}

fn result(model: &Model, doc: &TraceDoc) -> Validation {
    let report = validate_doc(model, doc, &[]).0;
    assert_eq!(report.fault, None);
    report.validation
}

const REFUSAL: &str =
    "periodic validation under VIEW or SYMMETRY needs concrete closing-state evidence";

/// `x` toggles forever and `y` never changes; under `VIEW x` the refusal
/// stands unless the closure is concrete, and then the closing step is checked.
#[test]
fn view_admits_only_concrete_closures_and_checks_their_closing_step() {
    let toggle = "---- MODULE Toggle ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
        Next == x' = 1 - x /\\ y' = y\nSpec == Init /\\ [][Next]_<<x, y>>\n\
        P == <>(y = 1)\nView == x\n====\n";
    let m = bound(toggle, "SPECIFICATION Spec\nPROPERTY P\nVIEW View\n");
    let lasso = TraceDoc::behavior(vec![json!({"x": 0, "y": 0}), json!({"x": 1, "y": 0})])
        .expect("word")
        .with_ending(Ending::Lasso { back_to: 0 })
        .with_properties(vec!["P".into()]);
    assert!(
        matches!(result(&m, &lasso), Validation::Unsupported(why) if why == REFUSAL),
        "{:?}",
        result(&m, &lasso)
    );
    let concrete = lasso.with_concrete_closure();
    assert_eq!(result(&m, &concrete), Validation::Valid);

    // TLC's V1: the loop closes on the view of a state the behavior never
    // returns to. With a concrete claim the closing step is not a Next step.
    let counter = "---- MODULE ViewCount ----\nEXTENDS Naturals\nVARIABLES x, y\n\
        Init == x = 0 /\\ y = 0\nNext == x' = 1 - x /\\ y' = y + 1\n\
        Spec == Init /\\ [][Next]_<<x, y>>\nP == <>(y = 5)\nView == x\n====\n";
    let m = bound(counter, "SPECIFICATION Spec\nPROPERTY P\nVIEW View\n");
    let spurious = TraceDoc::behavior(vec![json!({"x": 0, "y": 0}), json!({"x": 1, "y": 1})])
        .expect("word")
        .with_ending(Ending::Lasso { back_to: 0 })
        .with_properties(vec!["P".into()]);
    assert!(matches!(result(&m, &spurious), Validation::Unsupported(why) if why == REFUSAL));
    let claimed = spurious.with_concrete_closure();
    assert!(
        matches!(result(&m, &claimed), Validation::Invalid(f) if f.check == Check::Next && f.state == 1),
        "{:?}",
        result(&m, &claimed)
    );
}

/// TLC's Y2: under `SYMMETRY`, `x = b` is equivalent to `x = a`, which made
/// TLC miss the violation. The concrete a-b loop validates.
#[test]
fn symmetry_admits_concrete_closures() {
    let sym = "---- MODULE SymLoop ----\nEXTENDS TLC\nCONSTANTS a, b\nVARIABLE x\n\
        Init == x = a\nNext == x' = IF x = a THEN b ELSE a\n\
        Spec == Init /\\ [][Next]_x\nFairSpec == Spec /\\ WF_x(Next)\n\
        NeverOther == <>(x \\notin {a, b})\nPerms == Permutations({a, b})\n====\n";
    let m = bound(
        sym,
        "CONSTANTS a = a b = b\nSPECIFICATION FairSpec\nPROPERTY NeverOther\nSYMMETRY Perms\n",
    );
    let lasso = TraceDoc::behavior(vec![
        json!({"x": {"model": "a"}}),
        json!({"x": {"model": "b"}}),
    ])
    .expect("word")
    .with_ending(Ending::Lasso { back_to: 0 })
    .with_properties(vec!["NeverOther".into()]);
    assert!(matches!(result(&m, &lasso), Validation::Unsupported(why) if why == REFUSAL));
    assert_eq!(
        result(&m, &lasso.with_concrete_closure()),
        Validation::Valid
    );
}

#[test]
fn the_closure_claim_round_trips_and_rejects_other_values() {
    let doc = TraceDoc::behavior(vec![json!({"x": 0})])
        .expect("word")
        .with_ending(Ending::Stuttering)
        .with_properties(vec!["P".into()]);
    let plain = doc.to_json();
    assert!(plain.get("closure").is_none());
    assert!(!TraceDoc::from_json(&plain).expect("plain").concrete_closure);
    let concrete = doc.with_concrete_closure().to_json();
    assert_eq!(concrete["closure"], "concrete");
    assert!(
        TraceDoc::from_json(&concrete)
            .expect("concrete")
            .concrete_closure
    );
    let mut view = concrete.clone();
    view["closure"] = json!("view");
    let view = TraceDoc::from_json(&view).expect("view");
    assert!(view.view_closure && !view.concrete_closure);
    let mut other = concrete;
    other["closure"] = json!("symmetric");
    assert!(TraceDoc::from_json(&other).is_err());
}

/// Replay cannot evaluate `ENABLED` of `Act` (#2521). `P` is true on every
/// behavior and `F` false on every behavior, so a claim of `P` or a missing
/// claim of `F` is wrong whatever `Q` is, and wherever `Q` stands (#2561).
#[test]
fn a_wrong_claim_is_rejected_beside_an_undecided_one() {
    let source = "---- MODULE Beside ----\nEXTENDS Naturals\nVARIABLES x, y\n\
        vars == <<x, y>>\nInit == x = 0 /\\ y = 0\nNext == x < 2 /\\ x' = x + 1 /\\ y' = y\n\
        Done == x = 3\nAct ==\n  /\\ y = 0\n  /\\ Done' = TRUE\n  /\\ UNCHANGED <<y>>\n\
        Q == WF_<<y, Done>>(Act)\nP == <>(x # 3)\nF == <>FALSE\n\
        Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\nFair == Spec /\\ Q\n====\n";
    let word = |claims: &[&str]| {
        TraceDoc::behavior((0..3).map(|x| json!({"x": x, "y": 0})).collect())
            .expect("word")
            .with_ending(Ending::Stuttering)
            .with_properties(claims.iter().map(|&name| name.to_owned()).collect())
    };
    let judge = |spec: &str, properties: &str, claims: &[&str]| {
        let cfg = format!("SPECIFICATION {spec}\nPROPERTIES {properties}\nCHECK_DEADLOCK FALSE\n");
        result(&bound(source, &cfg), &word(claims))
    };
    let undecided = |found: &Validation| matches!(found, Validation::Unsupported(why) if why.contains("ENABLED"));
    let rejected = |found: &Validation, text: &str| matches!(found, Validation::Invalid(failure) if failure.check == Check::Temporal && failure.detail.contains(text));
    for properties in ["Q P", "P Q"] {
        let found = judge("Spec", properties, &["Q"]);
        assert!(undecided(&found), "{properties}: {found:?}");
        let found = judge("Spec", properties, &["P"]);
        assert!(
            rejected(&found, "property P holds"),
            "{properties}: {found:?}"
        );
    }
    for (properties, both) in [("Q F", ["Q", "F"]), ("F Q", ["F", "Q"])] {
        let found = judge("Spec", properties, &both);
        assert!(undecided(&found), "{properties}: {found:?}");
        let found = judge("Spec", properties, &["Q"]);
        assert!(
            rejected(&found, "property F was omitted"),
            "{properties}: {found:?}"
        );
    }
    // The behavior's own fairness is undecided.
    let found = judge("Fair", "F", &["F"]);
    assert!(undecided(&found), "{found:?}");
    let found = judge("Fair", "P", &["P"]);
    assert!(rejected(&found, "property P holds"), "{found:?}");
}

/// `N` has no truth value on this word, which shows nothing about its claim
/// (#2518). A claim of `P`, which holds, is wrong whatever `N` is.
#[test]
fn a_property_that_is_not_boolean_is_undecided() {
    let source = "---- MODULE NotBoolean ----\nEXTENDS Naturals\nVARIABLE x\n\
        Init == x = 0\nNext == x' = 1 - x\nN == []<>(IF x = 0 THEN x ELSE TRUE)\n\
        A == []<><<IF x = 0 THEN x' ELSE TRUE>>_x\nP == <>(x = 1)\n\
        Spec == Init /\\ [][Next]_x\n====\n";
    let judge = |properties: &str, claims: &[&str]| {
        let cfg = format!("SPECIFICATION Spec\nPROPERTIES {properties}\n");
        let word = TraceDoc::behavior(vec![json!({"x": 0}), json!({"x": 1})])
            .expect("word")
            .with_ending(Ending::Lasso { back_to: 0 })
            .with_properties(claims.iter().map(|&name| name.to_owned()).collect());
        result(&bound(source, &cfg), &word)
    };
    for properties in ["N P", "P N", "A P", "P A"] {
        let name = properties.trim_matches([' ', 'P']);
        let found = judge(properties, &[name]);
        assert!(
            matches!(&found, Validation::Unsupported(why) if why.contains("is integer, not boolean")),
            "{properties}: {found:?}"
        );
        let found = judge(properties, &["P"]);
        assert!(
            matches!(&found, Validation::Invalid(failure) if failure.detail.contains("property P holds")),
            "{properties}: {found:?}"
        );
    }
}
