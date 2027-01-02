//! Independent periodic behavior and named-property claims.
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use std::sync::Arc;

use dive_model::Model;
use dive_trace::{Check, Ending, TraceDoc, Validation, validate_doc};
use serde_json::json;

/// [`word`] as written before version 12.
const WRITTEN: &str = r#"{"ending":{"back_to":0,"kind":"lasso"},"format":"dive-trace","properties":["P"],"states":[{"action":null,"values":{"x":false}},{"action":null,"values":{"x":true}}],"variables":["x"],"version":1}"#;

const SPEC: &str = "---- MODULE Claims ----\nVARIABLE x\nInit == x = FALSE\n\
    Next == x' = ~x\nSpec == Init /\\ [][Next]_x\n\
    P == <>[]x\nQ == <>[]~x\nChanges == x' # x\nA == [][x' = TRUE]_x\n====\n";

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

fn word() -> TraceDoc {
    TraceDoc::behavior(vec![json!({"x":false}), json!({"x":true})])
        .expect("word")
        .with_ending(Ending::Lasso { back_to: 0 })
        .with_properties(vec!["P".into()])
}

fn result(model: &Model, doc: &TraceDoc) -> Validation {
    validate_doc(model, doc, &[]).0.validation
}

#[test]
fn closing_edge_and_claimed_truth_are_both_checked() {
    let m = bound(SPEC, "SPECIFICATION Spec\nPROPERTY P\n");
    let doc = word();
    assert_eq!(result(&m, &doc), Validation::Valid);
    // Stuttering at TRUE is a permitted behavior, but satisfies P.
    let changed = doc.clone().with_ending(Ending::Stuttering);
    assert!(matches!(result(&m, &changed), Validation::Invalid(f) if f.check == Check::Temporal));
    let unknown = doc.clone().with_properties(vec!["Missing".into()]);
    assert!(matches!(result(&m, &unknown), Validation::Invalid(f) if f.check == Check::Ending));
    let past_end = doc.clone().with_ending(Ending::Lasso { back_to: 2 });
    assert!(matches!(result(&m, &past_end), Validation::Invalid(f) if f.check == Check::Shape));
    // The last transition of the cycle violates the action property A.
    let m = bound(SPEC, "SPECIFICATION Spec\nPROPERTY P A\n");
    assert!(matches!(result(&m, &doc), Validation::Invalid(f) if f.check == Check::ImpliedAction));
}

#[test]
fn named_set_is_complete_and_legacy_claims_stay_unsupported() {
    let m = bound(SPEC, "SPECIFICATION Spec\nPROPERTY P Q\n");
    assert!(
        matches!(result(&m, &word()), Validation::Invalid(f) if f.check == Check::Temporal && f.detail.contains("omitted"))
    );
    let all = word().with_properties(vec!["P".into(), "Q".into()]);
    assert_eq!(result(&m, &all), Validation::Valid);
    let reversed = word().with_properties(vec!["Q".into(), "P".into()]);
    assert!(
        matches!(result(&m, &reversed), Validation::Invalid(f) if f.check == Check::Ending && f.detail.contains("configured order"))
    );
    let reversed_model = bound(SPEC, "SPECIFICATION Spec\nPROPERTY Q P\n");
    assert_eq!(result(&reversed_model, &reversed), Validation::Valid);
    let duplicate = all.clone().with_properties(vec!["P".into(), "P".into()]);
    assert!(matches!(result(&m, &duplicate), Validation::Invalid(f) if f.check == Check::Ending));
    let legacy = word().with_properties(vec![]);
    assert!(matches!(result(&m, &legacy), Validation::Unsupported(s) if s.contains("liveness")));
    let nonperiodic = all.with_ending(Ending::Behavior);
    assert!(matches!(result(&m, &nonperiodic), Validation::Invalid(f) if f.check == Check::Ending));
}

/// A word can leave a property open that its producer could not evaluate. It
/// still has to name every other false one. The validator evaluates an open
/// property itself and says what it finds.
#[test]
fn an_unevaluated_property_is_left_open() {
    let open = |claims: &[&str], names: &[&str]| {
        let mut doc = word().with_properties(claims.iter().map(ToString::to_string).collect());
        doc.unevaluated = names.iter().map(ToString::to_string).collect();
        doc
    };
    let m = bound(SPEC, "SPECIFICATION Spec\nPROPERTY P Q\n");
    let doc = open(&["P"], &["Q"]);
    let report = validate_doc(&m, &doc, &[]).0;
    assert_eq!(report.validation, Validation::Valid);
    let noted = |report: &dive_trace::Report, text: &str| {
        let about = |note: &&String| note.to_lowercase().contains("temporal property");
        let named: Vec<_> = report.notes.iter().filter(about).collect();
        assert_eq!(named.len(), 1, "{report:?}");
        assert!(named[0].contains(text), "{report:?}");
    };
    noted(
        &report,
        "Q, which the trace lists as not evaluated, is false",
    );
    let json = doc.to_json();
    assert_eq!(json["version"], 12);
    assert_eq!(TraceDoc::from_json(&json).expect("document"), doc);
    for (key, value) in [
        ("version", json!(1)),
        ("unevaluated", json!([])),
        ("unevaluated", json!(3)),
        ("properties", json!([])),
    ] {
        let mut changed = json.clone();
        changed[key] = value;
        assert!(TraceDoc::from_json(&changed).is_err(), "{changed}");
    }
    // A reader that does not know the version names it.
    let mut later = json.clone();
    later["version"] = json!(13);
    let refused = TraceDoc::from_json(&later).expect_err("unknown version");
    assert!(refused.contains("version Some(13)"), "{refused}");
    for (claims, names) in [
        (&["P"][..], &["Missing"][..]),
        (&["P"], &["P"]),
        (&["P"], &["Q", "Q"]),
        (&[], &["P"]),
    ] {
        let report = result(&m, &open(claims, names));
        assert!(matches!(report, Validation::Invalid(_)), "{report:?}");
    }
    // The open property is the false one, so the claim on the other is wrong.
    let m = bound(
        &SPEC.replace("Q == <>[]~x", "Q == []<>x"),
        "SPECIFICATION Spec\nPROPERTY P Q\n",
    );
    let report = result(&m, &open(&["Q"], &["P"]));
    assert!(matches!(report, Validation::Invalid(_)), "{report:?}");
    let m = bound(
        &SPEC.replace("====", "R == []<>(x /\\ ~x)\n===="),
        "SPECIFICATION Spec\nPROPERTY P Q R\n",
    );
    let report = result(&m, &open(&["P"], &["Q"]));
    assert!(
        matches!(&report, Validation::Invalid(f) if f.detail.contains("omitted")),
        "{report:?}"
    );
    // A list that hides the false `R` does not hide it from the reader.
    let hidden = validate_doc(&m, &open(&["P", "Q"], &["R"]), &[]).0;
    assert_eq!(hidden.validation, Validation::Valid);
    noted(
        &hidden,
        "R, which the trace lists as not evaluated, is false",
    );
    // A part of `E` has no value for the validator either.
    let m = bound(
        &SPEC.replace("====", "E == []<>([f |-> x].g)\nH == []<>x\n===="),
        "SPECIFICATION Spec\nPROPERTY P E H\n",
    );
    let report = validate_doc(&m, &open(&["P"], &["E"]), &[]).0;
    assert_eq!(report.validation, Validation::Valid);
    noted(&report, "nothing about temporal property E");
    let report = validate_doc(&m, &open(&["P"], &["H"]), &[]).0;
    assert!(
        matches!(&report.validation, Validation::Unsupported(_)),
        "E is not listed: {report:?}"
    );
    noted(&report, "H, which the trace lists as not evaluated, holds");
}

/// A word without open properties is written as before version 12.
#[test]
fn a_word_without_open_properties_keeps_its_text() {
    let doc = word().with_properties(vec!["P".into()]);
    let json = doc.to_json();
    assert_eq!(json["version"], 1);
    assert!(json.get("unevaluated").is_none(), "{json}");
    assert_eq!(json.to_string(), WRITTEN);
}

/// A part without a value counts as unknown: the claim stands only where the
/// property is false whatever the part is, under each operator.
#[test]
fn a_claim_stands_when_a_part_without_a_value_does_not_matter() {
    let claim = |property: &str, claimed: bool| {
        let source = format!(
            "---- MODULE Parts ----\nEXTENDS Integers\nVARIABLE x\nInit == x = FALSE\n\
             Next == x' = ~x\nSpec == Init /\\ [][Next]_x\nE == <<1>>[3] = 1\n\
             P == {property}\nQ == <>[]x\n====\n"
        );
        let m = bound(&source, "SPECIFICATION Spec\nPROPERTY P Q\n");
        let named = if claimed { vec!["P", "Q"] } else { vec!["Q"] };
        let doc = word().with_properties(named.into_iter().map(String::from).collect());
        let report = validate_doc(&m, &doc, &[]).0;
        let noted = report
            .notes
            .iter()
            .filter(|note| {
                note.starts_with("A part of P cannot be evaluated on this word, at line ")
            })
            .count();
        (report.validation, noted)
    };
    // False whatever `E` is.
    for property in [
        "~([]<>x \\/ []<>E)",
        "<>[]x /\\ []<>E",
        "[]<>x => <>[](x /\\ x # E) /\\ <>[]x",
        "[]<>x ~> (<>[]E /\\ <>[]x)",
        "([]<>E /\\ <>[]x) <=> []<>x",
        "IF []<>E THEN <>[]x ELSE <>[]~x",
        "~(IF []<>x THEN <>x ELSE []<>E)",
        "\\A i \\in 1..2 : ([]<>(i = 1 /\\ E) /\\ <>[]x)",
        "<>[]x /\\ []<><<E>>_x",
        "<>[]x /\\ <>[][E]_x",
        // Fairness of an action with such a part, and whether it is enabled.
        "~([]<>x \\/ WF_x(E /\\ x' = ~x))",
        "~([]<>x \\/ SF_x(E /\\ x' = ~x))",
        "<>[]x /\\ WF_x(E /\\ x' = ~x)",
        "<>[]x /\\ ~SF_x(E /\\ x' = ~x)",
        "<>[]x /\\ []<>ENABLED (E /\\ x' = x)",
        "~([]<>x \\/ []<>ENABLED (E /\\ x' = x))",
        // It is taken infinitely often, or not enabled infinitely often.
        "~SF_x((x => E) /\\ x' = ~x)",
        "~WF_x(x /\\ E /\\ x' = ~x)",
    ] {
        let (stated, noted) = claim(property, true);
        assert_eq!((stated, noted), (Validation::Valid, 1), "{property}");
        // Leaving it out claims that it holds.
        let (omitted, _) = claim(property, false);
        assert!(
            matches!(omitted, Validation::Invalid(f) if f.check == Check::Temporal),
            "{property}"
        );
        // Its negation is true, so the claim is wrong.
        let (negated, _) = claim(&format!("~({property})"), true);
        assert!(
            matches!(negated, Validation::Invalid(f) if f.check == Check::Temporal),
            "{property}"
        );
        assert_eq!(claim(&format!("~({property})"), false).0, Validation::Valid);
    }
    // The value depends on `E`.
    for property in [
        "[]<>E",
        "~[]<>E",
        "[]<>x /\\ []<>E",
        "<>[]x \\/ <>[]E",
        "[]<>x => []<>E",
        "x ~> E",
        "[]<>E <=> []<>E",
        "[]<>E <=> []<>x",
        "IF []<>E THEN <>x ELSE <>[]x",
        "IF []<>x THEN []<>E ELSE <>x",
        "WF_x(E /\\ x' = ~x)",
        "~WF_x(E /\\ x' = ~x)",
        "SF_x(E /\\ x' = ~x)",
        "~SF_x(x /\\ E /\\ x' = ~x)",
        "[]<>x => SF_x(E /\\ x' = ~x)",
        "[]<>ENABLED (E /\\ x' = x)",
        "[]<>x /\\ []<>ENABLED (E /\\ x' = x)",
    ] {
        for claimed in [true, false] {
            let (stated, noted) = claim(property, claimed);
            assert!(matches!(stated, Validation::Unsupported(_)), "{property}");
            assert_eq!(noted, 0, "{property}");
        }
    }
}

/// The word goes around `0, 1, 2`, and `E` has no value. The action that
/// fairness names never occurs, and is enabled unless `E` decides.
#[test]
fn fairness_of_an_action_without_a_value_in_one_state() {
    let model = |fairness: &str, property: &str| {
        let source = format!(
            "---- MODULE Ring ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\n\
             Next == n' = (n + 1) % 3\nE == <<1>>[3] = 1\n\
             Spec == Init /\\ [][Next]_n{fairness}\nP == {property}\nQ == <>[](n = 1)\n====\n"
        );
        bound(&source, "SPECIFICATION Spec\nPROPERTY P Q\n")
    };
    // `Q` is false on the word. `claim` says that `P` is too.
    let listing = |names: &[&str]| {
        TraceDoc::behavior(vec![json!({"n":0}), json!({"n":1}), json!({"n":2})])
            .expect("word")
            .with_ending(Ending::Lasso { back_to: 0 })
            .with_properties(names.iter().copied().map(String::from).collect())
    };
    let (word, claim) = (|| listing(&["Q"]), || listing(&["P", "Q"]));
    let wrong =
        |is: Validation, check: Check| matches!(is, Validation::Invalid(f) if f.check == check);
    let back = "n' = (n + 2) % 3";
    // Enabled in states 0 and 2, so strong fairness is false. Weak fairness
    // is true where `E` is false.
    let one = format!("{back} /\\ (n = 1 => E)");
    // Not enabled in states 0 and 2, so weak fairness is true. Strong
    // fairness is false where `E` is true.
    let other = format!("{back} /\\ n = 1 /\\ E");
    for (fair, unfair, open) in [
        (
            format!("~SF_n({one})"),
            format!("SF_n({one})"),
            format!("WF_n({one})"),
        ),
        (
            format!("WF_n({other})"),
            format!("~WF_n({other})"),
            format!("SF_n({other})"),
        ),
    ] {
        assert_eq!(result(&model("", &unfair), &claim()), Validation::Valid);
        assert!(wrong(result(&model("", &unfair), &word()), Check::Temporal));
        assert_eq!(result(&model("", &fair), &word()), Validation::Valid);
        assert!(wrong(result(&model("", &fair), &claim()), Check::Temporal));
        // The same in the specification.
        let of = |fairness: &str| model(&format!(" /\\ {fairness}"), "<>[](n = 0)");
        assert_eq!(result(&of(&fair), &claim()), Validation::Valid);
        assert!(wrong(result(&of(&unfair), &claim()), Check::Fairness));
        assert!(wrong(result(&of(&fair), &word()), Check::Temporal));
        for open in [open.clone(), format!("~{open}")] {
            for doc in [claim(), word()] {
                let property = result(&model("", &open), &doc);
                assert!(matches!(property, Validation::Unsupported(_)), "{open}");
            }
            let specification = result(&of(&open), &claim());
            assert!(
                matches!(specification, Validation::Unsupported(_)),
                "{open}"
            );
        }
    }
}

#[test]
fn temporal_behavior_conjuncts_must_hold_and_recurring_action_certifies_fairness() {
    let src = SPEC.replace(
        "Spec == Init /\\ [][Next]_x",
        "Spec == Init /\\ [][Next]_x /\\ []<>x",
    );
    let m = bound(&src, "SPECIFICATION Spec\nPROPERTY P\n");
    let doc = TraceDoc::behavior(vec![json!({"x":false})])
        .expect("word")
        .with_ending(Ending::Stuttering)
        .with_properties(vec!["P".into()]);
    assert!(matches!(result(&m, &doc), Validation::Invalid(f) if f.check == Check::Fairness));
    let src = SPEC.replace(
        "Spec == Init /\\ [][Next]_x",
        "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)",
    );
    let m = bound(&src, "SPECIFICATION Spec\nPROPERTY P\n");
    // The cycle executes <<Next>>_x infinitely often, proving WF without
    // needing to decide whether some other action is enabled.
    assert_eq!(result(&m, &word()), Validation::Valid);
    let stutter = TraceDoc::behavior(vec![json!({"x":false})])
        .expect("word")
        .with_ending(Ending::Stuttering)
        .with_properties(vec!["P".into()]);
    assert!(matches!(result(&m,&stutter),Validation::Invalid(f) if f.check == Check::Fairness));
}

#[test]
fn implicit_stutters_bypass_action_constraints_but_real_edges_do_not() {
    let m = bound(
        SPEC,
        "SPECIFICATION Spec\nPROPERTY P\nACTION_CONSTRAINT Changes\n",
    );
    let doc = TraceDoc::behavior(vec![json!({"x":false}), json!({"x":false})])
        .expect("word")
        .with_ending(Ending::Stuttering)
        .with_properties(vec!["P".into()]);
    assert_eq!(result(&m, &doc), Validation::Valid);
    let src = SPEC.replace("Changes == x' # x", "Changes == x' = x");
    let m = bound(
        &src,
        "SPECIFICATION Spec\nPROPERTY P\nACTION_CONSTRAINT Changes\n",
    );
    assert!(
        matches!(result(&m, &word()), Validation::Invalid(f) if f.check == Check::ActionConstraint)
    );
    // State constraints still apply to every state, including the last.
    let src = SPEC.replace("Changes == x' # x", "Changes == x = FALSE");
    let m = bound(&src, "SPECIFICATION Spec\nPROPERTY P\nCONSTRAINT Changes\n");
    assert!(matches!(result(&m, &word()), Validation::Invalid(f) if f.check == Check::Constraint));
}

/// `P` has no value on a step to `x = 0`. A step that leaves the state as it is
/// satisfies `[A]_v` all the same, and no other step does.
#[test]
fn an_action_property_without_a_value_holds_on_a_stuttering_step_only() {
    let model = |action: &str, sub: &str| {
        let source = format!(
            "---- MODULE Box ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x \\in 0..1 /\\ y = 0\n\
             Next == (x' = 1 - x /\\ y' = y) \\/ (x' = x /\\ y' = 1 - y)\n\
             Spec == Init /\\ [][Next]_<<x, y>>\nP == [][{action}]_{sub}\nQ == []<>(x = 7)\n====\n"
        );
        bound(&source, "SPECIFICATION Spec\nPROPERTY P Q\n")
    };
    let word = |states: &[(i32, i32)], ending: Ending| {
        let states = states.iter().map(|(x, y)| json!({"x": x, "y": y}));
        TraceDoc::behavior(states.collect())
            .expect("word")
            .with_ending(ending)
            .with_properties(vec!["Q".into()])
    };
    let lasso = |back_to| Ending::Lasso { back_to };
    let action = "1 \\div x' < 9";
    for sub in ["x", "y", "<<x, y>>"] {
        let m = model(action, sub);
        for ending in [Ending::Stuttering, lasso(0), lasso(1), lasso(2)] {
            let doc = word(&[(0, 0), (0, 0), (0, 0)], ending);
            assert_eq!(result(&m, &doc), Validation::Valid, "{sub}");
        }
        for (states, ending, at) in [
            // The step that changes `x` comes before the stuttering one, is the
            // closing one, or stands where the stuttering one was.
            (vec![(1, 0), (0, 0), (0, 0)], lasso(1), 1),
            (vec![(0, 0), (0, 0), (1, 0)], lasso(0), 2),
            (vec![(0, 0), (1, 0), (0, 0)], lasso(2), 2),
            (vec![(1, 0), (0, 0)], Ending::Stuttering, 1),
            // A step of `Next` that leaves `x` as it is.
            (vec![(0, 0), (0, 1), (0, 1)], lasso(1), 1),
        ] {
            let doc = word(&states, ending);
            assert!(
                matches!(result(&m, &doc), Validation::Invalid(f)
                    if f.check == Check::ImpliedAction && f.state == at),
                "{sub} {states:?}"
            );
        }
    }
    // The same state gives `v` no other value, so it needs none.
    let m = model(action, "(1 \\div x)");
    let doc = word(&[(0, 0), (0, 0)], lasso(0));
    assert_eq!(result(&m, &doc), Validation::Valid);
    // A step that changes a variable is no stuttering step, whichever it is and
    // wherever it stands, also where `v` has no value on either side of it.
    for (states, ending, at) in [
        (vec![(0, 0), (0, 1), (0, 1)], lasso(1), 1),
        (vec![(0, 0), (0, 1)], Ending::Stuttering, 1),
        (vec![(0, 0), (0, 0), (0, 1)], lasso(2), 2),
        (vec![(0, 0), (0, 0), (0, 1)], lasso(0), 2),
        (vec![(1, 0), (0, 0), (0, 0)], lasso(1), 1),
    ] {
        let doc = word(&states, ending);
        assert!(
            matches!(result(&m, &doc), Validation::Invalid(f)
                if f.check == Check::ImpliedAction && f.state == at),
            "{states:?}"
        );
    }
    // Only the step that closes the loop has no value for `A`.
    let closing = |sub: &str, init: (i32, i32), next: (i32, i32)| {
        let m = model("x' = 1 \\/ 1 \\div x' < 9", sub);
        result(&m, &word(&[init, next], lasso(0)))
    };
    for sub in ["x", "(1 \\div x)"] {
        assert!(
            matches!(closing(sub, (0, 0), (1, 0)), Validation::Invalid(f)
                if f.check == Check::ImpliedAction && f.state == 1),
            "{sub}"
        );
    }
    // An action with the value FALSE still decides the other steps.
    let m = model("x' = 9", "x");
    let doc = word(&[(0, 0), (0, 0)], lasso(0));
    assert_eq!(result(&m, &doc), Validation::Valid);
    let doc = word(&[(0, 0), (1, 0), (1, 0)], lasso(1));
    assert!(matches!(result(&m, &doc), Validation::Invalid(f) if f.check == Check::ImpliedAction));
}

#[test]
fn wrapper_claims_cannot_disagree_with_the_inner_document() {
    let doc = word();
    let raw = doc.to_json();
    assert_eq!(TraceDoc::from_json(&raw).expect("round trip"), doc);
    let wrapped = json!({"counterexample":{"properties":["Q"],"trace":raw}});
    assert!(TraceDoc::from_json(&wrapped).is_err());
    let all = word().with_properties(vec!["P".into(), "Q".into()]);
    let wrapped = json!({"counterexample":{"properties":["Q","P"],"trace":all.to_json()}});
    assert!(TraceDoc::from_json(&wrapped).is_err());
    let wrapped = json!({"counterexample":{"properties":["P","Q"],"trace":all.to_json()}});
    assert_eq!(
        TraceDoc::from_json(&wrapped).expect("same ordered names"),
        all
    );
}

#[test]
fn lossy_reader_preflights_before_scoring_effectful_initial_predicates() {
    let src = SPEC
        .replace("VARIABLE x", "EXTENDS TLC\nVARIABLE x")
        .replace(
            "Init == x = FALSE",
            "Init == PrintT(\"must not print\") /\\ x = FALSE",
        );
    let m = bound(&src, "SPECIFICATION Spec\nPROPERTY P\n");
    let _ = m.take_output();
    let doc = TraceDoc::parse(
        r#"{"vars":["x"],"counterexample":{"state":[[1,{"x":false}]],"action":[]}}"#,
    )
    .expect("TLC document")
    .with_ending(Ending::Stuttering)
    .with_properties(vec!["P".into()]);
    assert!(matches!(result(&m, &doc), Validation::Unsupported(s) if s.contains("side effects")));
    assert_eq!(m.take_output(), Vec::<String>::new());
}

#[test]
fn pinned_liveness_words_validate_including_recurring_fair_actions() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../dive-liveness/tests/fixtures/tlc-probes");
    let mut valid = 0;
    for name in [
        "LvNoFair",
        "LvEAPrefix",
        "LvAlwaysEventually",
        "LvEventuallyAlways",
        "LvLeadsTo",
        "LvActionProp",
        "LvLassoMid",
        "LvStutterActionConstraint",
        "LvWFIntermittent",
        "LvStutterEnd",
    ] {
        let src =
            std::fs::read_to_string(root.join(format!("specs/{name}/{name}.tla"))).expect("source");
        let cfg =
            std::fs::read_to_string(root.join(format!("specs/{name}/{name}.cfg"))).expect("cfg");
        let m = bound(&src, &cfg);
        let raw =
            std::fs::read_to_string(root.join(format!("tlc-2026.10.06.014338/{name}.trace.json")))
                .expect("trace");
        let j: serde_json::Value = serde_json::from_str(&raw).expect("JSON");
        let actions = j["counterexample"]["action"].as_array().expect("actions");
        let back = usize::try_from(
            actions.last().expect("loop")[2][0]
                .as_u64()
                .expect("target"),
        )
        .expect("index")
            - 1;
        let doc = TraceDoc::parse(&raw)
            .expect("document")
            .with_ending(Ending::Lasso { back_to: back })
            .with_properties(vec!["Prop".into()]);
        let r = result(&m, &doc);
        match r {
            Validation::Valid => valid += 1,
            Validation::Unsupported(s) => {
                panic!("pinned recurring-action control {name} was refused: {s}")
            }
            Validation::Invalid(f) => panic!("{name}: {f:?}"),
            other => panic!("{name}: unexpected validation {other:?}"),
        }
    }
    assert!(
        valid == 10,
        "controls must exercise actual certification, got {valid}"
    );
}

#[test]
fn nested_filter_domains_share_completed_source_checks() {
    use std::fmt::Write as _;

    let mut source = String::from(
        "---- MODULE Nested ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\nD0(a) == a\n",
    );
    for level in 1..=12 {
        writeln!(
            source,
            "D{level}(a) == {{z \\in D{}(a) : z \\in a}}",
            level - 1
        )
        .expect("write to string");
    }
    source.push_str("P == <> (2 \\in D12(IF x THEN {0} ELSE {1}))\n====\n");
    let model = bound(&source, "INIT Init\nNEXT Next\nPROPERTY P\n");
    assert_eq!(result(&model, &word()), Validation::Valid);
}
