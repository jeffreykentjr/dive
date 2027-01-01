//! Actual weak/strong fairness words, separate from initial invariant queries.
#![allow(clippy::expect_used, reason = "pinned primary fixtures")]

use std::{path::Path, sync::Arc};

use dive_model::{BindOptions, Pred};
use dive_trace::{Check, Ending, Trace, TraceDoc, Validation};
use serde_json::json;

#[test]
fn direct_and_instantiated_fairness_words_match_primary_observations() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/instance-fairness");
    let primary: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/instance-fairness/primary.json"))
            .expect("primary facts");
    let cases = primary["cases"].as_array().expect("cases");
    assert_eq!(cases.len(), 16);
    let mut failures = Vec::new();
    for case in cases {
        let id = case["id"].as_str().expect("id");
        let holds = case["holds"].as_bool().expect("observed property truth");
        assert_eq!(case["verdict_code"], if holds { 2193 } else { 2116 });
        let values = match case["scenario"].as_str().expect("scenario") {
            "continuous_starvation" => vec![(false, true)],
            "intermittent_starvation" => vec![(false, true), (false, false)],
            "disabled_stutter" => vec![(false, false)],
            "recurrent_closing" => vec![(false, true), (true, true)],
            other => unreachable_case(other),
        };
        for (profile, options) in [("tlc", BindOptions::tlc()), ("dive", BindOptions::dive())] {
            let source = fixtures.join(id);
            let analysis = dive_sema::analyze_file(
                &source.join("Fairness.tla"),
                &dive_sema::Options::default(),
            )
            .expect("original primary source");
            assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
            let config = dive_config::parse(
                &std::fs::read_to_string(source.join("Fairness.cfg")).expect("original config"),
            )
            .into_config()
            .expect("config");
            let model = dive_model::bind(
                Arc::new(dive_ir::lower(&analysis).expect("IR")),
                &config,
                &options,
            )
            .expect("model");
            let states = word_states(&model, &values);
            let def = model.ir.root_def("P").expect("P");
            let predicate = Pred::new(
                model.ir.def(def).body,
                model.evaluator.scope(def).expect("P scope"),
            );
            let truth = dive_trace::temporal::evaluate_lasso(&model, &predicate, &states, 0);
            if truth.as_ref().ok() != Some(&vec![holds; states.len()]) {
                failures.push(format!("{id}/{profile}/truth: {truth:?}"));
            }
            let trace = Trace {
                labels: vec![None; states.len()],
                length: Some(states.len()),
                states,
                ending: Ending::Lasso { back_to: 0 },
                properties: vec!["P".into()],
                occurrence: None,
                concrete_closure: false,
                shift: None,
                trace_number: None,
                view_closure: false,
                unevaluated: Vec::new(),
                simulation: false,
                witnesses: Vec::new(),
                draws: Vec::new(),
            };
            let doc = trace.to_doc(&model).expect("serialize actual word");
            let transport = TraceDoc::parse(&doc.to_json().to_string()).expect("parse transport");
            for (route, result) in [
                ("typed", dive_trace::validate(&model, &trace).validation),
                (
                    "serialized",
                    dive_trace::validate_doc(&model, &transport, &config.model_values)
                        .0
                        .validation,
                ),
            ] {
                let expected = if holds {
                    matches!(&result, Validation::Invalid(f) if f.check == Check::Temporal)
                } else {
                    result == Validation::Valid
                };
                if !expected {
                    failures.push(format!("{id}/{profile}/{route}: {result:?}"));
                }
            }
            // A valid property violation cannot excuse a forged initial state.
            let mut forged = doc.clone();
            forged.states[0]["x"] = json!(true);
            let result = dive_trace::validate_doc(&model, &forged, &config.model_values)
                .0
                .validation;
            if !matches!(&result, Validation::Invalid(f) if f.check == Check::Init && f.state == 0)
            {
                failures.push(format!("{id}/{profile}/forged Init: {result:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[allow(clippy::panic, reason = "fixture schema invariant")]
fn unreachable_case(name: &str) -> Vec<(bool, bool)> {
    panic!("unknown scenario {name}")
}

#[allow(clippy::panic, reason = "fixture variable invariant")]
fn panic_variable(name: &str) -> dive_value::Value {
    panic!("unknown variable {name}")
}

fn word_states(model: &dive_model::Model, values: &[(bool, bool)]) -> Vec<dive_trace::State> {
    values
        .iter()
        .map(|(x, g)| {
            Arc::from(
                dive_trace::variables(model)
                    .iter()
                    .map(|name| {
                        Some(match name.as_str() {
                            "x" => (*x).into(),
                            "g" => (*g).into(),
                            other => panic_variable(other),
                        })
                    })
                    .collect::<Vec<_>>(),
            )
        })
        .collect()
}

/// Fairness of `v' = 0` or `v' = 1` written in modules whose
/// variables an `INSTANCE` renames, beside the same condition in the root.
const RENAMED: &str = r"---- MODULE Renamed ----
EXTENDS Naturals
VARIABLES x, y
---- MODULE Abs ----
VARIABLES v, w
vs == <<v>>
Id(z) == z
Set(e) == v' = e
Weak(e) == WF_v(Set(e))
Strong(e) == SF_v(Set(e))
WeakTuple(e) == WF_<<v>>(Set(e))
WeakDefined(e) == WF_vs(Set(e))
WeakApplied(e) == WF_(Id(v))(Set(e))
WeakLet(e) == LET t == v IN WF_t(Set(e))
StrongLet(e) == LET A == Set(e) IN SF_v(A)
Fair(A, t) == WF_t(A)
WeakPassed(e) == Fair(Set(e), v)
FairAction(A) == WF_v(A)
WeakPassedAction(e) == FairAction(Set(e))
====
---- MODULE Mid ----
VARIABLES p, q
B == INSTANCE Abs WITH v <- p, w <- q
Weak(e) == B!Weak(e)
WeakHere(e) == WF_p(B!Set(e))
====
A == INSTANCE Abs WITH v <- x, w <- y
Twice == INSTANCE Abs WITH v <- x, w <- x
Param(k) == INSTANCE Abs WITH v <- x, w <- k
Nested == INSTANCE Mid WITH p <- x, q <- y
Init == x \in 0..1 /\ y = 0
Next == x' \in {x, 1 - x} /\ y' = y
Spec == Init /\ [][Next]_<<x, y>>
Zero == WF_x(x' = 0)
One == WF_x(x' = 1)
RenamedZero == A!Weak(0)
RenamedOne == A!Weak(1)
====
";

fn renamed(property: &str, options: &BindOptions) -> dive_model::Model {
    renamed_source(RENAMED, property, options)
}

fn renamed_source(source: &str, property: &str, options: &BindOptions) -> dive_model::Model {
    let analysis = dive_sema::analyze_source("Renamed.tla", source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let config = dive_config::parse(&format!(
        "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY {property}\n"
    ))
    .into_config()
    .expect("config");
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    dive_model::bind(ir, &config, options).expect("model")
}

fn renamed_lasso(property: &str, xs: &[i64]) -> Trace {
    Trace {
        labels: vec![None; xs.len()],
        length: Some(xs.len()),
        states: xs
            .iter()
            .map(|&x| Arc::from([Some(x.into()), Some(0.into())]))
            .collect(),
        ending: Ending::Lasso { back_to: 0 },
        properties: vec![property.into()],
        occurrence: None,
        concrete_closure: false,
        shift: None,
        trace_number: None,
        view_closure: false,
        unevaluated: Vec::new(),
        simulation: false,
        witnesses: Vec::new(),
        draws: Vec::new(),
    }
}

/// A true lasso is accepted, and a lasso of a behavior the renamed fairness
/// allows is rejected, whether it is claimed directly or made by changing a
/// state of a true one (#2504).
#[test]
fn renamed_instance_fairness_accepts_true_lassos_and_rejects_corrupted_ones() {
    for options in [BindOptions::tlc(), BindOptions::dive()] {
        for (property, violated, others) in [
            ("RenamedZero", vec![1], [vec![0], vec![0, 1], vec![1, 0]]),
            ("RenamedOne", vec![0], [vec![1], vec![0, 1], vec![1, 0]]),
        ] {
            let model = renamed(property, &options);
            let truth = renamed_lasso(property, &violated);
            assert_eq!(
                dive_trace::validate(&model, &truth).validation,
                Validation::Valid,
                "{property}"
            );
            for xs in others {
                let result = dive_trace::validate(&model, &renamed_lasso(property, &xs));
                assert!(
                    matches!(&result.validation, Validation::Invalid(f) if f.check == Check::Temporal),
                    "{property} {xs:?}: {result:?}"
                );
            }
            let mut corrupted = truth.to_doc(&model).expect("document");
            corrupted.states[0]["x"] = json!(1 - violated[0]);
            let result = dive_trace::validate_doc(&model, &corrupted, &[]).0;
            assert!(
                matches!(&result.validation, Validation::Invalid(f) if f.check == Check::Temporal),
                "{property}: {result:?}"
            );
        }
    }
}

/// Every way of writing the condition through an instance has the truth of
/// the condition written in the root.
#[test]
fn renamed_instance_fairness_has_the_truth_of_the_direct_condition() {
    let forms = [
        "A!Weak",
        "A!Strong",
        "A!WeakTuple",
        "A!WeakDefined",
        "A!WeakApplied",
        "A!WeakLet",
        "A!StrongLet",
        "Twice!Weak",
        "Param(2)!Weak",
        "Nested!Weak",
        "Nested!WeakHere",
    ];
    for (profile, options) in [("tlc", BindOptions::tlc()), ("dive", BindOptions::dive())] {
        for target in [0, 1] {
            for form in forms {
                let source = RENAMED.replace(
                    "RenamedOne == A!Weak(1)",
                    &format!("RenamedOne == {form}({target})"),
                );
                let model = renamed_source(&source, "RenamedOne", &options);
                for xs in [vec![0], vec![1], vec![0, 1], vec![1, 0], vec![0, 0, 1]] {
                    let holds = xs != [1 - target];
                    let direct = if target == 0 { "Zero" } else { "One" };
                    for name in ["RenamedOne", direct] {
                        let def = model.ir.root_def(name).expect(name);
                        let predicate = Pred::new(
                            model.ir.def(def).body,
                            model.evaluator.scope(def).expect("scope"),
                        );
                        let states = renamed_lasso(name, &xs).states;
                        assert_eq!(
                            dive_trace::temporal::evaluate_lasso(&model, &predicate, &states, 0)
                                .map(|truth| truth[0]),
                            Ok(holds),
                            "{profile} {form}({target}) as {name} on {xs:?}"
                        );
                    }
                }
            }
        }
    }
}

/// An action passed to an operator of an instance that applies fairness to it
/// has the truth of the direct condition. TLC stops with an error where only
/// the action is passed (D-081), and `--compat=tlc` refuses that by name.
#[test]
fn renamed_instance_fairness_of_an_action_argument_is_decided() {
    for (compat, options) in [(true, BindOptions::tlc()), (false, BindOptions::dive())] {
        for (form, tlc_decides) in [
            ("A!WeakPassed", true),
            ("A!WeakPassedAction", false),
            ("Twice!WeakPassedAction", false),
        ] {
            let source = RENAMED.replace(
                "RenamedOne == A!Weak(1)",
                &format!("RenamedOne == {form}(1)"),
            );
            let model = renamed_source(&source, "RenamedOne", &options);
            let def = model.ir.root_def("RenamedOne").expect("RenamedOne");
            let predicate = Pred::new(
                model.ir.def(def).body,
                model.evaluator.scope(def).expect("scope"),
            );
            for xs in [vec![0], vec![1], vec![0, 1]] {
                let states = renamed_lasso("RenamedOne", &xs).states;
                let truth = dive_trace::temporal::evaluate_lasso(&model, &predicate, &states, 0);
                // The word 0, 1 takes the action, so nothing asks whether it is
                // enabled.
                if compat && !tlc_decides && xs.len() == 1 {
                    let error = format!("{:?}", truth.expect_err(form));
                    assert!(
                        error.contains("(--compat=tlc: TLC reports an error here)"),
                        "{form} on {xs:?}: {error}"
                    );
                } else {
                    assert_eq!(truth.map(|t| t[0]), Ok(xs != [0]), "{form} on {xs:?}");
                }
            }
        }
    }
}

const SWAPPED: &str = r"---- MODULE Renamed ----
EXTENDS Naturals
---- MODULE Inner ----
VARIABLES x, y
Can(A, s) == ENABLED <<s' = 1 - s /\ A>>_<<x, y>>
Action == LET same == UNCHANGED x IN Can(same, x)
State == LET s == x IN Can(UNCHANGED x, s)
====
VARIABLES x, y
I == INSTANCE Inner WITH x <- y, y <- x
Init == x = 1 /\ y = 1
Next == UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>>
Action == []<>I!Action
State == []<>I!State
NotAction == ~Action
NotState == ~State
====
";

/// A `LET` value passed as an argument into an `ENABLED` (#2524): the lasso
/// violates the property, and the same lasso claimed for its negation is
/// rejected.
#[test]
fn let_values_passed_into_enabled_decide_the_claimed_property() {
    for options in [BindOptions::tlc(), BindOptions::dive()] {
        for name in ["Action", "State"] {
            for (property, violated) in [(name.to_owned(), true), (format!("Not{name}"), false)] {
                let model = renamed_source(SWAPPED, &property, &options);
                let mut lasso = renamed_lasso(&property, &[1]);
                lasso.states = vec![Arc::from([Some(1.into()), Some(1.into())])];
                let result = dive_trace::validate(&model, &lasso);
                if violated {
                    assert_eq!(result.validation, Validation::Valid, "{property}");
                } else {
                    assert!(
                        matches!(&result.validation, Validation::Invalid(f) if f.check == Check::Temporal),
                        "{property}: {result:?}"
                    );
                }
            }
        }
    }
}
