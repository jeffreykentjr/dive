//! Lassos that close on a `VIEW` (`"closure": "view"`, issue #1695): the
//! validator proves the loop repeats from the closing successor, and rejects
//! or refuses words where it does not.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::sync::Arc;

use dive_trace::{Check, Ending, Session, State, Trace, TraceDoc, Validation};
use dive_value::Value;

/// `x` toggles and `h` counts; the VIEW keeps `x`. `Copy` instead moves `h`
/// into `x`, so the VIEW-closed loop need not repeat.
const MODULE: &str = "---- MODULE ViewClose ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = h + 1
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Grow == x' = 1 - x /\\ h' = h + 1
Copy == x' = (IF h > 1 THEN 5 ELSE 1 - x) /\\ h' = h + 1
CopySpec == Init /\\ [][Copy]_vars /\\ WF_vars(Copy)
View == x
Never == []<>(x = 2)
Big == []<>(h > 100)
Small == <>[](h < 2)
====
";

/// The checker's binding, with its split actions, and the trace session's
/// fresh binding of the same source, which binds predicates only, as the
/// harness's independent validation does.
fn model(spec: &str, property: &str) -> (dive_model::Model, Vec<String>, Session) {
    // One directory per call: tests run on threads of one process.
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-trace-view-close-{spec}-{property}-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("ViewClose.tla");
    std::fs::write(&file, MODULE).expect("module");
    let analysis = dive_sema::analyze_file(&file, &dive_sema::Options::default()).expect("parse");
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let config = dive_config::parse(&format!(
        "SPECIFICATION {spec}\nVIEW View\nPROPERTY {property}\n"
    ))
    .into_config()
    .expect("config");
    let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    let model =
        dive_model::bind(ir.clone(), &config, &dive_model::BindOptions::dive()).expect("model");
    let _ = std::fs::remove_dir_all(&dir);
    let values = config.model_values.clone();
    let recipe = dive_model::Recipe::new(ir, config, dive_eval::Options::dive(), false);
    (model, values, Session::new(recipe, None))
}

fn states(model: &dive_model::Model, values: &[(i64, i64)]) -> Vec<State> {
    let names = dive_trace::variables(model);
    values
        .iter()
        .map(|(x, h)| {
            Arc::from(
                names
                    .iter()
                    .map(|n| Some(Value::from(if n == "x" { *x } else { *h })))
                    .collect::<Vec<_>>(),
            )
        })
        .collect()
}

fn word(model: &dive_model::Model, values: &[(i64, i64)], property: &str) -> Trace {
    let states = states(model, values);
    Trace {
        labels: vec![None; states.len()],
        length: Some(states.len() - 1),
        states,
        ending: Ending::Lasso { back_to: 0 },
        properties: vec![property.into()],
        occurrence: None,
        concrete_closure: false,
        view_closure: true,
        unevaluated: Vec::new(),
        shift: None,
        trace_number: None,
        simulation: false,
        witnesses: Vec::new(),
        draws: Vec::new(),
    }
}

/// Validates `trace` typed and through its serialized document on the
/// checker's binding, and the document on the trace session's.
fn both(
    model: &dive_model::Model,
    values: &[String],
    session: &Session,
    trace: &Trace,
) -> [Validation; 3] {
    let doc = trace.to_doc(model).expect("document");
    let json = doc.to_json();
    assert_eq!(json["closure"], "view", "{json}");
    let transport = TraceDoc::parse(&json.to_string()).expect("transport");
    [
        dive_trace::validate(model, trace).validation,
        dive_trace::validate_doc(model, &transport, values)
            .0
            .validation,
        session.read(&transport).0.validation,
    ]
}

#[test]
fn a_loop_closing_on_the_view_is_valid() {
    let (model, values, session) = model("Spec", "Never");
    let trace = word(&model, &[(0, 0), (1, 1), (0, 2)], "Never");
    for v in both(&model, &values, &session, &trace) {
        assert_eq!(v, Validation::Valid);
    }
}

#[test]
fn a_closing_state_with_another_view_is_invalid() {
    let (model, values, session) = model("Spec", "Never");
    // (1, 1) steps to (0, 2), but the loop claims to go back to (1, 1).
    let mut trace = word(&model, &[(0, 0), (1, 1), (0, 2)], "Never");
    trace.ending = Ending::Lasso { back_to: 1 };
    for v in both(&model, &values, &session, &trace) {
        assert!(
            matches!(&v, Validation::Invalid(f) if f.check == Check::Ending),
            "{v:?}"
        );
    }
}

#[test]
fn a_closing_state_that_is_not_a_successor_is_invalid() {
    let (model, values, session) = model("Spec", "Never");
    let trace = word(&model, &[(0, 0), (1, 1), (0, 7)], "Never");
    for v in both(&model, &values, &session, &trace) {
        assert!(
            matches!(&v, Validation::Invalid(f) if f.state == 2),
            "{v:?}"
        );
    }
}

#[test]
fn an_atom_reading_dropped_data_is_refused() {
    // Whether h > 100 holds again depends on the dropped h.
    let (model, values, session) = model("Spec", "Big");
    let trace = word(&model, &[(0, 0), (1, 1), (0, 2)], "Big");
    for v in both(&model, &values, &session, &trace) {
        assert!(
            matches!(&v, Validation::Unsupported(why) if why.contains("reads data the VIEW drops")),
            "{v:?}"
        );
    }
}

#[test]
fn a_loop_step_that_leaves_its_class_is_refused() {
    // Copy sets x from h: from (0, 2) the loop does not repeat.
    let (model, values, session) = model("CopySpec", "Never");
    let trace = word(&model, &[(0, 0), (1, 1), (0, 2)], "Never");
    for v in both(&model, &values, &session, &trace) {
        assert!(
            matches!(&v, Validation::Unsupported(why) if why.contains("the loop closes on the VIEW")),
            "{v:?}"
        );
    }
}

#[test]
fn a_view_closure_without_named_properties_is_invalid() {
    let (model, values, session) = model("Spec", "Never");
    let mut trace = word(&model, &[(0, 0), (1, 1), (0, 2)], "Never");
    trace.properties.clear();
    let _ = session;
    let v = dive_trace::validate(&model, &trace).validation;
    assert!(
        matches!(&v, Validation::Invalid(f) if f.check == Check::Shape),
        "{v:?}"
    );
    let _ = values;
}

#[test]
fn a_missing_closing_successor_is_invalid() {
    // Claims a VIEW closure but ends on the loop's own last state, whose
    // VIEW is not the loop target's.
    let (model, values, session) = model("Spec", "Never");
    let trace = word(&model, &[(0, 0), (1, 1)], "Never");
    for v in both(&model, &values, &session, &trace) {
        assert!(
            matches!(&v, Validation::Invalid(f) if f.check == Check::Ending),
            "{v:?}"
        );
    }
    let one = word(&model, &[(0, 0)], "Never");
    let v = dive_trace::validate(&model, &one).validation;
    assert!(
        matches!(&v, Validation::Invalid(f) if f.check == Check::Shape),
        "{v:?}"
    );
}

#[test]
fn a_closing_state_differing_where_an_atom_reads_is_refused() {
    // The closing state has x's VIEW but h = 2; Small reads h.
    let (model, values, session) = model("Spec", "Small");
    let trace = word(&model, &[(0, 0), (1, 1), (0, 2)], "Small");
    for v in both(&model, &values, &session, &trace) {
        assert!(
            matches!(&v, Validation::Unsupported(why) if why.contains("reads data the VIEW drops")),
            "{v:?}"
        );
    }
}

#[test]
fn a_forged_loop_step_is_rejected_on_both_bindings() {
    // (0, 0) does not step to (1, 5); the closing (0, 6) still has the loop
    // target's VIEW, so only the step itself is wrong.
    let (model, values, session) = model("Spec", "Never");
    let trace = word(&model, &[(0, 0), (1, 5), (0, 6)], "Never");
    for v in both(&model, &values, &session, &trace) {
        assert!(
            matches!(&v, Validation::Invalid(f) if f.state == 1),
            "{v:?}"
        );
    }
}
