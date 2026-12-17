//! A trace may witness an emitted error, but its stored states need an identity.

use std::sync::Arc;

use dive_trace::{Check, Ending, Session, TraceDoc, Validation};
use serde_json::{Value, json};

type TestResult = Result<(), Box<dyn std::error::Error>>;

const SPEC: &str = r"---- MODULE Hole ----
EXTENDS Integers
VARIABLES v, w
Init == v = 0 /\ w = 0
Next == w = 0 /\ v' = [a |-> {1, TRUE}] /\ w' = 1
Spec == Init /\ [][Next]_w
Inv == w = 0
Live == <>(w = 2)
====
";

fn validation(
    source: &str,
    cfg: &str,
    states: Vec<Value>,
    ending: Ending,
    properties: &[&str],
) -> Result<Validation, Box<dyn std::error::Error>> {
    let session = session(source, cfg)?;
    let doc = TraceDoc::behavior(states)?
        .with_ending(ending)
        .with_properties(properties.iter().map(|name| (*name).into()).collect());
    Ok(session.try_read(&doc)?.0.validation)
}

fn session(source: &str, cfg: &str) -> Result<Session, Box<dyn std::error::Error>> {
    let analysis = dive_sema::analyze_source("Hole.tla", source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let ir = Arc::new(dive_ir::lower(&analysis)?);
    let config = dive_config::parse(cfg).into_config().ok_or("config")?;
    Ok(Session::new(
        dive_model::Recipe::new(ir, config, dive_eval::Options::dive(), false),
        None,
    ))
}

#[test]
fn an_unstorable_successor_cannot_support_any_ending() -> TestResult {
    let mut failures = Vec::new();
    for (cfg, ending, properties) in [
        (
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            Ending::Invariant("Inv".into()),
            &[][..],
        ),
        ("INIT Init\nNEXT Next\n", Ending::Deadlock, &[][..]),
        (
            "SPECIFICATION Spec\nPROPERTY Live\n",
            Ending::Lasso { back_to: 1 },
            &["Live"][..],
        ),
        (
            "SPECIFICATION Spec\nPROPERTY Live\n",
            Ending::Stuttering,
            &["Live"][..],
        ),
    ] {
        let result = validation(
            SPEC,
            cfg,
            vec![
                json!({"v": 0, "w": 0}),
                json!({"v": {"record": {"a": {"set": [1, true]}}}, "w": 1}),
            ],
            ending.clone(),
            properties,
        )?;
        if !matches!(result, Validation::Invalid(ref failure) if failure.check == Check::Next && failure.state == 1 && failure.detail.contains("unspecified-value"))
        {
            failures.push((ending, result));
        }
    }
    assert!(failures.is_empty(), "{failures:?}");
    Ok(())
}

#[test]
fn an_unstorable_initial_state_cannot_support_an_invariant_ending() -> TestResult {
    let source = SPEC
        .replace("Init == v = 0", "Init == v = [a |-> {1, TRUE}]")
        .replace("Inv == w = 0", "Inv == w = 1");
    let result = validation(
        &source,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        vec![json!({"v": {"record": {"a": {"set": [1, true]}}}, "w": 0})],
        Ending::Invariant("Inv".into()),
        &[],
    )?;
    assert!(
        matches!(result, Validation::Invalid(ref failure) if failure.check == Check::Init && failure.state == 0 && failure.detail.contains("unspecified-value")),
        "{result:?}"
    );
    Ok(())
}

#[test]
fn a_storable_set_with_members_of_different_kinds_validates() -> TestResult {
    let source = SPEC.replace("{1, TRUE}", "{1, {1}}");
    assert_eq!(
        validation(
            &source,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            vec![
                json!({"v": 0, "w": 0}),
                json!({"v": {"record": {"a": {"set": [1, {"set": [1]}]}}}, "w": 1})
            ],
            Ending::Invariant("Inv".into()),
            &[],
        )?,
        Validation::Valid
    );
    Ok(())
}

#[test]
fn sampled_deadlock_reports_generation_failure_after_emission() -> TestResult {
    // A constraint selects the sampled successor replay instead of ENABLED.
    let source = SPEC.replace("Inv == w = 0", "Inside == w \\in 0..1\nInv == w = 0");
    let session = session(&source, "INIT Init\nNEXT Next\nCONSTRAINT Inside\n")?;
    let doc = TraceDoc::behavior(vec![json!({"v": 0, "w": 0})])?.with_ending(Ending::Deadlock);
    let result = session.read_sampled_deadlock(&doc, None)?.0.validation;
    assert!(
        matches!(result, Validation::Invalid(ref failure) if failure.check == Check::Ending && failure.detail.contains("unspecified-value")),
        "{result:?}"
    );
    Ok(())
}
