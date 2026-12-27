//! A claimed deadlock is decided by the rules for comparisons TLA+ leaves
//! open (ADR 0172, D-062): a step is absent when no reading admits one.
use dive_eval::Options;
use dive_model::{BindOptions, Recipe};
use dive_trace::{Ending, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// The validator's answer to the claim that `x = 0` has no `next` step.
fn deadlock(next: &str, options: Options) -> Result<Validation, Box<dyn std::error::Error>> {
    let text = format!(
        "---- MODULE Open ----\nEXTENDS Integers\nVARIABLE x\nDo(P) == P\nBoth(P, Q) == P /\\ Q\nInit == x = 0\nNext == {next}\n====\n"
    );
    let analysis = dive_sema::analyze_source("Open.tla", &text, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{next}: {analysis:?}");
    let ir = Arc::new(dive_ir::lower(&analysis)?);
    let config = dive_config::parse("INIT Init\nNEXT Next\n")
        .into_config()
        .ok_or("config")?;
    dive_model::bind(
        ir.clone(),
        &config,
        &BindOptions {
            eval: options,
            ..BindOptions::tlc()
        },
    )?;
    let session = Session::new(Recipe::new(ir, config, options, false), None);
    let doc = TraceDoc::behavior(vec![json!({"x": 0})])?.with_ending(Ending::Deadlock);
    Ok(session.try_read(&doc)?.0.validation)
}

#[test]
fn no_reading_has_a_step() -> TestResult {
    for next in [
        "x = \"a\" /\\ x > 0 /\\ x' = x",
        "x > 0 /\\ x = \"a\" /\\ x' = x",
        "(x = \"a\" /\\ x > 1) \\/ (x > 0 /\\ x' = x + 1)",
        "\\E y \\in {\"a\"} : x = y /\\ x > 0 /\\ x' = y",
        "\\E y \\in 1..100 : y = \"a\" /\\ x > 0 /\\ x' = y",
        "~(x # \"a\") /\\ x > 0 /\\ x' = x",
        "(IF x = \"a\" THEN x > 0 ELSE x > 1) /\\ x' = x",
        "x = \"a\" /\\ x # \"a\" /\\ x' = x",
        "x' = x /\\ x = \"a\" /\\ x' > 0",
        "Do(x' = x \\/ (x > 0 /\\ x' = 1)) /\\ (\\E w \\in {0, \"a\"} : w = x /\\ x > 0)",
        "Both(x' = x, x = \"a\") /\\ x > 0",
    ] {
        assert_eq!(
            deadlock(next, Options::dive())?,
            Validation::Valid,
            "{next}"
        );
    }
    Ok(())
}

#[test]
fn a_step_in_every_reading_refutes_the_claim() -> TestResult {
    for next in [
        "(x = \"a\" \\/ x = 0) /\\ x' = x",
        "(x = \"a\" /\\ x' = x) \\/ x' = x + 1",
        "(IF x = \"a\" THEN x = 0 ELSE x < 1) /\\ x' = x",
        "(x = \"a\" \\/ x # \"a\") /\\ x' = x",
        "Do(x' = x \\/ (x > 0 /\\ x' = 1)) /\\ (x = \"a\" \\/ x = 0)",
        "\\E y \\in {\"a\", 0} : (x = y \\/ x < 1) /\\ x' = 1",
    ] {
        let found = deadlock(next, Options::dive())?;
        assert!(
            matches!(&found, Validation::Invalid(failure) if failure.detail.contains("has a successor")),
            "{next}: {found:?}"
        );
    }
    Ok(())
}

#[test]
fn a_step_that_depends_on_the_reading_stays_undecided() -> TestResult {
    for next in [
        "x = \"a\" /\\ x' = x",
        "(x = \"a\" \\/ x > 0) /\\ x' = x",
        "(IF x = \"a\" THEN x > 0 ELSE x < 1) /\\ x' = x",
    ] {
        let found = deadlock(next, Options::dive())?;
        assert!(
            matches!(&found, Validation::Unsupported(_)),
            "{next}: {found:?}"
        );
    }
    // TLC's comparisons stop at the first conjunct whatever follows.
    let found = deadlock("x = \"a\" /\\ x > 0 /\\ x' = x", Options::tlc())?;
    assert!(!matches!(found, Validation::Valid), "{found:?}");
    Ok(())
}
