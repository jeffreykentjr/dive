//! A temporal property that a sampled trace violates is reported when another
//! one cannot be evaluated on that trace, in both orders of the configuration.

use std::fmt::Write as _;

use dive_api::{SimulateRequest, simulate_file};
use serde_json::Value;

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

const NEXT: &str = "n < 3 /\\ n' = n + 1";
/// A part without a value, and a property that needs it.
const NEEDED: &str = "(n = 2) ~> ([f |-> n].g = 1)";

/// The report on `properties` of a run from `n = 0`, the same with four
/// workers.
fn run(name: &str, spec: &str, properties: &[(&str, &str)], compat: bool) -> Result<Value> {
    run_within(None, name, spec, properties, compat)
}

/// [`run`] with `budget` work units for the check of a trace.
fn run_within(
    budget: Option<u64>,
    name: &str,
    spec: &str,
    properties: &[(&str, &str)],
    compat: bool,
) -> Result<Value> {
    let directory =
        std::env::temp_dir().join(format!("dive-sim-beside-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&directory)?;
    let file = directory.join("M.tla");
    let mut module = format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\nNext == {NEXT}\nSpec == {spec}\n"
    );
    let mut config = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n".to_owned();
    for (property, formula) in properties {
        writeln!(module, "{property} == {formula}")?;
        writeln!(config, "PROPERTY {property}")?;
    }
    std::fs::write(&file, module + "====\n")?;
    std::fs::write(file.with_extension("cfg"), config)?;
    let report = |workers| -> Result<Value> {
        let mut request = SimulateRequest::default();
        request.file.clone_from(&file);
        request.seed = Some(1);
        request.traces = 5;
        request.depth = Some(20);
        request.compat_tlc = compat;
        request.liveness_budget = budget;
        request.workers = Some(workers);
        Ok(simulate_file(&request)?.to_json())
    };
    let (one, four) = (report(1)?, report(4)?);
    std::fs::remove_dir_all(&directory)?;
    for key in [
        "result",
        "message",
        "observed_violation",
        "traces",
        "notes",
        "unevaluated_properties",
    ] {
        assert_eq!(one[key], four[key], "{name}: {key} with four workers");
    }
    Ok(one)
}

const FAIR: &str = "Init /\\ [][Next]_n /\\ WF_n(Next)";

/// The trace that decided `report`, which the validator confirmed.
fn confirmed(report: &Value) -> Result<&Value> {
    assert_eq!(report["result"], "violation", "{report}");
    assert_eq!(report["violation_validated"], true, "{report}");
    let number = report["observed_violation"]["trace"]
        .as_u64()
        .ok_or("no trace")?;
    let trace = &report["traces"][usize::try_from(number)?];
    assert_eq!(trace["validation"]["result"], "valid", "{report}");
    Ok(&trace["document"])
}

fn notes(report: &Value) -> Vec<&str> {
    let notes = report["notes"].as_array().into_iter().flatten();
    notes.filter_map(Value::as_str).collect()
}

#[test]
fn a_violation_stands_beside_a_property_without_a_value() -> Result {
    for (i, violated) in ["<>(n = 7)", "[]<>(n = 2)"].into_iter().enumerate() {
        let (p, q) = (("P", violated), ("Q", NEEDED));
        for (order, properties) in [("pq", [p, q]), ("qp", [q, p])] {
            let report = run(&format!("both-{i}-{order}"), FAIR, &properties, false)?;
            let document = confirmed(&report)?;
            assert_eq!(document["properties"], serde_json::json!(["P"]), "{report}");
            assert_eq!(
                document["unevaluated"],
                serde_json::json!(["Q"]),
                "{report}"
            );
            let open = &report["unevaluated_properties"][0];
            assert_eq!(open["property"], "Q", "{report}");
            let place = open["cause"]["location"].as_str().ok_or("no location")?;
            assert!(place.starts_with("line "), "{place}");
            let notes = notes(&report);
            assert!(
                notes.iter().any(|note| note.starts_with(
                    "The temporal property Q cannot be evaluated on this behavior, at "
                ) && note.contains(place)),
                "{notes:?}"
            );
        }
    }
    Ok(())
}

/// The part is not needed anywhere, but has no value on the counterexample.
#[test]
fn a_violation_stands_beside_a_part_that_no_behavior_needs() -> Result {
    let q = ("Q", "(n = 9) ~> ([f |-> n].g = 1)");
    for (order, properties) in [
        ("pq", [("P", "<>(n = 7)"), q]),
        ("qp", [q, ("P", "<>(n = 7)")]),
    ] {
        let report = run(&format!("idle-{order}"), FAIR, &properties, false)?;
        let document = confirmed(&report)?;
        assert_eq!(document["properties"], serde_json::json!(["P"]), "{report}");
        assert_eq!(
            document["unevaluated"],
            serde_json::json!(["Q"]),
            "{report}"
        );
    }
    Ok(())
}

/// A finite counterexample says nothing about the other properties.
#[test]
fn a_bad_prefix_stands_beside_a_property_without_a_value() -> Result {
    // No trace has a fair behavior, so only the prefix refutes P.
    let spec = "Init /\\ [][Next]_n /\\ WF_n(Next) /\\ []<>(n = 0)";
    let (p, q) = (("P", "(n = 0) => [](n < 2)"), ("Q", "<>([f |-> n].g = 1)"));
    for (order, properties) in [("pq", [p, q]), ("qp", [q, p])] {
        let report = run(&format!("prefix-{order}"), spec, &properties, false)?;
        let document = confirmed(&report)?;
        assert_eq!(document["ending"]["kind"], "bad-prefix", "{report}");
        assert_eq!(document["unevaluated"], Value::Null, "{report}");
        assert_eq!(report["unevaluated_properties"][0]["property"], "Q");
        assert!(
            notes(&report).iter().any(|note| note
                .starts_with("The temporal property Q cannot be evaluated in some state or step")),
            "{report}"
        );
    }
    Ok(())
}

/// The counterexample gives Q a value, and another state of its trace does not.
#[test]
fn a_property_with_a_value_on_the_counterexample_is_not_listed_in_it() -> Result {
    let properties = [("Q", "[]<>(n = 2 => [f |-> n].g = 1)"), ("P", "~[](n = 0)")];
    let report = run("elsewhere", "Init /\\ [][Next]_n", &properties, false)?;
    let document = confirmed(&report)?;
    assert_eq!(document["properties"], serde_json::json!(["P"]), "{report}");
    assert_eq!(document["unevaluated"], Value::Null, "{report}");
    assert_eq!(report["unevaluated_properties"][0]["property"], "Q");
    Ok(())
}

/// The counterexample of P violates Q too, which has no value elsewhere.
#[test]
fn a_violated_property_keeps_a_note_on_its_error() -> Result {
    let properties = [("Q", "<>(1 \\div (n - 2) = 1)"), ("P", "~[](n = 0)")];
    let report = run("violated-too", "Init /\\ [][Next]_n", &properties, false)?;
    let document = confirmed(&report)?;
    assert_eq!(
        document["properties"],
        serde_json::json!(["Q", "P"]),
        "{report}"
    );
    assert_eq!(document["unevaluated"], Value::Null, "{report}");
    assert_eq!(report["unevaluated_properties"], Value::Null, "{report}");
    assert!(
        notes(&report).iter().any(|note| note.starts_with(
            "The temporal property Q is violated, and cannot be evaluated in some state or step, at line "
        )),
        "{report}"
    );
    Ok(())
}

/// A budget that ends the search after the error does not hide the error: the
/// result is that of Q alone with the same budget.
#[test]
fn a_budget_does_not_hide_the_error() -> Result {
    let q = ("Q", NEEDED);
    let mut results = std::collections::BTreeSet::new();
    for budget in 1..120 {
        let alone = run_within(Some(budget), &format!("q-{budget}"), FAIR, &[q], false)?;
        let both = [q, ("P", "<>(n = 3)")];
        let both = run_within(Some(budget), &format!("qp-{budget}"), FAIR, &both, false)?;
        assert_eq!(both["result"], alone["result"], "{budget}: {both}");
        results.insert(alone["result"].as_str().unwrap_or_default().to_owned());
    }
    assert_eq!(
        results.iter().map(String::as_str).collect::<Vec<_>>(),
        ["sampled", "unsupported"]
    );
    Ok(())
}

/// Every property that is false on the counterexample is named.
#[test]
fn the_other_properties_keep_their_answers() -> Result {
    let properties = [
        ("Q", NEEDED),
        ("P", "<>(n = 7)"),
        ("Good", "<>(n = 3)"),
        ("Bad", "<>(n = 8)"),
    ];
    let report = run("four", FAIR, &properties, false)?;
    let document = confirmed(&report)?;
    assert_eq!(
        document["properties"],
        serde_json::json!(["P", "Bad"]),
        "{report}"
    );
    assert_eq!(
        document["unevaluated"],
        serde_json::json!(["Q"]),
        "{report}"
    );
    Ok(())
}

/// The specification is fair to an action without a value in one state. The
/// action is not enabled in another state, so the behavior is fair whatever the
/// value is.
#[test]
fn a_violation_stands_where_fairness_does_not_depend_on_the_error() -> Result {
    let ring = "n' = (n + 1) % 3";
    let at_two = "(1 \\div (n - 2) = 1)";
    let same = format!("(LET Same(x) == x IN Same({at_two}))");
    for (name, next, part, violated) in [
        ("ring", ring, at_two, "<>[](n = 0)"),
        ("either", ring, at_two, "<>[](n = 0) \\/ []<>(n < 0)"),
        ("operator", ring, &same, "~[]<>(n = 1)"),
        (
            "flip",
            "n < 2 /\\ n' = 1 - n",
            "(1 \\div (n - 1) = 1)",
            "<>[](n = 0)",
        ),
    ] {
        let spec = format!("Init /\\ [][{next}]_n /\\ WF_n({part} /\\ {ring})");
        let report = run(name, &spec, &[("P", violated)], false)?;
        let document = confirmed(&report)?;
        assert_eq!(document["ending"]["kind"], "lasso", "{name}: {report}");
    }
    Ok(())
}

/// Without a violation the error ends the run, and so it does in TLC's
/// profile and when a fairness condition fails.
#[test]
fn the_error_ends_the_run_otherwise() -> Result {
    let q = ("Q", NEEDED);
    let (good, bad) = (("P", "<>(n = 3)"), ("P", "<>(n = 7)"));
    let broken = "Init /\\ [][Next]_n /\\ WF_n(Next /\\ [f |-> n].g = 1)";
    for (name, spec, properties, compat) in [
        ("alone", FAIR, vec![q], false),
        ("good-pq", FAIR, vec![good, q], false),
        ("good-qp", FAIR, vec![q, good], false),
        ("compat-pq", FAIR, vec![bad, q], true),
        ("compat-qp", FAIR, vec![q, bad], true),
        ("fairness", broken, vec![("P", "[]<>(n = 7)")], false),
        (
            "fairness-prefix",
            broken,
            vec![("P", "(n = 0) => [](n < 2)")],
            false,
        ),
    ] {
        let report = run(name, spec, &properties, compat)?;
        assert_eq!(report["result"], "unsupported", "{name}: {report}");
        let message = report["message"].as_str().ok_or("no message")?;
        assert!(
            message.contains("nonexistent field \"g\""),
            "{name}: {message}"
        );
        assert_eq!(report["unevaluated_properties"], Value::Null, "{name}");
    }
    Ok(())
}
