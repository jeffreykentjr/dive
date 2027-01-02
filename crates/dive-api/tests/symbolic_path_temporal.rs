//! Temporal properties within the path bound of `symbolic-path` (#1973),
//! against the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};
use std::time::Duration;

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Outcome, PathReceipt, Row, Strategy,
};

const GOLDENS: &str = "conformance/golden/tlc-2026.10.06.014338";

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

/// `model/config` of `corpus`, checked to `bound`.
fn request(corpus: &str, model: &str, config: &str, bound: u32) -> CheckRequest {
    let directory = repository(&format!(
        "conformance/corpus/{corpus}/specifications/{model}"
    ));
    CheckRequest::new(
        directory.join(format!("{model}.tla")),
        directory.join(format!("{config}.cfg")),
        Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
    )
}

fn golden(corpus: &str, model: &str, config: &str) -> serde_json::Value {
    let path = repository(&format!(
        "{GOLDENS}/{corpus}/specifications/{model}/{config}.cfg.json"
    ));
    let mut golden: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    golden["result"].take()
}

/// The last row and the exit code of the command line.
fn check(request: &CheckRequest) -> (Row, u64) {
    let mut rows: Vec<Row> = Vec::new();
    let mut exit = ExitStatus::default();
    let outcome = symbolic::check(request, &mut |row| {
        exit.observe(row);
        rows.push(row.clone());
    })
    .unwrap();
    let row = rows.pop().expect("a row");
    let Outcome::Done(status) = outcome else {
        panic!("{outcome:?} {row:?}");
    };
    (row, u64::from(exit.code(status, ExitConvention::Tlc)))
}

fn text<'a>(row: &'a Row, field: &str) -> &'a str {
    row.get(field).and_then(Json::as_str).unwrap_or_default()
}

/// Whether `row` says that no behavior within `bound` violates a property,
/// and nothing more.
fn bounded(row: &Row, bound: u32) -> bool {
    matches!(
        text(row, "verdict"),
        "bounded-safe" | "executions-too-short"
    ) && row.get("model_proved") == Some(&Json::from(false))
        && row.get("temporal_properties").is_none()
        && row
            .get("temporal_bound")
            .and_then(|claim| claim.get("path_bound"))
            == Some(&Json::from(u64::from(bound)))
        && row
            .get("temporal_bound")
            .and_then(|claim| claim.get("scope"))
            == Some(&Json::from("states-within-bound"))
}

/// Each form that holds has a twin that fails. Every state of these models is
/// within the bound, so the bounded answer is TLC's.
#[test]
fn each_form_agrees_with_tlc_once_the_bound_covers_the_model() {
    let mut cases: Vec<(&str, String, String)> = Vec::new();
    for model in [
        "Eventually",
        "LeadsTo",
        "Recurs",
        "Settles",
        "EachFair",
        "Enabled",
        "Limited",
        "Implies",
        "Refines",
        "Prefix",
    ] {
        for config in ["Holds", "Broken"] {
            cases.push(("symbolic-path-temporal", model.into(), config.into()));
        }
    }
    for config in ["Holds", "Broken", "Subscript"] {
        cases.push(("symbolic-path-temporal", "Ticks".into(), config.into()));
    }
    for config in ["StepHolds", "StepBroken"] {
        cases.push(("symbolic-path-temporal", "Limited".into(), config.into()));
    }
    for model in [
        "WeakGate",
        "StrongGate",
        "FairProcs",
        "UnfairProcs",
        "LassoPrefix",
        "ConstrainedLasso",
        "PartialAction",
        "PartialActionBad",
        "InferredBeyondStrong",
        "InferredBeyondWeak",
        "InferredBeyondRefinement",
    ] {
        cases.push(("symbolic-temporal", model.into(), model.into()));
    }
    for (corpus, model, config) in cases {
        let expected = golden(corpus, &model, &config);
        let (row, code) = check(&request(corpus, &model, &config, 8));
        assert_eq!(
            Some(code),
            expected["exit_code"].as_u64(),
            "{model}/{config}: {row:?}"
        );
        if code == 0 {
            assert!(bounded(&row, 8), "{model}/{config}: {row:?}");
            continue;
        }
        assert_eq!(text(&row, "verdict"), "liveness-violation", "{row:?}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::from(true)),
            "{model}/{config}: {row:?}"
        );
    }
}

/// An infinite model at a bound, against TLC on the states within it. The
/// first cycle needs three steps, and a behavior that must leave the bound to
/// stay fair is not one that stops there.
#[test]
fn a_bound_answers_what_tlc_answers_over_the_same_states() {
    for (config, limited, bound) in [
        ("Open", "Upto2", 2),
        ("Open", "Upto3", 3),
        ("Open", "Upto5", 5),
        ("LooseOpen", "LooseUpto2", 2),
    ] {
        let expected = golden("symbolic-path-temporal", "Within", limited);
        let (row, code) = check(&request("symbolic-path-temporal", "Within", config, bound));
        assert_eq!(
            Some(code),
            expected["exit_code"].as_u64(),
            "{config} {bound}: {row:?}"
        );
        assert_eq!(code == 0, bounded(&row, bound), "{config} {bound}: {row:?}");
    }
}

/// Fairness of steps at the bound and beyond it. An edge dropped there must
/// neither make a behavior fair that is not, nor hide one that is.
#[test]
fn fairness_at_and_beyond_the_bound_is_the_models() {
    for (config, bound, code) in [
        // Enabled only at depth 3, leaving the bound.
        ("JumpWeak", 3, 13),
        ("JumpStrong", 3, 0),
        // Enabled only beyond depth 3, then at depth 4.
        ("DropStrong", 3, 13),
        ("DropStrong", 4, 13),
        ("Both", 3, 0),
        ("Both", 4, 0),
        ("DropWeak", 3, 0),
        ("DropWeak", 4, 13),
        // Stuttering at depth 3, without and with a fair way out.
        ("Stop", 3, 13),
        ("Go", 3, 0),
    ] {
        let expected = golden(
            "symbolic-path-temporal",
            "Edge",
            &format!("{config}{bound}"),
        );
        assert_eq!(
            expected["exit_code"].as_u64(),
            Some(code),
            "{config}{bound}"
        );
        let (row, found) = check(&request("symbolic-path-temporal", "Edge", config, bound));
        assert_eq!(found, code, "{config} {bound}: {row:?}");
        assert_eq!(code == 0, bounded(&row, bound), "{config} {bound}: {row:?}");
    }
}

/// The exhaustive search reads a step in a property the same way.
#[test]
fn the_exhaustive_search_checks_steps_in_properties() {
    for config in ["Holds", "Broken", "Subscript"] {
        let expected = golden("symbolic-path-temporal", "Ticks", config);
        let mut request = request("symbolic-path-temporal", "Ticks", config, 0);
        request.strategy = Strategy::Symbolic;
        let (row, code) = check(&request);
        assert_eq!(
            Some(code),
            expected["exit_code"].as_u64(),
            "{config}: {row:?}"
        );
        assert_eq!(
            Some(text(&row, "verdict")),
            expected["verdict"].as_str(),
            "{config}: {row:?}"
        );
    }
}

/// A property undefined in a reached state is TLC's error and a refusal here,
/// never an answer or an internal error.
#[test]
fn a_property_undefined_in_a_reached_state_is_refused() {
    for (corpus, model, config) in [
        ("symbolic-path-temporal", "Undefined", "Fault"),
        ("symbolic-temporal", "PartialAtom", "PartialAtom"),
    ] {
        assert_ne!(golden(corpus, model, config)["exit_code"].as_u64(), Some(0));
        let (row, code) = check(&request(corpus, model, config, 4));
        assert_eq!(code, 3, "{row:?}");
        assert_eq!(text(&row, "verdict"), "unsupported", "{row:?}");
    }
}

/// `<>(1 \div x = 1)` has no value on `x = 0`, where `Next` fails too. The
/// harness accepts exit 13 for this model, since a path search whose bound
/// ends earlier reports the behavior that stays at `x = 3` (D-076). A search
/// that reaches `x = 0` gives TLC's error.
#[test]
fn a_search_that_reaches_the_error_of_next_reports_it() {
    let model = "LaterTableauNextError";
    for strategy in [None, Some(Strategy::Symbolic), Some(Strategy::compiled(1))] {
        let mut request = request("next-error-temporal", model, model, 5);
        if let Some(strategy) = strategy {
            request.strategy = strategy;
        }
        let (row, exit) = check(&request);
        assert_eq!(exit, 255, "{row:?}");
        assert_eq!(text(&row, "verdict"), "evaluation-error", "{row:?}");
    }
}

/// k-induction proves the safety obligations. The temporal property was only
/// checked within the bound, so the model is not proved.
#[test]
fn induction_does_not_prove_a_temporal_property() {
    let mut request = request("symbolic-path-temporal", "Eventually", "Holds", 4);
    request.strategy = Strategy::symbolic_path(vec![4], Some(1), PathReceipt::default());
    let (row, code) = check(&request);
    assert_eq!(
        (code, text(&row, "verdict")),
        (0, "inductive-safety"),
        "{row:?}"
    );
    assert_eq!(row.get("model_proved"), Some(&Json::from(false)), "{row:?}");
    assert!(row.get("temporal_bound").is_some(), "{row:?}");
}

/// Sampled and enumerated paths are finite: neither answers a temporal
/// property, and neither may drop it.
#[test]
fn sampling_and_enumeration_refuse_temporal_properties() {
    let base = request("symbolic-path-temporal", "Eventually", "Broken", 4);
    let mut sampled = base.clone();
    sampled.simulation_seed = Some(1);
    let mut enumerated = base;
    enumerated.max_error = Some(2);
    for request in [sampled, enumerated] {
        let (row, code) = check(&request);
        assert_eq!(code, 3, "{row:?}");
        assert!(text(&row, "reason").contains("temporal"), "{row:?}");
    }
}

/// The receipt of a temporal answer rechecks, and one that claims another
/// answer does not.
#[test]
fn a_receipt_records_the_temporal_answer() {
    let directory = std::env::temp_dir().join(format!("dive-path-live-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let file = directory.join("receipt.json");
    let mut request = request("symbolic-path-temporal", "Eventually", "Holds", 4);
    let with =
        |write, verify| Strategy::symbolic_path(vec![4], None, PathReceipt::new(write, verify));
    request.strategy = with(Some(file.clone()), None);
    assert_eq!(check(&request).1, 0);
    request.strategy = with(None, Some(file.clone()));
    let (row, code) = check(&request);
    assert_eq!(code, 0, "{row:?}");
    assert_eq!(row.get("receipt_rechecked"), Some(&Json::from(true)));
    let written = std::fs::read_to_string(&file).unwrap();
    assert!(written.contains("temporal_bound"), "{written}");
    std::fs::write(&file, written.replace("\"Reaches\"", "\"Other\"")).unwrap();
    let (row, code) = check(&request);
    assert_eq!(code, 3, "{row:?}");
    std::fs::remove_dir_all(directory).unwrap();
}

/// A limit stops the check without an answer.
#[test]
fn a_time_limit_stops_the_temporal_search() {
    let mut request = request("symbolic-path-temporal", "Within", "Open", 4000);
    request.budget.time_limit = Some(Duration::from_millis(200));
    let (row, code) = check(&request);
    assert_eq!(code, 5, "{row:?}");
    assert!(row.get("temporal_bound").is_none(), "{row:?}");
}

/// The path bound and the temporal answer of each completed bound.
fn answers(row: &Row) -> Vec<(u64, String)> {
    let Some(Json::Array(bounds)) = row.get("completed_bounds") else {
        panic!("{row:?}");
    };
    bounds
        .iter()
        .map(|bound| {
            let depth = bound.get("path_bound").and_then(Json::as_int).unwrap();
            let answer = bound.get("temporal_violation").and_then(Json::as_str);
            (
                depth.to_string().parse().unwrap(),
                answer.unwrap().to_owned(),
            )
        })
        .collect()
}

fn listed(answers: &[(u64, &str)]) -> Vec<(u64, String)> {
    answers
        .iter()
        .map(|&(bound, answer)| (bound, answer.to_owned()))
        .collect()
}

/// `text` as a module `Turn` with `config`, checked at `bounds`.
fn written(name: &str, text: &str, config: &str, bounds: &[u32]) -> (PathBuf, CheckRequest) {
    let directory = std::env::temp_dir().join(format!("dive-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, cfg) = (directory.join("Turn.tla"), directory.join("Turn.cfg"));
    std::fs::write(&module, text).unwrap();
    std::fs::write(&cfg, config).unwrap();
    let strategy = Strategy::symbolic_path(bounds.to_vec(), None, PathReceipt::default());
    (directory, CheckRequest::new(module, cfg, strategy))
}

/// The first cycle needs the states up to 3 (`Upto2` and `Upto3` are TLC's
/// answers), so 3 is the bound that reports it, whatever else is asked.
#[test]
fn the_smallest_bound_with_a_violation_reports_it() {
    let mut request = request("symbolic-path-temporal", "Within", "Open", 0);
    request.strategy = Strategy::symbolic_path(vec![9, 2, 3, 5], None, PathReceipt::default());
    let (row, code) = check(&request);
    assert_eq!(code, 13, "{row:?}");
    assert_eq!(answers(&row), listed(&[(2, "unsat"), (3, "sat")]));
}

/// A bound can wait for a later search. Each still gives the
/// answer of a check at that bound alone, whatever ends the check.
#[test]
fn a_bound_answers_the_same_with_and_without_others() {
    let config = "SPECIFICATION Loop\nINVARIANT Type\nPROPERTY Grows\nCHECK_DEADLOCK FALSE\n";
    let unsafe_config = config.replace("Type", "Type Far");
    let undefined_config = config.replace("Type", "Type Read");
    let seen_config = config.replace("Grows", "Seen");
    let far = TURN
        .replace(
            "====",
            "Far == x < 9\nRead == x = 9 => <<1, 2>>[x] = 1\nSeen == <>(x = 9 /\\ <<1, 2>>[x] = 1)\n====",
        )
        .replace("x = 3", "x = 6");
    // The first cycle needs the states up to 6.
    for (config, bounds, expected) in [
        (
            config,
            &[4, 5, 6, 7, 12][..],
            &[(4, "unsat"), (5, "unsat"), (6, "sat")][..],
        ),
        (
            config,
            &[4, 5, 7],
            &[(4, "unsat"), (5, "unsat"), (7, "sat")],
        ),
        (
            config,
            &[3, 4, 5, 6, 7],
            &[(3, "unsat"), (4, "unsat"), (5, "unsat"), (6, "sat")],
        ),
        (config, &[4, 5], &[(4, "unsat"), (5, "unsat")]),
        (config, &[1, 9], &[(1, "unsat"), (9, "sat")]),
        // `Seen` is undefined at depth 9, which a smaller bound lacks.
        (
            &seen_config,
            &[4, 5, 6, 7, 12],
            &[(4, "unsat"), (5, "unsat"), (6, "sat")],
        ),
        (
            &seen_config,
            &[4, 5, 12],
            &[(4, "unsat"), (5, "unsat"), (12, "unchecked")],
        ),
        // Nothing asks for bound 7 before the unsafe state at depth 9.
        (
            &unsafe_config,
            &[4, 5, 7, 12],
            &[(4, "unsat"), (5, "unsat"), (7, "sat")],
        ),
        // Nor before the undefined read there.
        (
            &undefined_config,
            &[4, 5, 7, 12],
            &[(4, "unsat"), (5, "unsat"), (7, "sat")],
        ),
        (&unsafe_config, &[4, 5, 12], &[(4, "unsat"), (5, "unsat")]),
    ] {
        let (directory, request) = written("path-wait", &far, config, bounds);
        let (row, _) = check(&request);
        assert_eq!(answers(&row), listed(expected), "{bounds:?}: {row:?}");
        let verdict = match (expected.last(), bounds.last()) {
            (Some((_, "sat")), _) => "liveness-violation",
            (Some((_, "unchecked")), _) => "unsupported",
            (_, Some(12)) => "invariant-violation",
            _ => "bounded-safe",
        };
        assert_eq!(text(&row, "verdict"), verdict, "{bounds:?}: {row:?}");
        std::fs::remove_dir_all(directory).unwrap();
    }
}

/// A finite prefix of any of several properties ends the check, also of one
/// that no behavior satisfies and whichever comes first.
#[test]
fn one_refuted_property_among_several_ends_at_its_prefix() {
    let module = "---- MODULE Turn ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\\ [][Next]_x
Type == x \\in 0..3
Stays == [](x = 1 => [](x = 1))
Every == ~<>TRUE
Often == []<>(x = 1)
Never == <>(x = 3)
====
";
    for (names, named, depth) in [
        ("Often Stays", "Stays", 2_u64),
        ("Never Stays", "Stays", 2),
        ("Stays Never", "Stays", 2),
        ("Never Every", "Every", 0),
        ("Stays Every", "Every", 0),
    ] {
        let config = format!("SPECIFICATION Spec\nINVARIANT Type\nPROPERTY {names}\n");
        let (directory, request) = written("path-several", module, &config, &[8]);
        let (row, code) = check(&request);
        assert_eq!(code, 12, "{names}: {row:?}");
        let name = row.get("ending").and_then(|ending| ending.get("name"));
        assert_eq!(name.and_then(Json::as_str), Some(named), "{row:?}");
        assert_eq!(row.get("path_depth"), Some(&Json::from(depth)), "{row:?}");
        std::fs::remove_dir_all(directory).unwrap();
    }
}

/// Bounds past the last new state ask the same question again.
#[test]
fn every_bound_without_a_violation_is_answered() {
    let mut request = request("symbolic-path-temporal", "Eventually", "Holds", 0);
    request.strategy = Strategy::symbolic_path(vec![1, 4, 8, 9], None, PathReceipt::default());
    let (row, code) = check(&request);
    assert_eq!(code, 0, "{row:?}");
    assert!(bounded(&row, 9), "{row:?}");
    let expected = [1, 4, 8, 9].map(|bound| (bound, "unsat"));
    assert_eq!(answers(&row), listed(&expected));
}

const TURN: &str = "---- MODULE Turn ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Up == x < 12 /\\ x' = x + 1
Back == x = 3 /\\ x' = 1
Loop == Init /\\ [][Up \\/ Back]_x /\\ WF_x(Up \\/ Back)
Step == x' = (x + 1) % 12
Ring == Init /\\ [][Step]_x /\\ WF_x(Step)
Type == x \\in 0..12
Low == x < 6
Grows == <>(x = 9)
====
";

/// A single bound reports the deeper safety violation, as TLC does. A smaller
/// bound that has a temporal one ends the check there.
#[test]
fn an_earlier_bound_comes_before_a_deeper_safety_violation() {
    let config = "SPECIFICATION Loop\nINVARIANTS Type Low\nPROPERTY Grows\nCHECK_DEADLOCK FALSE\n";
    for (bounds, verdict, code) in [
        (&[8][..], "invariant-violation", 12),
        (&[2, 8], "invariant-violation", 12),
        (&[3, 8], "liveness-violation", 13),
    ] {
        let (directory, request) = written("path-turn", TURN, config, bounds);
        let (row, found) = check(&request);
        assert_eq!((text(&row, "verdict"), found), (verdict, code), "{row:?}");
        std::fs::remove_dir_all(directory).unwrap();
    }
}

const WHEEL: &str = "---- MODULE Turn ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Up == [][x' > x]_x
Near == [][x' > x - 4]_x
Seven == <>(x = 7)
Small == []<>(x < 2)
====
";

/// The loop that violates `Seven` closes with the step from 3 to 0, which no
/// path of length 3 takes. Where that step breaks an action property, this is
/// the violation, as for TLC (#3120).
#[test]
fn the_closing_step_of_a_loop_can_break_an_action_property() {
    for (properties, bounds, verdict, depth) in [
        ("Up Seven", &[3][..], "action-property-violation", Some("4")),
        ("Seven Up", &[3], "action-property-violation", Some("4")),
        (
            "Up Seven",
            &[1, 3, 8],
            "action-property-violation",
            Some("4"),
        ),
        ("Up Seven", &[4], "action-property-violation", Some("4")),
        ("Near Seven", &[3], "liveness-violation", None),
        ("Seven", &[3], "liveness-violation", None),
    ] {
        let config = format!("SPECIFICATION Spec\nPROPERTIES {properties}\n");
        let (directory, request) = written("path-wheel", WHEEL, &config, bounds);
        let (row, code) = check(&request);
        assert_eq!(
            (text(&row, "verdict"), code),
            (verdict, 13),
            "{properties} {bounds:?}: {row:?}"
        );
        let found = row.get("path_depth").and_then(Json::as_int);
        assert_eq!(found.map(ToString::to_string).as_deref(), depth, "{row:?}");
        std::fs::remove_dir_all(directory).unwrap();
    }
    for (properties, bound) in [("Near Small", 3), ("Up Small", 2), ("Up Seven", 2)] {
        let config = format!("SPECIFICATION Spec\nPROPERTIES {properties}\n");
        let (directory, request) = written("path-wheel", WHEEL, &config, &[bound]);
        let (row, code) = check(&request);
        assert_eq!(code, 0, "{row:?}");
        assert!(bounded(&row, bound), "{properties}: {row:?}");
        std::fs::remove_dir_all(directory).unwrap();
    }
}

/// The temporal claim of each combination of bounds and induction length is
/// exactly as deep as its search. Of two models that differ in where the cycle
/// closes, the one with a cycle that needs the claimed depth is a violation,
/// and the one that needs one step more is not.
#[test]
fn the_claimed_depth_is_the_searched_depth() {
    let config = "SPECIFICATION Loop\nINVARIANT Type\nPROPERTY Grows\nCHECK_DEADLOCK FALSE\n";
    let limited = format!("{config}CONSTRAINT Con\n");
    for (bounds, length) in [
        (&[3][..], None),
        (&[3], Some(2)),
        (&[3], Some(3)),
        (&[3], Some(4)),
        (&[3], Some(7)),
        (&[2, 3], None),
        (&[2, 3], Some(1)),
        (&[2, 3], Some(7)),
        (&[2, 6], Some(4)),
        (&[2, 6], Some(6)),
        (&[1, 2, 3, 6], Some(7)),
        (&[0], Some(5)),
    ] {
        let last = bounds.iter().copied().max().unwrap();
        let depth = last.max(length.unwrap_or(0));
        // `Con` cuts the cycle, and with it the layers, before the bound.
        for (cycle, config, violated) in [
            (depth, config, true),
            (depth + 1, config, false),
            (depth, &limited, false),
        ] {
            let module = TURN
                .replace("x = 3", &format!("x = {cycle}"))
                .replace("====\n", &format!("Con == x < {cycle}\n====\n"));
            let (directory, mut request) = written("path-claim", &module, config, bounds);
            request.strategy =
                Strategy::symbolic_path(bounds.to_vec(), length, PathReceipt::default());
            let (row, code) = check(&request);
            let at = format!("{bounds:?} {length:?} cycle {cycle}: {row:?}");
            let claim = row.get("temporal_bound").and_then(|b| b.get("path_bound"));
            let answered: Vec<_> = bounds
                .iter()
                .map(|&bound| {
                    let found = violated && bound == cycle;
                    (u64::from(bound), if found { "sat" } else { "unsat" })
                })
                .collect();
            assert_eq!(answers(&row), listed(&answered), "{at}");
            if violated {
                assert_eq!(
                    (code, text(&row, "verdict")),
                    (13, "liveness-violation"),
                    "{at}"
                );
                assert_eq!(row.get("trace_validated"), Some(&Json::from(true)), "{at}");
                assert_eq!(claim, None, "{at}");
            } else {
                assert_eq!(code, 0, "{at}");
                assert_eq!(claim, Some(&Json::from(u64::from(depth))), "{at}");
            }
            std::fs::remove_dir_all(directory).unwrap();
        }
    }
}

/// The induction step takes the layers beyond the largest bound. A cycle
/// there is a violation, though each requested bound has none.
#[test]
fn a_violation_in_the_layers_of_the_induction_step_is_found() {
    let config = "SPECIFICATION Loop\nINVARIANT Type\nPROPERTY Grows\nCHECK_DEADLOCK FALSE\n";
    let deadlock = config.replace("CHECK_DEADLOCK FALSE\n", "");
    let turn = TURN.replace("x = 3", "x = 6");
    for (config, bounds, length, verdict, code) in [
        (config, &[3][..], 8, "liveness-violation", 13),
        (config, &[2, 3], 8, "liveness-violation", 13),
        (config, &[3], 5, "inductive-safety", 0),
        // Beyond the bounds, a deadlock or an unsafe state comes first.
        (&deadlock, &[3], 12, "deadlock", 11),
    ] {
        let (directory, mut request) = written("path-step", &turn, config, bounds);
        request.strategy =
            Strategy::symbolic_path(bounds.to_vec(), Some(length), PathReceipt::default());
        let (row, found) = check(&request);
        assert_eq!((text(&row, "verdict"), found), (verdict, code), "{row:?}");
        let expected: Vec<_> = bounds.iter().map(|&b| (u64::from(b), "unsat")).collect();
        assert_eq!(answers(&row), listed(&expected), "{row:?}");
        assert_eq!(row.get("temporal_bound").is_some(), code == 0, "{row:?}");
        std::fs::remove_dir_all(directory).unwrap();
    }
}

/// A stop between the largest bound and the induction length makes no claim
/// beyond the bounds that were answered.
#[test]
fn a_stop_before_the_induction_step_claims_the_bounds_only() {
    let config = "SPECIFICATION Ring\nINVARIANT Type\nPROPERTY Grows\nCHECK_DEADLOCK FALSE\n";
    let (directory, mut request) = written("path-stop-step", TURN, config, &[1, 5]);
    request.strategy =
        Strategy::symbolic_path(vec![1, 5], Some(4_000_000_000), PathReceipt::default());
    request.budget.time_limit = Some(Duration::from_secs(1));
    let (row, code) = check(&request);
    assert_eq!(code, 5, "{row:?}");
    assert_eq!(answers(&row), listed(&[(1, "unsat"), (5, "unsat")]));
    assert!(row.get("temporal_bound").is_none(), "{row:?}");
    std::fs::remove_dir_all(directory).unwrap();
}

/// A stop keeps the temporal answers of the bounds before it.
#[test]
fn a_stop_keeps_the_answered_bounds() {
    let config = "SPECIFICATION Ring\nINVARIANT Type\nPROPERTY Grows\nCHECK_DEADLOCK FALSE\n";
    let (directory, mut request) = written("path-stop", TURN, config, &[1, 5, 4_000_000_000]);
    request.budget.time_limit = Some(Duration::from_secs(1));
    let (row, code) = check(&request);
    assert_eq!(code, 5, "{row:?}");
    assert_eq!(
        answers(&row),
        listed(&[(1, "unsat"), (5, "unsat")]),
        "{row:?}"
    );
    assert!(row.get("temporal_bound").is_none(), "{row:?}");
    std::fs::remove_dir_all(directory).unwrap();
}

/// With a property, `SYMMETRY` is not applied: TLC without it is the judge.
/// Its reduced run misses three violations and reports one that does not
/// exist. The trace keeps the names of the
/// processes, so it replays against the model without `SYMMETRY` too.
#[test]
fn symmetry_does_not_hide_a_violation_of_a_property() {
    let corpus = "symbolic-path-symmetry";
    for (config, code) in [("Missed", 13), ("Fair", 0), ("Step", 13), ("Unsafe", 12)] {
        let expected = golden(corpus, "Token", config);
        assert_eq!(expected["exit_code"].as_u64(), Some(code), "{config}");
        let plain = request(corpus, "Token", config, 4);
        let reduced = request(corpus, "Token", &format!("{config}Reduced"), 4);
        assert_eq!(check(&plain).1, code, "{config}");
        for compat_tlc in [false, true] {
            let mut reduced = reduced.clone();
            reduced.compat_tlc = compat_tlc;
            let (row, found) = check(&reduced);
            assert_eq!(found, code, "{config}: {row:?}");
            let named = Json::Array(vec![Json::from("SYMMETRY")]);
            assert_eq!(row.get("not_applied"), Some(&named), "{config}: {row:?}");
            if code == 0 {
                assert!(bounded(&row, 4), "{row:?}");
                continue;
            }
            assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
            symbolic::validate_trace(
                &plain.revisions[0],
                row.get("trace").unwrap(),
                symbolic::Replay::Default,
            )
            .unwrap_or_else(|error| panic!("{config}: {error} {row:?}"));
        }
    }
    for (config, code) in [("Missed", 0), ("Fair", 13), ("Step", 0), ("Unsafe", 0)] {
        let folded = golden(corpus, "Token", &format!("{config}Reduced"));
        assert_eq!(folded["exit_code"].as_u64(), Some(code), "{config}");
    }
}
