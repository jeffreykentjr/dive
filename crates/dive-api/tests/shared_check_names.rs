//! Several checks can have one name: two instances of one module, a root
//! invariant beside an instance's, or one property used twice. The search and
//! the validator then have to mean the same one.
#![allow(clippy::expect_used, clippy::panic, reason = "test assertions")]

use crate::core_final::{self, Files};

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{DfidRequest, SimulateRequest};
use dive_runtime::CheckOptions;
use serde_json::Value;

/// `x` and `z` stay 0 and `y` alternates, so only `J`'s checks fail.
const HEAD: &str = "---- MODULE M ----
EXTENDS Integers
VARIABLES x, y, z
---- MODULE Abs ----
EXTENDS Integers
VARIABLE f
Inv == f = 0
Box == []Inv
Whole == f = 0 /\\ [][f' = f]_f
Live == <>[](f = 0)
Div == 1 \\div (1 - f) = 1
DivBox == []Div
====
I == INSTANCE Abs WITH f <- x
J == INSTANCE Abs WITH f <- y
K == INSTANCE Abs WITH f <- z
Next == x' = x /\\ y' = 1 - y /\\ z' = z
Spec == Init /\\ [][Next]_<<x, y, z>>
";

struct Case {
    name: &'static str,
    /// The definitions, `Init` aside.
    body: &'static str,
    /// The checks of the configuration.
    checks: &'static str,
    /// The first value of `y`.
    y: u8,
    /// The failing check's number and how many share its name.
    number: (usize, usize),
    /// The instance's name for it.
    qualified: Option<&'static str>,
}

const CASES: &[Case] = &[
    Case {
        name: "second",
        body: "Prop == I!Box /\\ J!Box",
        checks: "PROPERTY Prop",
        y: 0,
        number: (2, 2),
        qualified: Some("J!Inv"),
    },
    Case {
        name: "first",
        body: "Prop == J!Box /\\ I!Box",
        checks: "PROPERTY Prop",
        y: 0,
        number: (1, 2),
        qualified: Some("J!Inv"),
    },
    Case {
        name: "two properties",
        body: "P == I!Box\nQ == J!Box",
        checks: "PROPERTY P Q",
        y: 0,
        number: (2, 2),
        qualified: Some("J!Inv"),
    },
    Case {
        name: "root invariant",
        body: "Inv == x = 0\nProp == J!Box",
        checks: "INVARIANT Inv\nPROPERTY Prop",
        y: 0,
        number: (2, 2),
        qualified: Some("J!Inv"),
    },
    Case {
        name: "last of three",
        body: "Prop == I!Box /\\ K!Box /\\ J!Box",
        checks: "PROPERTY Prop",
        y: 0,
        number: (3, 3),
        qualified: Some("J!Inv"),
    },
    Case {
        name: "middle of three",
        body: "Prop == I!Box /\\ J!Box /\\ K!Box",
        checks: "PROPERTY Prop",
        y: 0,
        number: (2, 3),
        qualified: Some("J!Inv"),
    },
    Case {
        name: "in the first state",
        body: "Prop == I!Box /\\ J!Box",
        checks: "PROPERTY Prop",
        y: 1,
        number: (2, 2),
        qualified: Some("J!Inv"),
    },
    Case {
        name: "step formula",
        body: "Prop == I!Whole /\\ J!Whole",
        checks: "PROPERTY Prop",
        y: 0,
        number: (2, 2),
        qualified: None,
    },
    Case {
        name: "initial predicate",
        body: "Prop == I!Whole /\\ J!Whole",
        checks: "PROPERTY Prop",
        y: 1,
        number: (2, 2),
        qualified: None,
    },
    Case {
        name: "quantified",
        body: "Prop == \\A n \\in 1..3 : [](n = 1 \\/ y # n - 1)",
        checks: "PROPERTY Prop",
        y: 0,
        number: (2, 3),
        qualified: None,
    },
];

impl Case {
    fn files(&self) -> Files {
        let init = format!("Init == x = 0 /\\ y = {} /\\ z = 0\nNext ==", self.y);
        let head = HEAD.replacen("Next ==", &init, 1);
        let source = format!("{head}{}\n====\n", self.body);
        let cfg = format!(
            "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n{}\n",
            self.checks
        );
        Files::new(&source, &cfg)
    }

    /// The trace `document` holds names the failing check by its number, and
    /// the validator accepts it for no other.
    fn assert_identified(&self, model: &SpecModel, document: &Value, at: &str) {
        let (number, shared) = self.number;
        assert_eq!(document["ending"]["occurrence"], number, "{at}: {document}");
        let trace = TraceDoc::from_json(document).expect("trace");
        let validation = |occurrence| {
            let claim = trace.clone().with_occurrence(occurrence);
            // The number survives the file.
            let read = TraceDoc::from_json(&claim.to_json()).expect("trace");
            assert_eq!(read, claim, "{at}");
            model.validate(&read).validation
        };
        assert_eq!(validation(Some(number)), Validation::Valid, "{at}");
        for other in (1..=shared + 1).filter(|&other| other != number) {
            let forged = validation(Some(other));
            assert!(
                matches!(forged, Validation::Invalid(_)),
                "{at}: number {other} of {shared}: {forged:?}"
            );
        }
        // TLC's documents have only the name.
        assert_eq!(validation(None), Validation::Valid, "{at}: name only");
        if trace.states.len() > 1 {
            let mut short = trace.clone().with_occurrence(None);
            short.states.pop();
            short.labels.pop();
            short.length = Some(short.states.len());
            let validation = model.validate(&short).validation;
            assert!(
                matches!(validation, Validation::Invalid(_)),
                "{at}: no check of that name fails: {validation:?}"
            );
        }
    }
}

fn load(files: &Files, compat_tlc: bool) -> SpecModel {
    let options = TraceOptions {
        compat_tlc,
        ..TraceOptions::default()
    };
    SpecModel::load(&files.file, &files.file.with_extension("cfg"), &options).expect("model")
}

#[test]
fn a_check_reports_which_of_the_checks_of_one_name_failed() {
    for case in CASES {
        let files = case.files();
        for (options, compat_tlc) in [
            (CheckOptions::dive(0), false),
            (CheckOptions::tlc(0, 0), true),
        ] {
            for workers in [1, 4] {
                let options = CheckOptions {
                    workers,
                    ..options.clone()
                };
                let at = format!("{} tlc={compat_tlc} workers={workers}", case.name);
                let report = dive_api::check_file(&files.request(&options)).expect("a Core report");
                let json = report.to_json();
                assert_eq!(
                    json["counterexample"]["validation"], "valid",
                    "{at}: {json}"
                );
                case.assert_identified(
                    &load(&files, compat_tlc),
                    &json["counterexample"]["trace"],
                    &at,
                );
                let (number, shared) = case.number;
                let note = json["notes"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_str)
                    .find(|note| note.contains(&format!("is number {number} of the {shared} ")));
                let note = note.unwrap_or_else(|| panic!("{at}: {json}"));
                if let Some(name) = case.qualified {
                    // TLC's name stays the property; the note adds the instance.
                    assert_eq!(json["property"], "Inv", "{at}");
                    assert!(note.ends_with(&format!(": {name}.")), "{at}: {note}");
                }
            }
        }
    }
}

#[test]
fn a_name_of_its_own_has_no_number() {
    let case = Case {
        name: "unshared",
        body: "Safe == x = 0\nProp == J!Box",
        checks: "INVARIANT Safe\nPROPERTY Prop",
        y: 0,
        number: (1, 1),
        qualified: None,
    };
    let files = case.files();
    let report = core_final::request(&CheckOptions::dive(0));
    let report = dive_api::check_file(&dive_api::CheckRequest {
        file: files.file.clone(),
        config: Some(files.file.with_extension("cfg")),
        ..report
    })
    .expect("a Core report");
    let json = report.to_json();
    let trace = &json["counterexample"]["trace"];
    assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
    assert_eq!(trace["ending"]["name"], "Inv");
    assert!(trace["ending"].get("occurrence").is_none(), "{trace}");
    let model = load(&files, false);
    let trace = TraceDoc::from_json(trace).expect("trace");
    let numbered = |n| model.validate(&trace.clone().with_occurrence(Some(n)));
    assert_eq!(numbered(1).validation, Validation::Valid);
    assert!(matches!(numbered(2).validation, Validation::Invalid(_)));
}

#[test]
fn simulation_and_iterative_deepening_say_which_check_failed() {
    for case in CASES {
        let files = case.files();
        for compat_tlc in [false, true] {
            let model = load(&files, compat_tlc);
            let mut request = SimulateRequest::default();
            request.file.clone_from(&files.file);
            request.compat_tlc = compat_tlc;
            request.seed = Some(7);
            request.traces = 1;
            request.depth = Some(5);
            let json = dive_api::simulate_file(&request)
                .expect("a simulation report")
                .to_json();
            let at = format!("{} simulate tlc={compat_tlc}", case.name);
            assert_eq!(json["violation_validated"], true, "{at}: {json}");
            case.assert_identified(&model, &json["traces"][0]["document"], &at);

            let request = DfidRequest {
                file: files.file.clone(),
                compat_tlc,
                max_level: 5,
                ..DfidRequest::default()
            };
            let json = dive_api::dfid_file(&request)
                .expect("a depth-first report")
                .to_json();
            let at = format!("{} dfid tlc={compat_tlc}", case.name);
            assert_eq!(
                json["counterexample"]["validation"]["result"], "valid",
                "{at}: {json}"
            );
            case.assert_identified(&model, &json["counterexample"]["trace"], &at);
        }
    }
}

#[test]
fn an_invariant_error_says_which_check_failed() {
    let case = Case {
        name: "error",
        body: "Prop == I!DivBox /\\ J!DivBox",
        checks: "PROPERTY Prop",
        y: 0,
        number: (2, 2),
        qualified: Some("J!Div"),
    };
    let files = case.files();
    for (options, compat_tlc) in [
        (CheckOptions::dive(0), false),
        (CheckOptions::tlc(0, 0), true),
    ] {
        let report = dive_api::check_file(&files.request(&options)).expect("a Core report");
        let json = report.to_json();
        assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
        let trace = &json["counterexample"]["trace"];
        assert_eq!(trace["ending"]["kind"], "invariant-error", "{json}");
        case.assert_identified(&load(&files, compat_tlc), trace, "error");
    }
}

#[test]
fn temporal_properties_of_one_name_keep_their_configured_claims() {
    for (body, checks, claims) in [
        ("Prop == I!Live /\\ J!Live", "PROPERTY Prop", &["Prop"][..]),
        ("Prop == J!Live /\\ I!Live", "PROPERTY Prop", &["Prop"]),
        ("P == I!Live\nQ == J!Live", "PROPERTY P Q", &["Q"]),
    ] {
        let case = Case {
            name: "temporal",
            body,
            checks,
            y: 0,
            number: (1, 1),
            qualified: None,
        };
        let files = case.files();
        for options in [CheckOptions::dive(0), CheckOptions::tlc(0, 0)] {
            let report = dive_api::check_file(&files.request(&options)).expect("a Core report");
            let json = report.to_json();
            let word = &json["counterexample"];
            assert_eq!(word["validation"], "valid", "{body}: {json}");
            assert_eq!(
                word["trace"]["properties"],
                serde_json::json!(claims),
                "{body}: {json}"
            );
        }
    }
}
