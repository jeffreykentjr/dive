//! The whole-values model against the Python engine.
//!
//! `fixtures/whole.json` (a frozen record; its generator was removed with the Python engine) holds, for small
//! modules, the outcome of a fresh check as `engine.check_revisions` reaches
//! it: the row and trace of `FiniteValueModel.check`, or the text of its
//! refusal. It covers `check_whole_values`'s fresh rows and its seven
//! unsupported sources, and one module for each refusal `finite_values.py`
//! words. For four models it also holds `export_replay.py`'s fixture body
//! and the results of `check_values` on fixed-value cells. These tests check
//! the same modules with the Rust session, fixture export and cell check.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::input::{InputFormat, NamedExpr, Profile, SymbolicInput};
use dive_symbolic::pyjson::{self, Json, Style};
use dive_symbolic::whole::search::{self as whole_search, Checked};
use dive_symbolic::whole::value::{WValue, powerset, union_members};
use dive_symbolic::whole::{self, whole_record_layout};
use dive_symbolic::{Error, Limits, Options, Session, limits};
use serde_json::Value;

const WHOLE: &str = include_str!("fixtures/whole.json");

fn fixture() -> Value {
    serde_json::from_str(WHOLE).expect("whole.json")
}

fn lower(source: &str) -> Arc<Ir> {
    let module = source.split_whitespace().nth(2).expect("a module name");
    let analysis = dive_sema::analyze_source(
        &format!("{module}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    Arc::new(dive_ir::lower(&analysis).expect("a lowered module"))
}

fn body(ir: &Ir, name: &str) -> ExprId {
    ir.def(ir.root_def(name).unwrap_or_else(|| panic!("no {name}")))
        .body
}

/// The document the exporter writes for a module without constants.
fn document(source: &str, invariants: &[&str], check_deadlock: bool) -> SymbolicInput {
    let ir = lower(source);
    SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init"),
        invariants: invariants
            .iter()
            .map(|name| NamedExpr {
                name: (*name).to_owned(),
                expr: body(&ir, name),
            })
            .collect(),
        next: body(&ir, "Next"),
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: None,
        ir,
    }
}

fn case_document(case: &Value) -> SymbolicInput {
    let invariants: Vec<&str> = case["invariants"]
        .as_array()
        .expect("invariants")
        .iter()
        .map(|name| name.as_str().expect("a name"))
        .collect();
    document(
        case["module"].as_str().expect("a module"),
        &invariants,
        case["check_deadlock"].as_bool().expect("a flag"),
    )
}

fn json(value: &Json) -> Value {
    serde_json::from_str(&pyjson::dumps_with(value, Style::COMPACT).expect("JSON text"))
        .expect("JSON")
}

fn layout(doc: &SymbolicInput) -> ExprId {
    doc.invariants
        .iter()
        .find(|invariant| invariant.name == "TypeInvariant")
        .expect("a layout")
        .expr
}

/// A value of the fixture's `[tag, payload]` form.
fn value(plain: &Value) -> WValue {
    let tag = plain[0].as_str().expect("a tag");
    let payload = &plain[1];
    match tag {
        "int" => WValue::from(payload.as_i64().expect("an integer")),
        "str" => WValue::from(payload.as_str().expect("a string")),
        "set" => WValue::set(
            payload
                .as_array()
                .expect("members")
                .iter()
                .map(value)
                .collect(),
        ),
        "record" => WValue::record(
            payload
                .as_array()
                .expect("fields")
                .iter()
                .map(|field| {
                    (
                        Rc::from(field[0].as_str().expect("a field")),
                        value(&field[1]),
                    )
                })
                .collect(),
        ),
        other => panic!("unknown tag {other}"),
    }
}

fn on_stack<T: Send>(body: impl FnOnce() -> T + Send) -> T {
    limits::on_engine_stack(body).expect("the engine stack")
}

/// Cases the search answers over an inferred layout.
const INFERRED: [(&str, u64, u64); 8] = [
    ("init-disjunction", 4, 12),
    ("layout-disjunction", 4, 8),
    ("layout-nonconstant-domain", 2, 4),
    ("layout-not-equality", 4, 8),
    ("layout-not-ground", 2, 4),
    ("layout-records", 167_042, 334_084),
    ("layout-unresolved", 2, 4),
    ("reserved-name", 4, 8),
];

/// Cases refused over the declared layout and over the inferred one, with the
/// second reason. Python inferred no layout.
const BOTH: [(&str, &str); 13] = [
    (
        "init-incomplete",
        "choice without assignment in action guard at line 4, col 52 to line 4, col 59 of module Whole",
    ),
    (
        "layout-bits",
        "finite layout exceeds 512 state bits at v511 (513 bits so far)",
    ),
    (
        "layout-dynamic-subset",
        "unbound state read in Init or layout: x at line 3, col 40 to line 3, col 40 of module Whole",
    ),
    (
        "layout-empty-quantifier",
        "no initial values for inferred layout",
    ),
    (
        "layout-field-domain",
        "record fields must have finite scalar values at line 3, col 24 to line 3, col 30 of module Whole",
    ),
    (
        "layout-forall",
        "unbound state read in Init or layout: x at line 3, col 55 to line 3, col 55 of module Whole",
    ),
    (
        "layout-non-set",
        "Init choice over a non-atomic set at line 3, col 40 to line 3, col 46 of module Whole",
    ),
    (
        "layout-not-variable",
        "incomplete inferred Init layout at line 3, col 40 to line 3, col 51 of module Whole",
    ),
    (
        "layout-outside-init",
        "unbound state read in Init or layout: x at line 4, col 25 to line 4, col 25 of module Whole",
    ),
    (
        "layout-powerset",
        "unbound state read in Init or layout: x at line 3, col 40 to line 3, col 40 of module Whole",
    ),
    (
        "layout-unbound",
        "incomplete inferred Init layout at line 3, col 18 to line 3, col 35 of module Whole",
    ),
    (
        "layout-unknown",
        "unbound state read in Init or layout: x at line 3, col 40 to line 3, col 40 of module Whole",
    ),
    (
        "layout-variable-domain",
        "unbound state read in Init or layout: x at line 3, col 50 to line 3, col 50 of module Whole",
    ),
];

#[test]
fn fresh_checks_agree_with_python() {
    on_stack(|| {
        let fixture = fixture();
        let cases = fixture["cases"].as_array().expect("cases");
        assert!(cases.len() >= 60);
        for case in cases {
            let id = case["id"].as_str().expect("an id");
            let doc = case_document(case);
            let mut session = Session::new(Limits::default());
            let step = session.step(&doc, &Options::default());
            let outcome = &case["outcome"];
            // The Python engine refused these; the search now infers a
            // layout. Distinct and generated counts are TLC's.
            if let Some(&(_, distinct, generated)) = INFERRED.iter().find(|(name, ..)| *name == id)
            {
                let step = step.unwrap_or_else(|error| panic!("{id}: {error:?}"));
                assert_eq!(step.row.get("layout"), Some(&Json::from("inferred")));
                assert_eq!(
                    step.row.get("distinct"),
                    Some(&Json::from(distinct)),
                    "{id}"
                );
                assert_eq!(
                    step.row.get("generated"),
                    Some(&Json::from(generated)),
                    "{id}"
                );
            // Declared differences (FIX1959.toml): TLC reads a repeated
            // assignment as a test, which holds in both of these.
            } else if ["repeated-assignment", "repeated-frame"].contains(&id) {
                let step = step.unwrap_or_else(|error| panic!("{id}: {error:?}"));
                assert!(step.finding.is_none(), "{id}");
            } else if outcome == "bits" {
                let step = step.unwrap_or_else(|error| panic!("{id}: {error:?}"));
                assert_ne!(
                    step.row.get("encoding"),
                    Some(&Json::from("whole-values")),
                    "{id}"
                );
            } else if let Some(reason) = outcome["refusal"].as_str() {
                let reason = match BOTH.iter().find(|(name, _)| *name == id) {
                    Some((_, inferred)) => format!(
                        "{reason} (the layout inferred from Init was refused too: {inferred})"
                    ),
                    None => reason.to_owned(),
                };
                match step {
                    Err(Error::Refusal(text)) => assert_eq!(text, reason, "{id}"),
                    other => panic!("{id}: expected the refusal {reason:?}, got {other:?}"),
                }
            } else {
                let step = step.unwrap_or_else(|error| panic!("{id}: {error:?}"));
                assert_eq!(json(&step.row.to_json()), outcome["row"], "{id}");
                let trace = step
                    .finding
                    .map_or(Value::Null, |finding| json(&finding.trace.to_json()));
                assert_eq!(trace, outcome["trace"], "{id}");
            }
        }
    });
}

#[test]
fn fixtures_equal_export_replay() {
    on_stack(|| {
        let fixture = fixture();
        let cases: BTreeMap<&str, &Value> = fixture["cases"]
            .as_array()
            .expect("cases")
            .iter()
            .map(|case| (case["id"].as_str().expect("an id"), case))
            .collect();
        for entry in fixture["models"].as_array().expect("models") {
            let id = entry["id"].as_str().expect("an id");
            let doc = case_document(cases[entry["case"].as_str().expect("a case")]);
            let mut model = whole::bind(&doc, layout(&doc), &Limits::default())
                .unwrap_or_else(|error| panic!("{id}: {error:?}"));
            let exported = json(&whole_search::fixture(&mut model).expect("a fixture"));
            assert_eq!(exported, entry["body"], "{id}");
            let keys: Vec<&String> = exported.as_object().expect("an object").keys().collect();
            let expected: Vec<&String> =
                entry["body"].as_object().expect("a body").keys().collect();
            assert_eq!(keys, expected, "{id}");
        }
    });
}

#[test]
fn cells_equal_check_values() {
    on_stack(|| {
        let fixture = fixture();
        let cases: BTreeMap<&str, &Value> = fixture["cases"]
            .as_array()
            .expect("cases")
            .iter()
            .map(|case| (case["id"].as_str().expect("an id"), case))
            .collect();
        let mut checked = 0;
        for entry in fixture["models"].as_array().expect("models") {
            let id = entry["id"].as_str().expect("an id");
            let doc = case_document(cases[entry["case"].as_str().expect("a case")]);
            for cell in entry["cells"].as_array().expect("cells") {
                let fixed: Vec<(usize, WValue)> = cell["fixed"]
                    .as_array()
                    .expect("fixed values")
                    .iter()
                    .map(|pair| {
                        let index = pair[0].as_u64().expect("a variable");
                        (usize::try_from(index).expect("an index"), value(&pair[1]))
                    })
                    .collect();
                let mut model = whole::bind(&doc, layout(&doc), &Limits::default())
                    .unwrap_or_else(|error| panic!("{id}: {error:?}"));
                let result = whole_search::check_values(&mut model, &fixed, false, false);
                let outcome = &cell["outcome"];
                match (result, outcome["refusal"].as_str()) {
                    (Err(Error::Refusal(text)), Some(reason)) => {
                        assert_eq!(text, reason, "{id} {fixed:?}");
                    }
                    (Ok((found, _)), None) => {
                        assert!(matches!(found, Checked::Closed { reached: None, .. }));
                        assert_eq!(json(&found.to_json()), outcome["result"], "{id} {fixed:?}");
                    }
                    (other, _) => panic!("{id} {fixed:?}: {other:?} against {outcome}"),
                }
                checked += 1;
            }
        }
        assert!(checked >= 8);
    });
}

#[test]
fn a_fixed_value_outside_the_alphabet_is_refused() {
    on_stack(|| {
        let fixture = fixture();
        let case = &fixture["cases"][0];
        let doc = case_document(case);
        let mut model = whole::bind(&doc, layout(&doc), &Limits::default()).expect("a model");
        let refused = whole_search::check_values(&mut model, &[(1, WValue::from(7))], false, false);
        assert_eq!(
            refused.map(|_| ()),
            Err(Error::refusal("fixed value outside the alphabet of x"))
        );
    });
}

#[test]
fn values_sort_as_python_orders_them() {
    // finite_values.order: ('int', ...) < ('record', ...) < ('set', ...) < ('str', ...).
    let record = WValue::record(vec![("a".into(), WValue::from(1))]);
    let mut values = vec![
        WValue::from("b"),
        WValue::set(vec![WValue::from(2)]),
        record.clone(),
        WValue::from(-3),
        WValue::from("B"),
        WValue::set(Vec::new()),
        WValue::from(10),
    ];
    values.sort();
    assert_eq!(
        values,
        vec![
            WValue::from(-3),
            WValue::from(10),
            record,
            WValue::set(Vec::new()),
            WValue::set(vec![WValue::from(2)]),
            WValue::from("B"),
            WValue::from("b"),
        ]
    );
    let sets = WValue::set(vec![
        WValue::set(vec![WValue::from(0)]),
        WValue::set(vec![WValue::from("a"), WValue::from("b")]),
    ]);
    assert_eq!(
        union_members(&sets),
        Ok(WValue::set(vec![
            WValue::from("b"),
            WValue::from(0),
            WValue::from("a")
        ]))
    );
    assert_eq!(
        union_members(&WValue::from(1)),
        Err(Error::refusal("expected a finite set"))
    );
    let seventeen = WValue::set((0..17).map(WValue::from).collect());
    assert_eq!(
        powerset(&seventeen),
        Err(Error::refusal("whole-value powerset exceeds 65536 members"))
    );
    assert_eq!(
        powerset(&WValue::from(1)),
        Err(Error::refusal("SUBSET of a non-set"))
    );
}

/// A numeral beyond TLC's 32-bit integers binds in the default profile and
/// is refused by name in the TLC profile.
#[test]
fn numerals_follow_the_profile() {
    on_stack(|| {
        let source = "---- MODULE Wide ----\nVARIABLES r, x\n\
                      TypeInvariant == r \\in [i : {0, 1}] /\\ x \\in {0, 2147483648}\n\
                      Init == TypeInvariant\nNext == UNCHANGED <<r, x>>\n====\n";
        let mut doc = document(source, &["TypeInvariant"], true);
        doc.profile = Profile::Default;
        let bound = whole::bind(&doc, layout(&doc), &Limits::default());
        assert!(bound.is_ok(), "{:?}", bound.err());
        doc.profile = Profile::Tlc;
        let refused = whole::bind(&doc, layout(&doc), &Limits::default());
        assert_eq!(
            refused.map(|_| ()),
            Err(Error::refusal("integer outside the nominal TLC range"))
        );
    });
}

#[test]
fn only_a_plain_record_layout_falls_back() {
    let source = "---- MODULE Plain ----\nVARIABLES r, x\nTypeInvariant == r \\in [i : {0, 1}] /\\ x \\in {0, 1}\n\
                  Other == x \\in {0, 1}\nInit == TypeInvariant\nNext == UNCHANGED <<r, x>>\n====\n";
    let doc = document(source, &["TypeInvariant", "Other"], true);
    assert_eq!(whole_record_layout(&doc, doc.invariants[0].expr), Ok(true));
    assert_eq!(whole_record_layout(&doc, doc.invariants[1].expr), Ok(false));
    let mut constrained = doc.clone();
    constrained.constraints.push(doc.invariants[1].expr);
    assert_eq!(
        whole_record_layout(&constrained, doc.invariants[0].expr),
        Ok(false)
    );
    let mut specified = doc.clone();
    specified.specification = Some("Spec".to_owned());
    assert_eq!(
        whole_record_layout(&specified, doc.invariants[0].expr),
        Ok(false)
    );
    specified.specification = Some(String::new());
    assert_eq!(
        whole_record_layout(&specified, doc.invariants[0].expr),
        Ok(true)
    );
    // FiniteValueModel's own configuration check, for a caller that binds
    // without asking whole_record_layout first.
    let refused = whole::bind(&constrained, doc.invariants[0].expr, &Limits::default());
    assert_eq!(
        refused.map(|_| ()),
        Err(Error::refusal(
            "expected finite INIT/NEXT safety configuration"
        ))
    );
}
