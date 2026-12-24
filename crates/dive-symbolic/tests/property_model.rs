//! The property-proof dialect (slice R1).
//!
//! The differential ladder compares the bind of a property proof with the
//! Python engine stage by stage (`fixtures/probe-corpus/R1.toml`
//! and the property entries of `H1.toml`). These tests pin what the ladder
//! does not reach yet: the counters replayed onto a counterexample
//! (`CounterTrace`, values 7, 10, 4), the Init enumeration counts, and the
//! text of every refusal `PropertyModel` raises, in the order the bind meets
//! them.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::bdd::{Bdd, Manager};
use dive_symbolic::dialect;
use dive_symbolic::input::{InputFormat, NamedExpr, SymbolicInput};
use dive_symbolic::model::{Bound, Cx};
use dive_symbolic::probe::Silent;
use dive_symbolic::property::counters::Counters;
use dive_symbolic::property::model::{self, Property};
use dive_symbolic::pyjson::Json;
use dive_symbolic::search;
use dive_symbolic::witness::Trace;
use dive_symbolic::{Error, Limits};

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

fn lower(source: &str) -> Outcome<Arc<Ir>> {
    let module = source
        .split_whitespace()
        .nth(2)
        .ok_or("a module without a name")?;
    let analysis = dive_sema::analyze_source(
        &format!("{module}.tla"),
        source,
        &dive_sema::Options::default(),
    );
    Ok(Arc::new(
        dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?,
    ))
}

fn body(ir: &Ir, name: &str) -> Outcome<ExprId> {
    ir.root_def(name)
        .map(|def| ir.def(def).body)
        .ok_or_else(|| format!("no {name}"))
}

/// The document of a module without constants whose configuration is
/// `INIT Init`, `NEXT Next` and `INVARIANTS invariants`.
fn document(source: &str, invariants: &[&str]) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
    let invariants = invariants
        .iter()
        .map(|name| {
            Ok(NamedExpr {
                name: (*name).to_owned(),
                expr: body(&ir, name)?,
            })
        })
        .collect::<Outcome<Vec<_>>>()?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants,
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Default,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    })
}

fn bind(
    manager: &mut Manager,
    doc: &SymbolicInput,
    layout: Option<&str>,
    property: &str,
) -> Result<Bound, Error> {
    model::bind_property(
        manager,
        doc,
        layout,
        property,
        &Limits::default(),
        &mut Silent,
    )
}

/// Binds `source` with the layout `TypeOK` and the property `Safe`, and
/// returns the refusal.
fn refusal(source: &str) -> Outcome<String> {
    refusal_of(source, Some("TypeOK"), "Safe")
}

fn refusal_of(source: &str, layout: Option<&str>, property: &str) -> Outcome<String> {
    let doc = document(source, &["Safe"])?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    match bind(&mut manager, &doc, layout, property) {
        Ok(_) => Err("the bind did not refuse".to_owned()),
        Err(Error::Refusal(reason)) => Ok(reason),
        Err(other) => Err(text(other)),
    }
}

const COUNTER_TRACE: &str = r"
---- MODULE CounterTrace ----
EXTENDS Integers
VARIABLES x, n
TypeOK == x \in {0,1,2}
Init == /\ x = 0 /\ n = 7
Next == \/ /\ x = 0 /\ x' = 1 /\ n' = n + 3
        \/ /\ x = 1 /\ x' = 2 /\ n' = 4
Safe == x # 2
====
";

/// The breadth-first counterexample of the first violated invariant, as the
/// projected closure rebuilds it on the full relation.
fn counterexample(manager: &mut Manager, bound: &mut Bound) -> Outcome<Trace> {
    let limits = Limits::default();
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut probe = Silent;
    let mut cx = Cx::new(
        &ir,
        manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
        &mut probe,
    );
    let actions = search::actions(&mut cx).map_err(text)?;
    let mut frontier = cx.model.initial.clone();
    let mut seen = frontier.clone();
    let mut layers: Vec<Bdd> = Vec::new();
    while !cx.manager.is_false(&frontier) {
        layers.push(frontier.clone());
        let found = search::violations(&mut cx, &frontier).map_err(text)?;
        if let Some((ending, bad)) = found.into_iter().next() {
            let target = cx.manager.and(&bad, &frontier).map_err(text)?;
            return dialect::witness(&mut cx, &layers, &target, &ending).map_err(text);
        }
        let admitted = cx
            .manager
            .and(&frontier, &cx.model.constraint)
            .map_err(text)?;
        let mut following = cx.manager.constant(false);
        for (guard, parts) in &actions {
            let image = search::image(&mut cx, &admitted, guard, parts).map_err(text)?;
            following = cx.manager.or(&following, &image).map_err(text)?;
        }
        let unseen = cx.manager.not(&seen).map_err(text)?;
        frontier = cx.manager.and(&following, &unseen).map_err(text)?;
        seen = cx.manager.or(&seen, &frontier).map_err(text)?;
    }
    Err("no violation".to_owned())
}

#[test]
fn counters_are_replayed_onto_the_counterexample() -> Outcome<()> {
    let doc = document(COUNTER_TRACE, &["Safe"])?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let mut bound = bind(&mut manager, &doc, Some("TypeOK"), "Safe").map_err(text)?;
    let property = Property::of(&bound).ok_or("not a property model")?;
    let names: Vec<&str> = property
        .counters()
        .iter()
        .map(|var| bound.model.names[var.index()].as_str())
        .collect();
    assert_eq!(names, ["n"]);
    assert!(!property.infer_layout());
    let trace = counterexample(&mut manager, &mut bound)?;
    let values = |name: &str| -> Vec<Json> {
        trace
            .states
            .iter()
            .filter_map(|state| state.get(&name.to_owned()).cloned())
            .collect()
    };
    let numbers = |list: &[i64]| -> Vec<Json> { list.iter().map(|&n| Json::from(n)).collect() };
    assert_eq!(values("n"), numbers(&[7, 10, 4]));
    assert_eq!(values("x"), numbers(&[0, 1, 2]));
    Ok(())
}

#[test]
fn a_replay_without_recipes_refuses_by_name() -> Outcome<()> {
    let doc = document(COUNTER_TRACE, &["Safe"])?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let mut bound = bind(&mut manager, &doc, Some("TypeOK"), "Safe").map_err(text)?;
    let recipes = Property::of(&bound)
        .ok_or("not a property model")?
        .recipes();
    assert_eq!(recipes.initial.len(), 1);
    assert_eq!(recipes.steps.len(), 2);
    let trace = counterexample(&mut manager, &mut bound)?;
    let limits = Limits::default();
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut probe = Silent;
    let mut cx = Cx::new(
        &ir,
        &mut manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
        &mut probe,
    );
    // The points of x = 0, 1, 2 with n's placeholder bit clear: x's two
    // bits come first in this layout.
    let width = cx.model.variables().len();
    let point =
        |x: usize| -> Vec<bool> { (0..width).map(|bit| bit < 2 && x >> bit & 1 == 1).collect() };
    let points = [point(0), point(1), point(2)];
    let mut copy = trace.clone();
    dive_symbolic::property::counters::replay(&mut cx, &recipes, &points, &mut copy)
        .map_err(text)?;
    assert_eq!(copy, trace);

    let no_initial = Counters {
        initial: Vec::new(),
        ..recipes.clone()
    };
    let mut copy = trace.clone();
    let refused =
        dive_symbolic::property::counters::replay(&mut cx, &no_initial, &points, &mut copy);
    assert_eq!(
        refused,
        Err(Error::refusal("missing initial counter values"))
    );

    let no_steps = Counters {
        steps: Vec::new(),
        ..recipes
    };
    let mut copy = trace;
    let refused = dive_symbolic::property::counters::replay(&mut cx, &no_steps, &points, &mut copy);
    assert_eq!(
        refused,
        Err(Error::refusal(
            "missing transition for concrete counter trace"
        ))
    );
    Ok(())
}

#[test]
fn init_reads_whole_functions_symbolically_without_counters() -> Outcome<()> {
    let source = r#"
---- MODULE SymbolicInit ----
VARIABLES f, g
TypeInvariant == /\ f \in [{1, 2, 3} -> BOOLEAN]
                 /\ g \in [{"x", "y"} -> {0, 1}]
Init == /\ f \in [{1, 2, 3} -> BOOLEAN]
        /\ g \in [{"x", "y"} -> {0, 1}]
Next == UNCHANGED <<f, g>>
Safe == g["x"] \in {0, 1}
====
"#;
    let doc = document(source, &["Safe"])?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let bound = bind(&mut manager, &doc, None, "Safe").map_err(text)?;
    let bits: Vec<_> = bound.model.variables().collect();
    let states = manager
        .sat_count(&bound.model.initial, &bits)
        .map_err(text)?;
    assert_eq!(states, 32_u32.into());
    // The symbolic Init counts no witnesses.
    assert_eq!(bound.model.initial_generated, 0_u32.into());
    Ok(())
}

#[test]
fn init_functions_are_enumerated_when_there_are_counters() -> Outcome<()> {
    let source = r#"
---- MODULE InitChoices ----
EXTENDS Integers
VARIABLES f, g, n
Layout == /\ f \in [{1, 2} -> {0, 1, 2}]
          /\ g \in [{"k"} -> SUBSET {1, 2}]
Init == /\ f \in [{1, 2} -> {0, 1}]
        /\ g \in [{"k"} -> SUBSET {1, 2}]
        /\ n = 5
Next == UNCHANGED <<f, g>> /\ n' = n + 1
Safe == f[2] # 2
====
"#;
    let doc = document(source, &["Safe"])?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let bound = bind(&mut manager, &doc, Some("Layout"), "Safe").map_err(text)?;
    assert_eq!(bound.model.initial_generated, 16_u32.into());
    let recipes = Property::of(&bound)
        .ok_or("not a property model")?
        .recipes();
    assert_eq!(recipes.initial.len(), 16);
    Ok(())
}

/// A module with one variable `x \in {0, 1}` and the given `Next` and
/// `Safe`.
fn with_next(next: &str, safe: &str) -> String {
    format!(
        "---- MODULE Refuse ----\nEXTENDS Integers\nVARIABLES x, n\nTypeOK == x \\in {{0, 1}}\n\
         Init == x = 0 /\\ n = 0\nNext == {next}\nSafe == {safe}\n====\n"
    )
}

#[test]
fn every_refusal_carries_python_text() -> Outcome<()> {
    let ok = "x \\in {0, 1}";
    let cases: &[(&str, &str, &str)] = &[
        (
            "x' = x /\\ n' = n",
            "n >= 0",
            "projected integer is read: n",
        ),
        (
            "x' = x /\\ n' = 2 * 3",
            ok,
            "expected isolated integer assignment for n",
        ),
        (
            "x' = x /\\ n' = 1 + n",
            ok,
            "expected isolated integer increment for n",
        ),
        (
            "x' = x /\\ n' = n + x",
            ok,
            "expected isolated integer increment for n",
        ),
        ("x' = x /\\ n' = 1 /\\ n' = 2", ok, "duplicate assignment n"),
        (
            "x' = x /\\ n' = n",
            "<<x = 0>> = <<TRUE>>",
            "expected finite scalar tuple components",
        ),
        (
            "x' = x /\\ n' = n",
            "<<x, x>> \\in (0..200) \\X (0..200)",
            "tuple domain exceeds 16384 alternatives",
        ),
        (
            "x' = x /\\ n' = n",
            "{x} \\in {1, 2}",
            "set membership requires a finite family of sets",
        ),
        (
            "x' = x /\\ n' = n",
            "\"a\" \\in Nat",
            "integer membership requires finite integer alternatives",
        ),
        (
            "x' = x /\\ n' = n",
            "{x} \\notin Int",
            "integer membership requires finite integer alternatives",
        ),
        (
            "\\E t \\in SUBSET (SUBSET {1}) : x' = x /\\ n' = n",
            ok,
            "expected a finite powerset alphabet",
        ),
        (
            "\\E t \\in SUBSET (1..13) : x' = x /\\ n' = n",
            ok,
            "powerset binder exceeds 4096 subsets",
        ),
        (
            "\\E <<i, j>> \\in {0, 1} \\X {0, 1}, k \\in {0, 1} : x' = k /\\ n' = n",
            ok,
            "tuple pattern mixed with other binders",
        ),
        (
            "\\E <<i, j>> \\in [{0} -> {0, 1}] : x' = x /\\ n' = n",
            ok,
            "tuple binder requires a finite domain",
        ),
        (
            "\\E <<i, j>> \\in {0, 1} : x' = i /\\ n' = n",
            ok,
            "tuple binder arity differs from domain element",
        ),
    ];
    for (next, safe, expected) in cases {
        let reason = refusal(&with_next(next, safe))?;
        assert_eq!(&reason, expected, "Next == {next}, Safe == {safe}");
    }
    Ok(())
}

#[test]
fn names_and_layouts_are_refused_by_name() -> Outcome<()> {
    let source = with_next("x' = x /\\ n' = n", "x \\in {0, 1}");
    assert_eq!(
        refusal_of(&source, Some("TypeOK"), "Missing")?,
        "expected one configured invariant named Missing"
    );
    assert_eq!(
        refusal_of(&source, Some("Nope"), "Safe")?,
        "expected one source layout operator named Nope"
    );
    // Without a layout operator named and without TypeInvariant the layout
    // is inferred (tests/inferred_layout.rs).
    let doc = document(&source, &["Safe"])?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let bound = bind(&mut manager, &doc, None, "Safe").map_err(text)?;
    assert!(Property::of(&bound).is_some_and(Property::infer_layout));
    Ok(())
}

#[test]
fn init_function_refusals() -> Outcome<()> {
    let module = |layout: &str, init: &str| {
        format!(
            "---- MODULE Refuse ----\nEXTENDS Naturals\nVARIABLES f, n\nTypeOK == f \\in {layout}\n\
             Init == f \\in {init} /\\ n = 0\nNext == f' = f /\\ n' = n\nSafe == TRUE\n====\n"
        )
    };
    let codomain = "[{1, 2} -> [{1} -> {0, 1}]]";
    assert_eq!(
        refusal(&module(codomain, codomain))?,
        "unsupported Init function codomain"
    );
    assert_eq!(
        refusal(&module("[1..17 -> {0, 1, 2}]", "[1..17 -> {0, 1}]"))?,
        "Init function exceeds finite enumeration budget"
    );
    assert_eq!(
        refusal(&module("[1..5 -> 0..20]", "[1..5 -> 0..9]"))?,
        "Init function exceeds finite enumeration budget"
    );
    // Without counters the symbolic Init meets the same refusal and gives
    // way to the enumeration, which refuses again.
    let source = "---- MODULE Refuse ----\nEXTENDS Naturals\nVARIABLE f\n\
                  TypeOK == f \\in [1..17 -> {0, 1, 2}]\nInit == f \\in [1..17 -> {0, 1}]\n\
                  Next == f' = f\nSafe == TRUE\n====\n";
    assert_eq!(
        refusal(source)?,
        "Init function exceeds finite enumeration budget"
    );
    Ok(())
}

#[test]
fn the_symbolic_init_is_bounded() -> Outcome<()> {
    // A witness whose guard is false still counts and is never encoded.
    let source = "---- MODULE Refuse ----\nEXTENDS Naturals\nVARIABLES x, y\n\
                  TypeOK == x \\in 0..1000 /\\ y \\in 0..99\n\
                  Init == x \\in 0..1000 /\\ y \\in 0..99 /\\ FALSE\nNext == x' = x /\\ y' = y\n\
                  Safe == TRUE\n====\n";
    assert_eq!(refusal(source)?, "Init exceeds 100000 expanded witnesses");
    Ok(())
}

/// The document with every tuple pattern of the specification changed by
/// `edit`, read back as the exporter's JSON would be.
fn edited(doc: &SymbolicInput, edit: &dyn Fn(&mut serde_json::Value)) -> Outcome<SymbolicInput> {
    fn visit(value: &mut serde_json::Value, edit: &dyn Fn(&mut serde_json::Value)) {
        match value {
            serde_json::Value::Object(fields) => {
                if fields.get("tuple") == Some(&serde_json::Value::Bool(true)) {
                    edit(value);
                    return;
                }
                for field in fields.values_mut() {
                    visit(field, edit);
                }
            }
            serde_json::Value::Array(items) => {
                for item in items {
                    visit(item, edit);
                }
            }
            _ => {}
        }
    }
    let mut json = serde_json::to_value(doc).map_err(|error| error.to_string())?;
    visit(&mut json, edit);
    serde_json::from_value(json).map_err(|error| error.to_string())
}

#[test]
fn a_tuple_pattern_needs_a_domain_and_distinct_names() -> Outcome<()> {
    let source = with_next(
        "\\E <<i, j>> \\in {0, 1} \\X {0, 1} : x' = i /\\ n' = n",
        "TRUE",
    );
    let doc = document(&source, &["Safe"])?;
    let unbounded = edited(&doc, &|bound| bound["domain"] = serde_json::Value::Null)?;
    let repeated = edited(&doc, &|bound| {
        let first = bound["vars"][0].clone();
        bound["vars"][1] = first;
    })?;
    for doc in [unbounded, repeated] {
        let mut manager = Manager::new(&Limits::default()).map_err(text)?;
        assert_eq!(
            bind(&mut manager, &doc, Some("TypeOK"), "Safe").err(),
            Some(Error::refusal(
                "expected distinct names in a bounded tuple pattern"
            ))
        );
    }
    Ok(())
}
