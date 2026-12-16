//! Multi-revision recheck: sessions of several revisions in one manager.
//!
//! The expected rows are the Python engine's on the same sessions
//! (`test_fragment.py`'s `check_layer_edits`, `check_deleted_shortcut` and
//! `check_constraints`, and a multiplicity-only edit). The differential ladder
//! (`gates/E6.toml`) and `rows/E6.toml` compare the same sessions with the
//! Python engine event for event and row for row.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::bdd::Manager;
use dive_symbolic::bind::{self, Request};
use dive_symbolic::model::Cx;
use dive_symbolic::probe::Silent;
use dive_symbolic::{
    Error, Flow, InputFormat, Limits, Mode, NamedExpr, Options, Session, SymbolicInput, recheck,
};
use serde_json::{Value, json};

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

/// One revision: the operators a configuration names.
struct Revision<'a> {
    init: &'a str,
    next: &'a str,
    invariants: &'a [&'a str],
    constraints: &'a [&'a str],
}

fn document(ir: &Arc<Ir>, revision: &Revision<'_>) -> Outcome<SymbolicInput> {
    let invariants = revision
        .invariants
        .iter()
        .map(|name| {
            Ok(NamedExpr {
                name: (*name).to_owned(),
                expr: body(ir, name)?,
            })
        })
        .collect::<Outcome<Vec<_>>>()?;
    let constraints = revision
        .constraints
        .iter()
        .map(|name| body(ir, name))
        .collect::<Outcome<Vec<_>>>()?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        constraints,
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(ir, revision.init)?,
        invariants,
        next: body(ir, revision.next)?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir: Arc::clone(ir),
    })
}

/// The rows of one session, as JSON, with whether each found a
/// counterexample candidate.
fn session(source: &str, revisions: &[Revision<'_>]) -> Outcome<Vec<(Value, bool)>> {
    let ir = lower(source)?;
    let mut session = Session::new(Limits::default());
    let options = Options::default();
    let mut rows = Vec::new();
    for revision in revisions {
        let doc = document(&ir, revision)?;
        let step = session.step(&doc, &options, &mut Silent).map_err(text)?;
        assert_eq!(step.flow, Flow::Continue);
        let row = step.row.dumps().map_err(text)?;
        let row: Value = serde_json::from_str(&row).map_err(|error| error.to_string())?;
        rows.push((row, step.finding.is_some()));
    }
    Ok(rows)
}

fn field<'a>(row: &'a Value, key: &str) -> &'a Value {
    row.get(key).unwrap_or(&Value::Null)
}

const LAYER_EDITS: &str = r"---- MODULE LayerEdits ----
EXTENDS Integers
VARIABLES x, mail
TypeInvariant == /\ x \in 0..6 /\ mail \subseteq 0..1
Init == /\ x = 0 /\ mail = {0}
Step == /\ x # 5 /\ x' = IF x=0 THEN 1 ELSE IF x=1 THEN 2 ELSE IF x=2 THEN 3 ELSE IF x=3 THEN 4 ELSE 5
Reset == x' = 0
Late == /\ x=3 /\ x'=6
Shortcut == /\ x=1 /\ x'=4
Walk == (Step \/ UNCHANGED x) /\ UNCHANGED mail
Back == Walk \/ (Reset /\ UNCHANGED mail)
Jump == Back \/ (Shortcut /\ UNCHANGED mail)
Grow == Jump \/ (Late /\ UNCHANGED mail)
EmitSix == Walk \/ (x=0 /\ x'=6 /\ UNCHANGED mail)
Keep == x # 6
Safe == x # 6
BeforeFive == x # 5
====
";

const TYPE: &[&str] = &["TypeInvariant"];

fn walk(next: &str) -> Revision<'_> {
    Revision {
        init: "Init",
        next,
        invariants: TYPE,
        constraints: &[],
    }
}

#[test]
fn layer_edits_reuse_layers_for_added_and_removed_edges() -> Outcome<()> {
    let revisions: Vec<Revision<'_>> = ["Walk", "Back", "Jump", "Grow", "Back", "Walk"]
        .into_iter()
        .map(walk)
        .collect();
    let rows = session(LAYER_EDITS, &revisions)?;
    let shape: Vec<Value> = rows
        .iter()
        .map(|(row, _)| {
            json!([
                field(row, "distinct"),
                field(row, "generated"),
                field(row, "depth"),
                field(row, "reused"),
                field(row, "reused_layer_images"),
            ])
        })
        .collect();
    // Python's rows: Back adds a reset edge into Init (every layer reused),
    // Jump a shortcut (4 layers), Grow a new state, Back after Grow deletes
    // the Late edge (the deletion region), and Walk after Back deletes the
    // reset edges into an earlier layer.
    assert_eq!(
        shape,
        [
            json!([6, 12, 6, false, null]),
            json!([6, 18, 6, false, 6]),
            json!([6, 19, 4, false, 4]),
            json!([7, 23, 5, false, 4]),
            json!([6, 18, 6, false, 1]),
            json!([6, 12, 6, false, 6]),
        ]
    );
    Ok(())
}

#[test]
fn an_added_edge_into_an_excluded_state_is_found_on_reused_layers() -> Outcome<()> {
    let filtered = |next| Revision {
        init: "Init",
        next,
        invariants: &["TypeInvariant", "Safe"],
        constraints: &["Keep"],
    };
    let rows = session(LAYER_EDITS, &[filtered("Walk"), filtered("Grow")])?;
    let (row, found) = &rows[1];
    assert!(*found);
    assert_eq!(
        field(row, "ending"),
        &json!({"kind": "invariant", "name": "Safe"})
    );
    assert_eq!(field(row, "depth"), &json!(5));
    assert_eq!(field(row, "reused_layer_images"), &json!(4));

    // State 6 is an excluded emission: expanding its old Step edge would
    // invent a three-state path to 5. The shortest path has six states.
    let clean = Revision {
        init: "Init",
        next: "Walk",
        invariants: TYPE,
        constraints: &["Keep"],
    };
    let shortcut = Revision {
        init: "Init",
        next: "EmitSix",
        invariants: &["TypeInvariant", "BeforeFive"],
        constraints: &["Keep"],
    };
    let rows = session(LAYER_EDITS, &[clean, shortcut])?;
    let (row, found) = &rows[1];
    assert!(*found);
    assert_eq!(
        field(row, "ending"),
        &json!({"kind": "invariant", "name": "BeforeFive"})
    );
    assert_eq!(field(row, "depth"), &json!(6));
    assert_eq!(field(row, "reused_layer_images"), &json!(5));
    Ok(())
}

const DELETED_SHORTCUT: &str = r"---- MODULE DeletedShortcut ----
EXTENDS Naturals
VARIABLES x, mode
TypeInvariant == /\ x \in 0..6 /\ mode \in 0..1
Init == /\ x = 0 /\ mode \in 0..1
Walk == /\ x < 6 /\ x' = (IF x < 6 THEN x + 1 ELSE 6) /\ UNCHANGED mode
After == Walk \/ UNCHANGED <<x, mode>>
Before == After \/ (mode = 1 /\ x = 2 /\ x' = 6 /\ UNCHANGED mode)
Safe == ~(mode = 1 /\ x = 6)
====
";

#[test]
fn a_deleted_shortcut_keeps_the_layers_outside_its_region() -> Outcome<()> {
    let rows = session(DELETED_SHORTCUT, &[walk("Before"), walk("After")])?;
    let (row, _) = &rows[1];
    assert_eq!(field(row, "distinct"), &json!(14));
    assert_eq!(field(row, "generated"), &json!(28));
    assert_eq!(field(row, "depth"), &json!(7));
    assert_eq!(field(row, "reused_layer_images"), &json!(6));

    let bad = Revision {
        init: "Init",
        next: "After",
        invariants: &["TypeInvariant", "Safe"],
        constraints: &[],
    };
    let rows = session(DELETED_SHORTCUT, &[walk("Before"), bad])?;
    let (row, found) = &rows[1];
    assert!(*found);
    assert_eq!(
        field(row, "ending"),
        &json!({"kind": "invariant", "name": "Safe"})
    );
    assert_eq!(field(row, "depth"), &json!(7));
    assert_eq!(field(row, "reused_layer_images"), &json!(6));
    Ok(())
}

const TWICE: &str = r"---- MODULE Twice ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Step == x < 3 /\ x' = (IF x < 3 THEN x + 1 ELSE 3)
Once == Step \/ UNCHANGED x
Twice == ((x = x \/ x = x) /\ Step) \/ UNCHANGED x
====
";

#[test]
fn a_multiplicity_only_edit_reuses_every_layer() -> Outcome<()> {
    let rows = session(TWICE, &[walk("Once"), walk("Twice"), walk("Once")])?;
    let shape: Vec<Value> = rows
        .iter()
        .map(|(row, _)| {
            json!([
                field(row, "generated"),
                field(row, "reused"),
                field(row, "reused_layer_images"),
            ])
        })
        .collect();
    assert_eq!(
        shape,
        [
            json!([8, false, null]),
            json!([11, false, 4]),
            json!([8, false, 4]),
        ]
    );
    Ok(())
}

const LIMITS: &str = r"---- MODULE Limits ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..2
Init == x \in {0, 1}
Single == x = 0
Next == x' = IF x = 0 THEN 1 ELSE IF x = 1 THEN 2 ELSE x
Keep == x = 0
Bad == x = 0
NoneKept == x > 1
====
";

#[test]
fn the_same_relation_reuses_the_closure_and_its_layers() -> Outcome<()> {
    let limit = |init, invariants, constraint| Revision {
        init,
        next: "Next",
        invariants,
        constraints: constraint,
    };
    // A new invariant on the kept closure fails in the layer that first
    // shows it: the first from Init, the second from Single.
    for (init, depth) in [("Init", 1), ("Single", 2)] {
        let rows = session(
            LIMITS,
            &[
                limit(init, TYPE, &["Keep"]),
                limit(init, &["TypeInvariant", "Bad"], &["Keep"]),
            ],
        )?;
        let (row, found) = &rows[1];
        assert!(*found);
        assert_eq!(field(row, "reused"), &json!(true));
        assert_eq!(
            field(row, "ending"),
            &json!({"kind": "invariant", "name": "Bad"})
        );
        assert_eq!(field(row, "depth"), &json!(depth));
    }
    // A clean revision with the same relation is the previous closure.
    let rows = session(
        LIMITS,
        &[
            limit("Init", TYPE, &["Keep"]),
            limit("Init", TYPE, &["Keep"]),
        ],
    )?;
    assert_eq!(field(&rows[1].0, "reused"), &json!(true));
    assert_eq!(rows[0].0, {
        let mut first = rows[1].0.clone();
        first["reused"] = json!(false);
        first
    });
    // Another constraint changes the admission: nothing is reused.
    let rows = session(
        LIMITS,
        &[
            limit("Init", TYPE, &["Keep"]),
            limit("Init", TYPE, &["NoneKept"]),
        ],
    )?;
    let (row, _) = &rows[1];
    assert_eq!(
        json!([
            field(row, "generated"),
            field(row, "distinct"),
            field(row, "depth"),
            field(row, "reused"),
            field(row, "reused_layer_images"),
        ]),
        json!([2, 0, 1, false, null])
    );
    Ok(())
}

#[test]
fn a_revision_after_a_counterexample_searches_afresh() -> Outcome<()> {
    let bad = Revision {
        init: "Init",
        next: "Walk",
        invariants: &["TypeInvariant", "BeforeFive"],
        constraints: &[],
    };
    let rows = session(LAYER_EDITS, &[bad, walk("Walk")])?;
    assert!(rows[0].1 && !rows[1].1);
    let (row, _) = &rows[1];
    assert_eq!(field(row, "reused"), &json!(false));
    assert_eq!(field(row, "reused_layer_images"), &Value::Null);
    assert_eq!(field(row, "distinct"), &json!(6));
    Ok(())
}

/// `same_encoding_and_admission` holds for two binds of one document in one
/// manager and fails across managers, as `self.b is other.b` does.
#[test]
fn encoding_and_admission_are_compared_within_one_manager() -> Outcome<()> {
    let ir = lower(LAYER_EDITS)?;
    let walk_doc = document(&ir, &walk("Walk"))?;
    let grow_doc = document(&ir, &walk("Grow"))?;
    let limited = document(
        &ir,
        &Revision {
            init: "Init",
            next: "Walk",
            invariants: TYPE,
            constraints: &["Keep"],
        },
    )?;
    let limits = Limits::default();
    let bind = |manager: &mut Manager, doc: &SymbolicInput| {
        let request = Request {
            input: doc,
            type_invariant: Some("TypeInvariant"),
            order_by_path: false,
            single_partition: false,
            learned: None,
            direct_induction: false,
            defer_escapes: false,
        };
        bind::step(manager, &request, &limits, &mut Silent).map_err(text)
    };
    let mut manager = Manager::new(&limits).map_err(text)?;
    let mut other_manager = Manager::new(&limits).map_err(text)?;
    let first = bind(&mut manager, &walk_doc)?;
    let elsewhere = bind(&mut other_manager, &walk_doc)?;
    let restricted = bind(&mut manager, &limited)?;
    let mut grow = bind(&mut manager, &grow_doc)?;
    let mut probe = Silent;
    let mut cx = Cx::new(
        &grow_doc.ir,
        &mut manager,
        &mut grow.model,
        &*grow.dialect,
        &limits,
        &mut probe,
    );
    assert!(recheck::same_encoding_and_admission(&mut cx, &first).map_err(text)?);
    assert!(!recheck::same_relation(&mut cx, &first).map_err(text)?);
    assert!(!recheck::same_encoding_and_admission(&mut cx, &elsewhere).map_err(text)?);
    assert!(!recheck::same_encoding_and_admission(&mut cx, &restricted).map_err(text)?);
    Ok(())
}

/// The row of `revision` checked with `options`, after `before` was checked
/// in the same session, or in a fresh session when `before` is empty.
fn after(before: &[Revision<'_>], revision: &Revision<'_>, options: &Options) -> Outcome<String> {
    let ir = lower(LAYER_EDITS)?;
    let mut session = Session::new(Limits::default());
    for earlier in before {
        let doc = document(&ir, earlier)?;
        session.step(&doc, &Options::default(), &mut Silent).map_err(text)?;
    }
    let doc = document(&ir, revision)?;
    let step = session.step(&doc, options, &mut Silent).map_err(text)?;
    step.row.dumps().map_err(text)
}

/// A proof starts from a fresh manager: what an earlier revision bound and
/// closed in the session does not reach it, so its row is a new session's.
#[test]
fn a_proof_after_other_revisions_answers_as_a_fresh_session() -> Outcome<()> {
    let mut inductive = Options::default();
    inductive.mode = Mode::ProveInductive;
    let safe = Revision {
        init: "Init",
        next: "Grow",
        invariants: &["TypeInvariant", "Safe"],
        constraints: &[],
    };
    let fresh = after(&[], &safe, &inductive)?;
    let reused = after(&[walk("Walk"), walk("Jump")], &safe, &inductive)?;
    assert_eq!(reused, fresh);
    Ok(())
}
