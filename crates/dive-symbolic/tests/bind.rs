//! The bind pipeline's last steps: index-symmetry equivariance, the merge
//! of witnesses into actions, their partitions, and the replay fixture.
//!
//! The differential ladder compares `effects[i]` and `partitions[i]` with
//! the Python engine on the corpus. These tests pin the replay fixture body
//! against `export_replay.py` (`fixtures/replay-bodies.json`, a frozen
//! record; its generator was removed with the Python engine), the refusal order of the whole bind
//! (one model per step that would also fail every later step), and the
//! equivariance refusals.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{Expr, ExprId, Ir};
use dive_symbolic::bdd::Manager;
use dive_symbolic::bind::{self, Request};
use dive_symbolic::input::{Constant, InputFormat, NamedExpr, SymbolicInput, Symmetry};
use dive_symbolic::model::Cx;
use dive_symbolic::pyjson::{self, Style};
use dive_symbolic::{Error, Limits, fixture};
use serde_json::json;

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

const BODIES: &str = include_str!("fixtures/replay-bodies.json");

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

fn named(ir: &Ir, names: &[&str]) -> Outcome<Vec<NamedExpr>> {
    names
        .iter()
        .map(|name| {
            Ok(NamedExpr {
                name: (*name).to_owned(),
                expr: body(ir, name)?,
            })
        })
        .collect()
}

fn model(name: &str) -> serde_json::Value {
    json!({ "model": name })
}

fn models(names: &[&str]) -> serde_json::Value {
    json!({ "set": names.iter().map(|name| model(name)).collect::<Vec<_>>() })
}

/// The configuration of a document, as the exporter would read it.
struct Config<'a> {
    constants: Vec<Constant>,
    invariants: &'a [&'a str],
    constraints: &'a [&'a str],
    assumptions: &'a [&'a str],
    specification: Option<&'a str>,
    symmetry: Option<Symmetry>,
    check_deadlock: bool,
}

fn document(source: &str, config: &Config<'_>) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
    let constraints = config
        .constraints
        .iter()
        .map(|name| body(&ir, name))
        .collect::<Outcome<Vec<_>>>()?;
    let assumptions = config
        .assumptions
        .iter()
        .map(|name| {
            Ok(NamedExpr {
                name: String::new(),
                expr: body(&ir, name)?,
            })
        })
        .collect::<Outcome<Vec<_>>>()?;
    // With a specification the exporter's `next` is the action of its
    // `[][A]_v` conjunct.
    let next = match config.specification {
        Some(name) => spec_action(&ir, body(&ir, name)?).unwrap_or(body(&ir, "Next")?),
        None => body(&ir, "Next")?,
    };
    Ok(SymbolicInput {
        assumptions,
        check_deadlock: config.check_deadlock,
        constants: config.constants.clone(),
        action_constraints: Vec::new(),
        constraints,
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: named(&ir, config.invariants)?,
        next,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: config.specification.map(str::to_owned),
        init_properties: Vec::new(),
        step_properties: None,
        temporal: Vec::new(),
        symmetry: config.symmetry.clone(),
        ir,
    })
}

/// The action `A` of a specification `Init /\ [][A]_v`.
fn spec_action(ir: &Ir, spec: ExprId) -> Option<ExprId> {
    let Expr::Junction { items, .. } = ir.expr(spec) else {
        return None;
    };
    let Expr::Always(step) = ir.expr(*items.get(1)?) else {
        return None;
    };
    match ir.expr(*step) {
        Expr::StepBox { action, .. } => Some(*action),
        _ => None,
    }
}

/// Binds `doc` as a source model for a search.
fn bind_doc(
    manager: &mut Manager,
    doc: &SymbolicInput,
    order_by_path: bool,
    single_partition: bool,
) -> Result<dive_symbolic::model::Bound, Error> {
    let request = Request {
        input: doc,
        type_invariant: Some("TypeInvariant"),
        order_by_path,
        single_partition,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    bind::step(manager, &request, &Limits::default())
}

/// The configuration of a model of `fixtures/replay-bodies.json`.
fn bodies_config(id: &str) -> Outcome<Config<'static>> {
    Ok(match id {
        "paint" | "paint-single-partition" | "paint-order-by-path" => Config {
            constants: vec![
                Constant::Value(models(&["red", "blue"])),
                Constant::Value(model("red")),
                Constant::Value(model("blue")),
            ],
            invariants: &["TypeInvariant", "NeverBlue"],
            constraints: &[],
            assumptions: &[],
            specification: None,
            symmetry: None,
            check_deadlock: true,
        },
        "lanes" => Config {
            constants: vec![
                Constant::Value(models(&["p1", "p2", "p3"])),
                Constant::Value(models(&["red", "blue"])),
                Constant::Value(model("red")),
                Constant::Value(model("blue")),
            ],
            invariants: &["TypeInvariant"],
            constraints: &[],
            assumptions: &[],
            specification: None,
            symmetry: Some(Symmetry {
                atoms: vec!["p1".to_owned(), "p2".to_owned(), "p3".to_owned()],
                maps: vec![
                    vec![0, 2, 1],
                    vec![1, 0, 2],
                    vec![1, 2, 0],
                    vec![2, 0, 1],
                    vec![2, 1, 0],
                ],
            }),
            check_deadlock: false,
        },
        other => return Err(format!("no configuration for {other}")),
    })
}

#[test]
fn replay_fixtures_equal_export_replay() -> Outcome<()> {
    let file: serde_json::Value = serde_json::from_str(BODIES).map_err(|e| e.to_string())?;
    let entries = file["models"].as_array().ok_or("no models")?;
    assert_eq!(entries.len(), 4);
    for entry in entries {
        let id = entry["id"].as_str().ok_or("no id")?;
        let source = entry["module"].as_str().ok_or("no module")?;
        let flags: Vec<&str> = entry["flags"]
            .as_array()
            .ok_or("no flags")?
            .iter()
            .filter_map(serde_json::Value::as_str)
            .collect();
        let doc = document(source, &bodies_config(id)?)?;
        let limits = Limits::default();
        let mut manager = Manager::new(&limits).map_err(text)?;
        let mut bound = bind_doc(
            &mut manager,
            &doc,
            flags.contains(&"--order-by-path"),
            flags.contains(&"--single-partition"),
        )
        .map_err(text)?;
        let ir = Arc::clone(&bound.model.doc.ir);
        let mut cx = Cx::new(
            &ir,
            &mut manager,
            &mut bound.model,
            &*bound.dialect,
            &limits,
        );
        let exported = fixture::export(&mut cx).map_err(text)?;
        let rust: serde_json::Value =
            serde_json::from_str(&pyjson::dumps_with(&exported, Style::COMPACT).map_err(text)?)
                .map_err(|e| e.to_string())?;
        assert_eq!(rust, entry["body"], "{id}");
        // The key order is the fixture's.
        let keys: Vec<&String> = rust.as_object().ok_or("no object")?.keys().collect();
        let expected: Vec<&String> = entry["body"].as_object().ok_or("no body")?.keys().collect();
        assert_eq!(keys, expected, "{id}");
    }
    Ok(())
}

/// A model that fails at bind step `step` and, where it can, at every later
/// step too.
const ORDER: &str = r"---- MODULE Order ----
CONSTANTS Procs, Colors, A, B, P1, Other
VARIABLES x, f
Assumption == ASSUMPTION
TypeInvariant == LAYOUT
Init == INIT
Next == NEXT
Spec == SPEC
Constraint == CONSTRAINT
Property == PROPERTY
====
";

/// A state-level expression that is not Boolean.
const BAD: &str = r"IF x = A THEN Colors ELSE {A}";

/// The bind steps in pipeline order with the refusal each gives. From
/// `init` on, `corpus/K5.toml` checks the same models against Python.
const STEPS: &[(&str, &str)] = &[
    (
        "constants",
        "configured value outside model-value or finite set fragment",
    ),
    ("assume", "ASSUME 1 did not evaluate to TRUE"),
    ("spec", "expected Init and a stuttering Next action"),
    ("layout", "need one finite bound for every state variable"),
    ("allocate", "empty scalar domain"),
    // Empty Init still checks the remaining formulas.
    ("init", "expected a Boolean expression"),
    ("constraint", "expected a Boolean expression"),
    ("property", "expected a Boolean expression"),
    ("witness", "scalar assignment outside finite layout"),
    ("equivariance", "asymmetric action witnesses"),
];

fn order_model(step: usize) -> Outcome<SymbolicInput> {
    let at = |name: &str| -> Outcome<bool> {
        let position = STEPS
            .iter()
            .position(|(each, _)| *each == name)
            .ok_or_else(|| format!("no step {name}"))?;
        Ok(step <= position)
    };
    let pick = |name: &str, bad: &'static str, good: &'static str| -> Outcome<&'static str> {
        Ok(if at(name)? { bad } else { good })
    };
    let layout = if at("layout")? {
        r"x \in Colors"
    } else if at("allocate")? {
        r"x \in {} /\ f \in [Procs -> Colors]"
    } else {
        r"x \in Colors /\ f \in [Procs -> Colors]"
    };
    let source = ORDER
        .replace("ASSUMPTION", pick("assume", "FALSE", "TRUE")?)
        .replace("SPEC", pick("spec", "Init", r"Init /\ [][Next]_<<x, f>>")?)
        .replace("LAYOUT", layout)
        .replace(
            "INIT",
            pick(
                "init",
                r"FALSE /\ x = A /\ f = [p \in Procs |-> A]",
                r"x = A /\ f = [p \in Procs |-> A]",
            )?,
        )
        .replace(
            "NEXT",
            pick(
                "witness",
                r"x' = Other /\ UNCHANGED f",
                if at("equivariance")? {
                    r"f' = [f EXCEPT ![P1] = B] /\ UNCHANGED x"
                } else {
                    r"\E p \in Procs : f' = [f EXCEPT ![p] = B] /\ UNCHANGED x"
                },
            )?,
        )
        .replace("CONSTRAINT", pick("constraint", BAD, "x = x")?)
        .replace("PROPERTY", pick("property", BAD, "x = x")?);
    let other = if at("constants")? {
        Constant::Unbound {
            unbound: "Other".to_owned(),
        }
    } else {
        Constant::Value(model("green"))
    };
    document(
        &source,
        &Config {
            constants: vec![
                Constant::Value(models(&["p1", "p2"])),
                Constant::Value(models(&["red", "blue"])),
                Constant::Value(model("red")),
                Constant::Value(model("blue")),
                Constant::Value(model("p1")),
                other,
            ],
            invariants: &["TypeInvariant", "Property"],
            constraints: &["Constraint"],
            assumptions: &["Assumption"],
            specification: Some("Spec"),
            symmetry: Some(Symmetry {
                atoms: vec!["p1".to_owned(), "p2".to_owned()],
                maps: vec![vec![1, 0]],
            }),
            check_deadlock: true,
        },
    )
}

fn reason(result: Result<dive_symbolic::model::Bound, Error>) -> Outcome<String> {
    match result {
        Err(Error::Refusal(reason) | Error::FalseAssumption { reason, .. }) => Ok(reason),
        Err(other) => Err(format!("expected a refusal, got {other:?}")),
        Ok(_) => Err("expected a refusal, the model bound".to_owned()),
    }
}

#[test]
fn each_bind_step_refuses_before_the_later_ones() -> Outcome<()> {
    for (step, (name, expected)) in STEPS.iter().enumerate() {
        let doc = order_model(step)?;
        let mut manager = Manager::new(&Limits::default()).map_err(text)?;
        let got = reason(bind_doc(&mut manager, &doc, false, false))?;
        assert_eq!(got, *expected, "step {name}");
    }
    // With every step fixed the model binds.
    let doc = order_model(STEPS.len())?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    let bound = bind_doc(&mut manager, &doc, false, false).map_err(text)?;
    assert_eq!(bound.model.roles.len(), 2);
    assert_eq!(bound.model.action_effects.len(), 2);
    Ok(())
}

#[test]
fn equivariance_refusals() -> Outcome<()> {
    let source = r"---- MODULE Lanes ----
CONSTANTS Procs, Colors, A, B, P1
VARIABLES f
TypeInvariant == f \in [Procs -> Colors]
Init == INIT
Next == \E p \in Procs : f' = [f EXCEPT ![p] = B]
Constraint == CONSTRAINT
Property == PROPERTY
====
";
    let symmetric = r"f = [p \in Procs |-> A]";
    let cases = [
        (
            r"f = [p \in Procs |-> IF p = P1 THEN A ELSE B]",
            "TRUE",
            "TRUE",
        ),
        (symmetric, "f[P1] = A", "TRUE"),
        (symmetric, "TRUE", "f[P1] = A"),
    ];
    for (init, constraint, property) in cases {
        let module = source
            .replace("INIT", init)
            .replace("CONSTRAINT", constraint)
            .replace("PROPERTY", property);
        let doc = document(
            &module,
            &Config {
                constants: vec![
                    Constant::Value(models(&["p1", "p2"])),
                    Constant::Value(models(&["red", "blue"])),
                    Constant::Value(model("red")),
                    Constant::Value(model("blue")),
                    Constant::Value(model("p1")),
                ],
                invariants: &["TypeInvariant", "Property"],
                constraints: &["Constraint"],
                assumptions: &[],
                specification: None,
                symmetry: Some(Symmetry {
                    atoms: vec!["p1".to_owned(), "p2".to_owned()],
                    maps: vec![vec![1, 0]],
                }),
                check_deadlock: true,
            },
        )?;
        let mut manager = Manager::new(&Limits::default()).map_err(text)?;
        assert_eq!(
            reason(bind_doc(&mut manager, &doc, false, false))?,
            "asymmetric Init, constraint or invariant",
            "{init} {constraint} {property}"
        );
    }
    Ok(())
}

/// Compare first-fit merging against literal truth tables. These sequences
/// include repeated empty guards, and guards made equal by a prior union.
#[test]
fn repeated_guards_preserve_the_order_and_count_of_witnesses() -> Outcome<()> {
    use dive_symbolic::bdd::Bit;
    use dive_symbolic::model::Bits;
    use dive_symbolic::partition;

    let limits = Limits::default();
    let mut manager = Manager::new(&limits).map_err(text)?;
    let doc = order_model(STEPS.len())?;
    let mut bound = bind_doc(&mut manager, &doc, false, false).map_err(text)?;
    let bit = manager.current(Bit(0)).map_err(text)?;
    let guards = [
        manager.constant(false),
        manager.not(&bit).map_err(text)?,
        bit,
        manager.constant(true),
    ];
    let mut cx = Cx::new(
        &doc.ir,
        &mut manager,
        &mut bound.model,
        &*bound.dialect,
        &limits,
    );
    for sequence in 0..4_usize.pow(5) {
        let mut expected = Vec::<usize>::new();
        let mut updates = Vec::new();
        for pos in 0..5 {
            let mask = (sequence >> (2 * pos)) & 3;
            // Equal witnesses given together are placed as if one by one.
            let copies = [1, 2, 1, 3, 2][pos];
            updates.push(partition::Update {
                guard: guards[mask].clone(),
                change: Bits::new(),
                copies,
            });
            for _ in 0..copies {
                if let Some(fit) = expected.iter_mut().find(|other| **other & mask == 0) {
                    *fit |= mask;
                } else {
                    expected.push(mask);
                }
            }
        }
        partition::merge(&mut cx, updates).map_err(text)?;
        let actual = &cx.model.action_effects;
        assert_eq!(actual.len(), expected.len(), "sequence {sequence}");
        for ((guard, _), mask) in actual.iter().zip(&expected) {
            assert_eq!(guard, &guards[*mask], "sequence {sequence}");
        }
        assert_eq!(
            usize::try_from(cx.model.effects.values().sum::<u64>()),
            Ok(expected.len())
        );
        for ((guard, _), count) in cx.model.effects.iter() {
            let expected_count = expected
                .iter()
                .filter(|&&mask| &guards[mask] == guard)
                .count();
            assert_eq!(usize::try_from(*count), Ok(expected_count));
        }
    }
    Ok(())
}
