//! Inferred layouts of property proofs (slice R3).
//!
//! The differential ladder compares the trials of an inferred layout with
//! the Python engine event by event (`fixtures/probe-corpus/R3.toml`
//! and the toy-mutex entries of `H1.toml`), and `rows/R3.toml` compares the
//! checker rows of `test_inferred_layout.py`. These tests pin the layouts
//! the trials grow to, the number of trials, and the text of every refusal
//! `property_proof.py` raises while it infers a layout.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{ExprId, Ir};
use dive_symbolic::bdd::{Bit, Manager};
use dive_symbolic::input::{InputFormat, NamedExpr, SymbolicInput};
use dive_symbolic::model::{Bound, Cx, Model};
use dive_symbolic::probe::{Probe, Silent};
use dive_symbolic::property::infer;
use dive_symbolic::property::model::{self, Property};
use dive_symbolic::pyjson::{self, Json};
use dive_symbolic::pyrepr::{self, Key};
use dive_symbolic::value::{Atom, Members, Value};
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
/// `INIT Init`, `NEXT Next` and `INVARIANT Safe`.
fn document(source: &str) -> Outcome<SymbolicInput> {
    let ir = lower(source)?;
    Ok(SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: false,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: vec![NamedExpr {
            name: "Safe".to_owned(),
            expr: body(&ir, "Safe")?,
        }],
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    })
}

/// Counts the trials after the first and keeps their `escapes`.
#[derive(Default)]
struct Trials(Vec<String>);

impl Probe for Trials {
    fn enabled(&self) -> bool {
        true
    }

    fn trial(&mut self, escapes: &Json) {
        self.0.push(pyjson::dumps(escapes).unwrap_or_default());
    }
}

/// Binds `source` with an inferred layout for a proof of `Safe`.
fn bind(source: &str, probe: &mut dyn Probe) -> Outcome<Result<Bound, Error>> {
    let doc = document(source)?;
    let mut manager = Manager::new(&Limits::default()).map_err(text)?;
    Ok(model::bind_property(
        &mut manager,
        &doc,
        None,
        "Safe",
        &Limits::default(),
        probe,
    ))
}

fn refusal(source: &str) -> Outcome<String> {
    match bind(source, &mut Silent)? {
        Ok(_) => Err("the bind did not refuse".to_owned()),
        Err(Error::Refusal(reason)) => Ok(reason),
        Err(other) => Err(text(other)),
    }
}

/// The bound of each variable, by name, as `repr` texts of the innermost
/// alternatives with the shape around them.
fn layout(bound: &Bound) -> Outcome<Vec<(String, String)>> {
    fn shape(value: &Value) -> Outcome<String> {
        Ok(match value {
            Value::Members(members) => {
                let keys = members
                    .items
                    .keys()
                    .map(pyrepr::repr)
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(text)?;
                format!("{{{}}}", keys.join(", "))
            }
            Value::PowerSet(set) => format!("SUBSET {}", shape(&set.domain)?),
            Value::FunctionSpace(space) => {
                format!("[{} -> {}]", shape(&space.domain)?, shape(&space.codomain)?)
            }
            other => format!("{other:?}"),
        })
    }
    bound
        .model
        .types
        .iter()
        .map(|(var, value)| Ok((bound.model.names[var.index()].clone(), shape(value)?)))
        .collect()
}

const GRANT_TABLE: &str = r#"
---- MODULE GrantTable ----
Peers == {"a","b"}
VARIABLE flags
Init == flags = [p \in Peers |-> FALSE]
Next == \E p \in Peers :
    \/ /\ \A q \in Peers : ~flags[q]
       /\ flags' = [flags EXCEPT ![p] = TRUE]
    \/ /\ flags[p]
       /\ flags' = [flags EXCEPT ![p] = FALSE]
Safe == \A p,q \in Peers : flags[p] /\ flags[q] => p=q
====
"#;

const TOY_MUTEX: &str = r#"
---- MODULE ToyMutex ----
EXTENDS Naturals
Processes == {"p1","p2"}
Max == 1
VARIABLES isLocked, criticalSection, globalVar
Init ==
    /\ isLocked = FALSE
    /\ criticalSection = {}
    /\ globalVar = 0
EnterCS(proc) ==
    /\ isLocked = FALSE
    /\ isLocked' = TRUE
    /\ criticalSection' = criticalSection \cup {proc}
    /\ UNCHANGED <<globalVar>>
InCS(proc) ==
    /\ proc \in criticalSection
    /\ globalVar < Max
    /\ globalVar' = globalVar + 1
    /\ UNCHANGED <<isLocked, criticalSection>>
ExitCS(proc) ==
    /\ proc \in criticalSection
    /\ criticalSection' = criticalSection \ {proc}
    /\ isLocked' = FALSE
    /\ UNCHANGED <<globalVar>>
Next == \E proc \in Processes : EnterCS(proc) \/ InCS(proc) \/ ExitCS(proc)
Safe == \A p,q \in Processes : (p \in criticalSection /\ q \in criticalSection) => (p = q)
====
"#;

#[test]
fn a_closed_init_layout_binds_in_one_trial() -> Outcome<()> {
    let mut trials = Trials::default();
    let bound = bind(GRANT_TABLE, &mut trials)?.map_err(text)?;
    assert!(trials.0.is_empty(), "{:?}", trials.0);
    assert!(Property::of(&bound).is_some_and(Property::infer_layout));
    assert_eq!(
        layout(&bound)?,
        [(
            "flags".to_owned(),
            "[{('string', 'a'), ('string', 'b')} -> {('boolean', False), ('boolean', True)}]"
                .to_owned()
        )]
    );
    Ok(())
}

#[test]
fn escapes_grow_the_layout_for_the_next_trial() -> Outcome<()> {
    let mut trials = Trials::default();
    let bound = bind(TOY_MUTEX, &mut trials)?.map_err(text)?;
    assert_eq!(
        trials.0,
        [
            r#"[["criticalSection", ["('string', 'p1')", "('string', 'p2')"]]]"#,
            r#"[["globalVar", ["('int', 1)"]]]"#,
        ]
    );
    assert_eq!(
        layout(&bound)?,
        [
            (
                "isLocked".to_owned(),
                "{('boolean', False), ('boolean', True)}".to_owned()
            ),
            (
                "criticalSection".to_owned(),
                "SUBSET {('string', 'p1'), ('string', 'p2')}".to_owned()
            ),
            (
                "globalVar".to_owned(),
                "{('int', 0), ('int', 1)}".to_owned()
            ),
        ]
    );
    Ok(())
}

#[test]
fn unbounded_assignments_give_up_after_eight_trials() -> Outcome<()> {
    let source = TOY_MUTEX.replace("    /\\ globalVar < Max\n", "");
    let mut trials = Trials::default();
    let Err(Error::Refusal(reason)) = bind(&source, &mut trials)? else {
        return Err("the bind did not refuse".to_owned());
    };
    assert_eq!(
        reason,
        "cannot certify inferred finite layout: enabled assignment leaves bounds for globalVar"
    );
    assert_eq!(trials.0.len(), infer::TRIALS - 1);
    // The names are sorted, whatever order the escapes were found in.
    let two = "---- MODULE Two ----\nEXTENDS Naturals\nVARIABLES y, x\nInit == y = 0 /\\ x = 0\n\
               Next == y' = y + 1 /\\ x' = x + 1\nSafe == TRUE\n====\n";
    assert_eq!(
        refusal(two)?,
        "cannot certify inferred finite layout: enabled assignment leaves bounds for x, y"
    );
    Ok(())
}

#[test]
fn every_inference_refusal_carries_python_text() -> Outcome<()> {
    let module = |init: &str, next: &str| {
        format!(
            "---- MODULE Refuse ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == {init}\n\
             Next == {next}\nSafe == TRUE\n====\n"
        )
    };
    let same = "x' = x /\\ y' = y";
    let cases: &[(&str, &str, &str)] = &[
        (
            "x \\in 0..400 /\\ y \\in 0..250",
            same,
            "Init exceeds 100000 expanded witnesses",
        ),
        ("x = 0", same, "incomplete inferred Init layout"),
        (
            "FALSE /\\ x = 0 /\\ y = 0",
            same,
            "no initial values for inferred layout",
        ),
        (
            "x = 0 /\\ y = [{1} -> {0}]",
            same,
            "unsupported value in inferred Init layout",
        ),
        (
            "y = 0 /\\ (x = 0 \\/ x = {1})",
            same,
            "inconsistent shapes in inferred layout",
        ),
        (
            "y = 0 /\\ (x = [i \\in {1} |-> 0] \\/ x = [i \\in {1, 2} |-> 0])",
            same,
            "changing function domain in inferred layout",
        ),
        (
            "x = 0 /\\ y = 0",
            "(\\E i \\in 0..300 : x' = i) /\\ y' = y",
            "inferred layout exceeds 256 alternatives at one field",
        ),
    ];
    for (init, next, expected) in cases {
        assert_eq!(&refusal(&module(init, next))?, expected, "Init == {init}");
    }
    Ok(())
}

/// The two refusals for values `Init` cannot produce over an unbuilt
/// state, checked on the value directly.
#[test]
fn nonground_values_are_refused() -> Outcome<()> {
    let doc = document(
        "---- MODULE Ground ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSafe == TRUE\n====\n",
    )?;
    let limits = Limits::default();
    let mut manager = Manager::with_bits(["b0"], &limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let dialect = Property::new(&doc, None, None);
    let mut probe = Silent;
    let bit = manager.current(Bit(0)).map_err(text)?;
    let truth = manager.constant(true);
    let mut cx = Cx::new(
        &doc.ir,
        &mut manager,
        &mut model,
        &dialect,
        &limits,
        &mut probe,
    );
    let refused = |result: Result<Value, Error>| match result {
        Err(Error::Refusal(reason)) => Ok(reason),
        other => Err(format!("{other:?}")),
    };
    assert_eq!(
        refused(infer::value_layout(&mut cx, &Value::Bool(bit.clone())))?,
        "nonground Boolean in inferred Init layout"
    );
    let atom = Atom::from_iter([(Key::Int(0), bit.clone()), (Key::Int(1), truth.clone())]);
    assert_eq!(
        refused(infer::value_layout(&mut cx, &atom.into()))?,
        "nonground value in inferred Init layout"
    );
    let set = Members::from_iter([(Key::Int(0), bit)]);
    assert_eq!(
        refused(infer::value_layout(&mut cx, &set.into()))?,
        "nonground value in inferred Init layout"
    );
    // A ground set ranges over the subsets of its present members.
    let ground = Members::from_iter([
        (Key::Int(0), truth),
        (Key::Int(1), cx.manager.constant(false)),
    ]);
    let Value::PowerSet(power) = infer::value_layout(&mut cx, &ground.into()).map_err(text)? else {
        return Err("a set's layout is not a powerset".to_owned());
    };
    let Value::Members(domain) = &power.domain else {
        return Err("a powerset without members".to_owned());
    };
    assert_eq!(
        domain.items.keys().cloned().collect::<Vec<_>>(),
        [Key::Int(0)]
    );
    Ok(())
}
