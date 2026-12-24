//! Source-bound carrier conjugacy preserves occurrences and both states of
//! every boxed step property.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_symbolic::bdd::Manager;
use dive_symbolic::input::{Constant, InputFormat, NamedExpr, SymbolicInput};
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::probe::Silent;
use dive_symbolic::{Error, Limits, orbit};
use serde_json::{Value, json};

const BODY: &str = r"---- MODULE Carrier ----
CONSTANT Actors, Fixed, Inactive, First
VARIABLE x
TypeOK == x \in Actors \cup {Fixed}
Init == x = Fixed
Next == \E a \in Actors : x' = a
Safe == x = x
Step == [][x' \in Actors]_x
====
";

type Test<T> = Result<T, Box<dyn std::error::Error>>;

fn prove(source: &str) -> Test<Result<Value, Error>> {
    let analysis = dive_sema::analyze_source("Carrier.tla", source, &dive_sema::Options::default());
    let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
    let role = |name: &str| {
        ir.root_def(name)
            .map(|def| ir.def(def).body)
            .ok_or_else(|| format!("no {name}"))
    };
    let named = |name: &str| {
        Ok::<_, String>(NamedExpr {
            name: name.to_owned(),
            expr: role(name)?,
        })
    };
    let mut step = named("Step")?;
    if let dive_ir::Expr::Always(inner) = ir.expr(step.expr) {
        step.expr = *inner;
    }
    let input = SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: false,
        constants: vec![
            Constant::Value(json!({"set": [{"model": "A"}, {"model": "B"}, {"model": "C"}]})),
            Constant::Value(json!({"model": "X"})),
            Constant::Unbound {
                unbound: "Inactive".to_owned(),
            },
            Constant::Value(json!({"model": "A"})),
        ],
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: true,
        format: InputFormat::OrbitProof,
        init: role("Init")?,
        invariants: vec![named("TypeOK")?, named("Safe")?],
        next: role("Next")?,
        overrides: BTreeMap::new(),
        profile: dive_symbolic::input::Profile::Tlc,
        specification: None,
        step_properties: Some(vec![step]),
        symmetry: None,
        ir,
    };
    let row = on_engine_stack(move || {
        let limits = Limits::default();
        let mut manager = Manager::new(&limits)?;
        let atoms = ["A", "B", "C"].map(str::to_owned);
        orbit::prove(
            &mut manager,
            &input,
            Some("TypeOK"),
            &atoms,
            &limits,
            &mut Silent,
        )?
        .dumps()
    })?;
    Ok(match row {
        Ok(row) => Ok(serde_json::from_str(&row)?),
        Err(error) => Err(error),
    })
}

#[test]
fn proves_the_labeled_roles_and_keeps_multiplicities() -> Test<()> {
    let row = prove(&BODY.replace("Init == x = Fixed", "Init == (x = Fixed) \\/ (x = Fixed)"))??;
    assert_eq!(
        row,
        json!({
            "method": "finite-role-conjugacy",
            "state_bits": 2,
            "initial_occurrences": 2,
            "occurrence_partitions": 3,
            "generators": 2,
            "invariants": ["TypeOK", "Safe"],
            "step_properties": ["Step"],
        })
    );
    Ok(())
}

#[test]
fn refuses_a_read_of_an_inactive_declaration() -> Test<()> {
    let input = BODY.replace("x = x", "x = Inactive");
    assert_eq!(
        prove(&input)?,
        Err(Error::refusal(
            "unbound constant in a configured proof role"
        ))
    );
    Ok(())
}

#[test]
fn refuses_whole_function_equality() -> Test<()> {
    let input = BODY.replace("x = x", r"[a \in Actors |-> x] = [a \in Actors |-> x]");
    assert_eq!(
        prove(&input)?,
        Err(Error::refusal("unproved whole-function comparison shape"))
    );
    Ok(())
}

#[test]
fn formats_the_refusal_of_a_standard_operator_like_the_oracle() -> Test<()> {
    let input = BODY
        .replace("CONSTANT Actors", "EXTENDS Sequences\nCONSTANT Actors")
        .replace("x = x", "Len(<<x>>) = 1");
    assert_eq!(
        prove(&input)?,
        Err(Error::refusal(
            "unproved definedness for {'Std': 'SequencesLen'}"
        ))
    );
    Ok(())
}

#[test]
fn refuses_asymmetric_initial_occurrences_with_the_same_initial_set() -> Test<()> {
    let input = BODY.replace("x = Fixed", r"(x \in Actors) \/ (x = First)");
    assert_eq!(
        prove(&input)?,
        Err(Error::refusal("asymmetric initial occurrence multiset"))
    );
    Ok(())
}

#[test]
fn refuses_an_asymmetric_step_property_after_the_safety_roles_agree() -> Test<()> {
    let input = BODY.replace(r"x' \in Actors]_x", "x' = First]_x");
    assert_eq!(
        prove(&input)?,
        Err(Error::refusal("asymmetric step property Step"))
    );
    Ok(())
}

/// The conjugacy proof reads the bound effects as exact: an escape from the
/// layout is refused at the bind, never recorded (#1847).
#[test]
fn refuses_an_escape_from_the_layout() -> Test<()> {
    let input = BODY.replace(r"x' = a", r"(x' = a \/ (x = First /\ x' = 1))");
    assert_eq!(
        prove(&input)?,
        Err(Error::refusal("scalar assignment outside finite layout"))
    );
    Ok(())
}
