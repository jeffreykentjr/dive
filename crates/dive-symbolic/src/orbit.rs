//! Prove carrier conjugacy for the labeled safety roles of an orbit input.
//!
//! The finite source binder proves closure of the layout, `Init`, the
//! invariants and the multiset of guarded updates under each generator. The
//! orbit dialect additionally checks initial occurrence multiplicities and
//! boxed step properties over pairs of states. Ported from
//! `scripts/symbolic/orbit_proof.py`.

#![allow(
    clippy::mutable_key_type,
    reason = "a diagram handle hashes by its immutable node identity"
)]

use std::any::Any;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

use dive_bdd::BddManager as _;
use dive_ir::{Expr, ExprId, OpRef, QuantKind, StdOp};
use num_bigint::BigUint;

use crate::allocate::Plan;
use crate::bdd::{Bdd, Bit, Manager};
use crate::bind::{self, Request, SEARCH_BIT_LIMIT};
use crate::dialect::{self, Dialect};
use crate::encode;
use crate::error::{Error, require};
use crate::eval::{self, core};
use crate::input::{Constant, InputFormat, SymbolicInput, Symmetry};
use crate::limits::Limits;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::probe::Probe;
use crate::pyjson::Json;
use crate::pyrepr::{Key, str_repr};
use crate::report::Row;
use crate::symmetry::{group, permuted};
use crate::value::{Atom, Function, Members, Value};

type Occurrences = HashMap<Bdd, BigUint>;

#[derive(Default)]
struct Orbit {
    initial: RefCell<Occurrences>,
}

impl Dialect for Orbit {
    fn kind(&self) -> &'static str {
        "orbit"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn admits_unbound_constants(&self) -> bool {
        true
    }

    fn pair_exclusion(&self) -> bool {
        false
    }

    fn same(&self, _cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Option<Bdd>, Error> {
        require(
            !matches!(left, Value::Function(_)) && !matches!(right, Value::Function(_)),
            "unproved whole-function comparison shape",
        )?;
        Ok(None)
    }

    fn eval(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        admit_expr(cx, expr)?;
        let value = eval::base(cx, expr, env, assigned)?;
        let keys = match &value {
            Value::Atom(atom) => &atom.0,
            Value::Members(members) => &members.items,
            _ => return Ok(Some(value)),
        };
        ops::comparable([keys.keys()])?;
        for key in keys.keys() {
            scalar_or_record(cx, key)?;
        }
        Ok(Some(value))
    }

    fn record_initial(&self, cx: &mut Cx<'_>, cube: &Bdd) -> Result<bool, Error> {
        encode::record_initial(cx, cube)?;
        *self.initial.borrow_mut().entry(cube.clone()).or_default() += 1_u32;
        Ok(true)
    }
}

fn admit_expr(cx: &Cx<'_>, expr: ExprId) -> Result<(), Error> {
    let expr = &eval::node(cx.ir, expr)?.expr;
    match expr {
        Expr::Const(constant) => require(
            !matches!(
                cx.model.doc.constants.get(constant.index()),
                Some(Constant::Unbound { .. })
            ),
            "unbound constant in a configured proof role",
        ),
        Expr::Apply { callee, .. } => {
            if matches!(
                callee,
                OpRef::Def(_) | OpRef::Std(StdOp::FiniteSetsCardinality)
            ) {
                return Ok(());
            }
            let callee = serde_json::to_value(callee)
                .map_err(|error| Error::Bug(format!("operator reference: {error}")))?;
            Err(Error::refusal(format!(
                "unproved definedness for {}",
                python_repr(&callee)?
            )))
        }
        Expr::Quant { kind, .. } => require(
            matches!(kind, QuantKind::Forall | QuantKind::Exists),
            "unproved choice or temporal binder",
        ),
        Expr::Var { .. }
        | Expr::Local(_)
        | Expr::Def(_)
        | Expr::Str(_)
        | Expr::Bool(_)
        | Expr::Num(_)
        | Expr::SetEnum(_)
        | Expr::FcnCons { .. }
        | Expr::FcnSet { .. }
        | Expr::FcnApply { .. }
        | Expr::Except { .. }
        | Expr::Builtin { .. }
        | Expr::Record(_)
        | Expr::RecordSet(_)
        | Expr::Junction { .. }
        | Expr::If { .. }
        | Expr::Not(_)
        | Expr::Implies { .. }
        | Expr::Equiv { .. } => Ok(()),
        other => Err(Error::refusal(format!(
            "unproved definedness for {}",
            other.tag()
        ))),
    }
}

// The bound IR writes operator references as JSON values. Python includes
// their repr in the diagnostic (single quotes, spaces, and Python literals).
fn python_repr(value: &serde_json::Value) -> Result<String, Error> {
    use serde_json::Value as Wire;
    match value {
        Wire::Null => Ok("None".to_owned()),
        Wire::Bool(flag) => Ok(if *flag { "True" } else { "False" }.to_owned()),
        Wire::Number(number) => Ok(number.to_string()),
        Wire::String(text) => str_repr(text),
        Wire::Array(items) => {
            let items = items
                .iter()
                .map(python_repr)
                .collect::<Result<Vec<_>, _>>()?;
            Ok(format!("[{}]", items.join(", ")))
        }
        Wire::Object(items) => {
            let fields = items
                .iter()
                .map(|(key, item)| Ok(format!("{}: {}", str_repr(key)?, python_repr(item)?)));
            let fields = fields.collect::<Result<Vec<_>, Error>>()?;
            Ok(format!("{{{}}}", fields.join(", ")))
        }
    }
}

fn scalar_or_record(cx: &mut Cx<'_>, key: &Key) -> Result<(), Error> {
    cx.nested(|cx| match key {
        Key::Record(fields) => {
            require(!fields.is_empty(), "unproved empty record representation")?;
            for (_, value) in fields {
                scalar_or_record(cx, value)?;
            }
            Ok(())
        }
        Key::Tuple(_) => Err(Error::refusal("unproved comparison domain tuple")),
        Key::Subset(_) => Err(Error::refusal("unproved comparison domain subset")),
        Key::Model(_)
        | Key::Padding(_)
        | Key::Str(_)
        | Key::Int(_)
        | Key::BigInt(_)
        | Key::Bool(_) => Ok(()),
    })
}

/// Proves that every generator of the full permutation group on `atoms`
/// preserves the configured safety roles of `input` under `layout`.
///
/// # Errors
///
/// Refuses a non-orbit input, a carrier outside two to six distinct model
/// values, any unproved shape or operation, or a failed conjugacy check.
/// The proof can also stop on a session budget.
pub fn prove(
    manager: &mut Manager,
    input: &SymbolicInput,
    layout: Option<&str>,
    atoms: &[String],
    limits: &Limits,
    probe: &mut dyn Probe,
) -> Result<Row, Error> {
    probe.begin("orbit");
    let result = prove_roles(manager, input, layout, atoms, limits, probe);
    if let Err(error) = &result {
        probe.failed(error);
    }
    result
}

fn full_group(atoms: &[String]) -> Result<group::Group, Error> {
    fn permutations(order: &mut [usize], at: usize, out: &mut Vec<Vec<usize>>) {
        if at == order.len() {
            out.push(order.to_vec());
        } else {
            for next in at..order.len() {
                order.swap(at, next);
                permutations(order, at + 1, out);
                order.swap(at, next);
            }
        }
    }

    // Check the carrier before expanding its permutations.
    let mut declaration = Symmetry {
        atoms: atoms.to_vec(),
        maps: Vec::new(),
    };
    group::finite_group(&declaration)?;
    let mut order: Vec<_> = (0..atoms.len()).collect();
    permutations(&mut order, 0, &mut declaration.maps);
    group::finite_group(&declaration)
}

fn prove_roles(
    manager: &mut Manager,
    input: &SymbolicInput,
    layout: Option<&str>,
    atoms: &[String],
    limits: &Limits,
    probe: &mut dyn Probe,
) -> Result<Row, Error> {
    require(
        input.format == InputFormat::OrbitProof && input.symmetry.is_none(),
        "expected original bound finite safety roles without symmetry",
    )?;
    require(
        input.constraints.is_empty() && input.overrides.is_empty(),
        "constraints or redirected roles",
    )?;
    let group = full_group(atoms)?;
    let mappings = group
        .permutations
        .iter()
        .map(|perm| (perm.clone(), group.mapping(perm)))
        .collect::<Vec<_>>();
    let mut labeled = input.clone();
    labeled.format = InputFormat::Safety;
    // Checked below over primed bits, not as steps of the search.
    labeled.step_properties = None;
    let request = Request {
        input: &labeled,
        type_invariant: layout,
        order_by_path: false,
        single_partition: false,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    let plan = Plan {
        order_by_path: false,
        table_order: None,
        state_bit_limit: SEARCH_BIT_LIMIT,
    };
    let mut bound = bind::source_model(
        manager,
        &request,
        Box::<Orbit>::default(),
        &plan,
        limits,
        probe,
    )?;
    let permutations = permuted::prove(manager, &mut bound, &group, &mappings, limits, probe)?;
    let orbit = bound
        .dialect
        .as_any()
        .downcast_ref::<Orbit>()
        .ok_or_else(|| Error::Bug("orbit binder lost its dialect".to_owned()))?;
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(&ir, manager, &mut bound.model, orbit, limits, probe);
    let bits = cx.model.variables().collect::<Vec<_>>();
    let steps = step_properties(&mut cx, input, &bits)?;
    for generator in &group.generators {
        let rename = permutations
            .get(generator)
            .ok_or_else(|| Error::Bug("orbit generator outside its group".to_owned()))?;
        verify_roles(&mut cx, &orbit.initial.borrow(), &steps, &bits, rename)?;
    }
    let mut row = Row::new();
    row.insert("method", "finite-role-conjugacy")
        .insert("state_bits", u64::from(cx.model.width))
        .insert("initial_occurrences", cx.model.initial_generated.clone())
        .insert(
            "occurrence_partitions",
            cx.model.effects.values().copied().sum::<u64>(),
        )
        .insert("generators", group.generators.len())
        .insert(
            "invariants",
            Json::Array(
                cx.model
                    .properties
                    .iter()
                    .map(|(name, _)| Json::from(name.as_str()))
                    .collect(),
            ),
        )
        .insert(
            "step_properties",
            Json::Array(steps.iter().map(|(name, _)| Json::from(*name)).collect()),
        );
    bind::bound(manager, &mut bound, limits, probe)?;
    probe.stage("result");
    probe.event("result", &row);
    Ok(row)
}

fn step_properties<'a>(
    cx: &mut Cx<'_>,
    input: &'a SymbolicInput,
    bits: &[Bit],
) -> Result<Vec<(&'a str, Bdd)>, Error> {
    let current = cx.model.state.clone();
    let mut incoming = Assigned::new();
    for (name, value) in current.iter() {
        incoming.insert(*name, prime_value(cx, value, bits)?);
    }
    let properties = input
        .step_properties
        .as_deref()
        .ok_or_else(|| Error::refusal("'step_properties'"))?;
    properties
        .iter()
        .map(|property| {
            let Expr::StepBox { action, sub } = eval::node(cx.ir, property.expr)?.expr else {
                return Err(Error::refusal("unsupported bound step property"));
            };
            let value = eval::eval(cx, action, &Env::default(), &incoming)?;
            let enabled = dialect::boolean(cx, &value)?;
            let stutters = unchanged(cx, sub, &incoming)?;
            let predicate = cx.manager.or(&enabled, &stutters)?;
            Ok((property.name.as_str(), predicate))
        })
        .collect()
}

fn prime_value(cx: &mut Cx<'_>, value: &Value, bits: &[Bit]) -> Result<Value, Error> {
    cx.nested(|cx| match value {
        Value::Bool(node) => Ok(cx.manager.prime(node, bits)?.into()),
        Value::Atom(atom) => {
            let items = atom
                .0
                .iter()
                .map(|(key, node)| Ok((key.clone(), cx.manager.prime(node, bits)?)));
            Ok(items.collect::<Result<Atom, Error>>()?.into())
        }
        Value::Members(set) => {
            let items = set
                .items
                .iter()
                .map(|(key, node)| Ok((key.clone(), cx.manager.prime(node, bits)?)));
            Ok(items.collect::<Result<Members, Error>>()?.into())
        }
        Value::Function(function) => {
            let cells = function
                .0
                .iter()
                .map(|(key, cell)| Ok((key.clone(), prime_value(cx, cell, bits)?)));
            Ok(cells.collect::<Result<Function, Error>>()?.into())
        }
        _ => Err(Error::Bug(
            "unencoded state value in orbit proof".to_owned(),
        )),
    })
}

fn unchanged(cx: &mut Cx<'_>, sub: ExprId, incoming: &Assigned) -> Result<Bdd, Error> {
    cx.nested(|cx| match &eval::node(cx.ir, sub)?.expr {
        Expr::Def(def) => {
            let (body, env) = core::call(cx, *def, &[], &Env::default(), &Assigned::new())?;
            require(env.locals.is_empty(), "parameterized step subscript")?;
            unchanged(cx, body, incoming)
        }
        Expr::Tuple(terms) => {
            let mut same = cx.manager.constant(true);
            for term in terms {
                let equal = unchanged(cx, *term, incoming)?;
                same = cx.manager.and(&same, &equal)?;
            }
            Ok(same)
        }
        Expr::Var { var, primed: false } => {
            let current = core::var(cx, *var, false, incoming)?;
            let next = core::var(cx, *var, true, incoming)?;
            dialect::same(cx, &current, &next)
        }
        _ => Err(Error::refusal("expected variables in step subscript")),
    })
}

fn verify_roles(
    cx: &mut Cx<'_>,
    initial: &Occurrences,
    steps: &[(&str, Bdd)],
    bits: &[Bit],
    rename: &crate::model::Bits,
) -> Result<(), Error> {
    let current = rename
        .iter()
        .map(|(bit, node)| (*bit, node.clone()))
        .collect::<Vec<_>>();
    let mut permuted = Occurrences::new();
    for (cube, count) in initial {
        let image = cx.manager.compose(cube, &current)?;
        *permuted.entry(image).or_default() += count;
    }
    require(
        &permuted == initial,
        "asymmetric initial occurrence multiset",
    )?;
    let mut both = Vec::with_capacity(current.len() * 2);
    for (bit, value) in current {
        let next = cx.manager.prime(&value, bits)?;
        both.push((bit.current(), value));
        both.push((bit.next(), next));
    }
    for (name, predicate) in steps {
        let image = cx.manager.native_mut().compose(predicate, &both)?;
        require(
            image == *predicate,
            &format!("asymmetric step property {name}"),
        )?;
    }
    Ok(())
}
