//! Reading the finite layout from the type invariant.
//!
//! The layout invariant is a conjunction, through definitions without
//! arguments, of `x \in S` and `x \subseteq S` with `x` an unprimed state
//! variable. Each conjunct bounds one variable; every variable needs exactly
//! one bound.
//!
//! A bound `S` may read variables bounded earlier in the conjunction, as in
//! `n \in 0..2 /\ m \in 0..n`. The variable's layout is then the join of
//! `S` over every combination of those variables' bounds: a superset of the
//! values the type invariant admits. The layout only sizes the encoding;
//! every configured invariant, the type invariant included, is still
//! checked as a property, so nothing is assumed from it (#1638).
//!
//! Under `SYMMETRY`, where no layout is inferred from `Init`, an invariant
//! such as `Inv == TypeOK /\ Safe` declares the bounds among its conjuncts
//! when no invariant consists of bounds alone.
//!
//! Ported from `scripts/symbolic/engine.py` (`layout_expression`,
//! `layout_types`, `infer_types`, `complete_layout`), with its refusals in
//! its order.

use std::collections::BTreeSet;

use dive_ir::{BuiltinOp, Expr, ExprId, JunctionKind};

use dive_ir::VarId;

use crate::dialect;
use crate::error::{Error, require};
use crate::eval;
use crate::eval::core::call;
use crate::model::{Assigned, Cx, Env, Types};
use crate::ops;
use crate::property::infer::join_layout;
use crate::value::{Members, Value};

/// The prefix of the evaluator's refusal of a state read in a layout bound.
const UNBOUND: &str = "unbound state read in Init or layout: ";

/// The most combinations of earlier bounds a dependent bound is read under.
const DEPENDENT_LIMIT: u128 = 100_000;

/// The body of the configured invariant named `name`. Base body of the
/// [`layout_expression`](crate::dialect::Dialect::layout_expression) hook.
///
/// # Errors
///
/// A refusal unless exactly one configured invariant has that name.
pub fn layout_expression(cx: &mut Cx<'_>, name: &str) -> Result<ExprId, Error> {
    let mut decls = cx
        .model
        .doc
        .invariants
        .iter()
        .filter(|invariant| invariant.name == name);
    match (decls.next(), decls.next()) {
        (Some(invariant), None) => Ok(invariant.expr),
        _ => Err(Error::refusal(format!(
            "expected a configured finite layout invariant named {name}"
        ))),
    }
}

/// The finite bound of every state variable. Base body of the
/// [`layout_types`](crate::dialect::Dialect::layout_types) hook.
///
/// Without a name the layout is the configured invariant named
/// [`DEFAULT_TYPE_INVARIANT`] when there is one. Otherwise it is the first
/// configured invariant, in configuration order, that declares a finite
/// bound for every state variable ([`infer_types`]); its name is kept in
/// the model's `layout_name`. An invariant whose bounds do not read is
/// passed over.
///
/// [`DEFAULT_TYPE_INVARIANT`]: crate::session::DEFAULT_TYPE_INVARIANT
///
/// # Errors
///
/// The refusals of [`layout_expression`] and [`infer_types`], or, without a
/// name, [`Error::NoLayout`] when no invariant declares a layout.
pub fn layout_types(cx: &mut Cx<'_>, name: Option<&str>) -> Result<Types, Error> {
    let default = crate::session::DEFAULT_TYPE_INVARIANT;
    let named = name.or_else(|| {
        cx.model
            .doc
            .invariants
            .iter()
            .any(|invariant| invariant.name == default)
            .then_some(default)
    });
    if let Some(name) = named {
        let role = dialect::layout_expression(cx, name)?;
        return infer_types(cx, role);
    }
    let candidates: Vec<(String, ExprId)> = cx
        .model
        .doc
        .invariants
        .iter()
        .map(|invariant| (invariant.name.clone(), invariant.expr))
        .collect();
    // A compound bound can request a second bind that permutes values.
    // Remember that request while trying any later index-only layouts.
    let mut retry = None;
    // A bind that permutes values reads the document without its symmetry.
    let symmetric = cx.model.doc.symmetry.is_some()
        || cx
            .dialect
            .as_any()
            .is::<crate::symmetry::permuted::Permuted>();
    let passes: &[Conjuncts] = if symmetric {
        &[Conjuncts::Bounds, Conjuncts::Any]
    } else {
        &[Conjuncts::Bounds]
    };
    for &conjuncts in passes {
        for (candidate, role) in &candidates {
            match read_types(cx, *role, conjuncts) {
                Ok(types) => {
                    cx.model.layout_name = Some(candidate.clone());
                    return Ok(types);
                }
                Err(error @ Error::NeedsValuePermutation(_)) => {
                    retry.get_or_insert(error);
                }
                Err(error) if error.is_unsupported() => {}
                Err(error) => return Err(error),
            }
        }
    }
    if let Some(error) = retry {
        return Err(error);
    }
    Err(Error::NoLayout(format!(
        "expected a configured finite layout invariant named {default}"
    )))
}

/// The bounds a conjunction of `x \in S` and `x \subseteq S` declares, in
/// declaration order, completed by the
/// [`complete_layout`](crate::dialect::Dialect::complete_layout) hook.
///
/// # Errors
///
/// A refusal of any other conjunct, of a bound on something other than an
/// unprimed state variable, of a second bound on one variable, the bounds'
/// evaluation refusals, and the hook's refusal.
pub fn infer_types(cx: &mut Cx<'_>, role: ExprId) -> Result<Types, Error> {
    read_types(cx, role, Conjuncts::Bounds)
}

/// Which conjuncts a layout is read from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Conjuncts {
    /// Every conjunct is a bound; another one is refused.
    Bounds,
    /// A conjunct that gives no bound is left out. A later bound of a
    /// variable is too.
    Any,
}

fn read_types(cx: &mut Cx<'_>, role: ExprId, conjuncts: Conjuncts) -> Result<Types, Error> {
    let mut found = Types::new();
    visit(cx, role, &mut found, conjuncts)?;
    dialect::complete_layout(cx, &mut found)?;
    Ok(found)
}

/// Adds the bounds `expr` declares to `found`.
fn visit(
    cx: &mut Cx<'_>,
    expr: ExprId,
    found: &mut Types,
    conjuncts: Conjuncts,
) -> Result<(), Error> {
    cx.nested(|cx| {
        let ir = cx.ir;
        match &eval::node(ir, expr)?.expr {
            Expr::Def(def) => {
                // A definition without arguments binds nothing, so the
                // engine's "parameterized layout" check always passes.
                let (body, _) = call(cx, *def, &[], &Env::default(), &Assigned::new())?;
                visit(cx, body, found, conjuncts)
            }
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => {
                for &item in items {
                    match visit(cx, item, found, conjuncts) {
                        Err(Error::Refusal(_)) if conjuncts == Conjuncts::Any => {}
                        read => read?,
                    }
                }
                Ok(())
            }
            Expr::Builtin {
                op: op @ (BuiltinOp::In | BuiltinOp::Subseteq),
                args,
            } => {
                // Python's unpacking error, for an operand count the
                // exporter never writes.
                let &[lhs, rhs] = &**args else {
                    return Err(Error::refusal(if args.len() < 2 {
                        format!(
                            "not enough values to unpack (expected 2, got {})",
                            args.len()
                        )
                    } else {
                        "too many values to unpack (expected 2)".to_owned()
                    }));
                };
                let var = match &eval::node(ir, lhs)?.expr {
                    Expr::Var { var, primed: false } => *var,
                    _ => return Err(Error::refusal("expected a state variable in layout")),
                };
                let name = cx.model.names.get(var.index()).cloned().ok_or_else(|| {
                    Error::Bug(format!("state variable {} is outside the document", var.0))
                })?;
                require(
                    !found.contains_key(&var),
                    &format!("duplicate type declaration {name}"),
                )?;
                let bound = bound_over(cx, rhs, found)?;
                let bound = if *op == BuiltinOp::Subseteq {
                    Value::powerset(bound)
                } else {
                    bound
                };
                // Both x \subseteq S and x \in SUBSET S need the same
                // individual record keys for the membership bits.
                let bound = match &bound {
                    Value::PowerSet(set) => eval::records::record_choices(cx, &set.domain)?
                        .map_or(bound, Value::powerset),
                    _ => bound,
                };
                found.insert(var, bound);
                Ok(())
            }
            _ => Err(Error::refusal("expected a finite type declaration")),
        }
    })
}

/// The bound `rhs` declares. A bound that reads no state variable is its
/// value. One that reads variables bounded earlier is read under every
/// combination of their bounds' members, the first read variable varying
/// slowest, and the values are joined.
///
/// # Errors
///
/// The evaluator's refusal of a read of a variable not bounded earlier,
/// the refusals `layout bound
/// reads <x> outside a constant set of scalars` (the `nonconstant domain`
/// case), `layout bound reads more than 100000 states`, `state-dependent
/// layout bound with a nonconstant member`, `state-dependent layout bound
/// of an unsupported kind`, those of [`join_layout`], and the bound's
/// evaluation refusals.
fn bound_over(cx: &mut Cx<'_>, rhs: ExprId, found: &Types) -> Result<Value, Error> {
    let mut reads: Vec<VarId> = Vec::new();
    loop {
        let result = if reads.is_empty() {
            eval::eval(cx, rhs, &Env::default(), &Assigned::new())
        } else {
            dependent(cx, rhs, found, &reads)
        };
        let Err(Error::Refusal(reason)) = &result else {
            return result;
        };
        let Some(name) = reason.strip_prefix(UNBOUND) else {
            return result;
        };
        let name = name.to_owned();
        let index = cx.model.names.iter().position(|known| *known == name);
        let var = index
            .and_then(|index| u32::try_from(index).ok())
            .map(VarId)
            .filter(|var| found.contains_key(var) && !reads.contains(var));
        let Some(var) = var else {
            // A variable bounded later, or the bounded variable itself:
            // the evaluator's refusal stands.
            return result;
        };
        reads.push(var);
    }
}

/// [`bound_over`] for a bound that reads `reads`.
fn dependent(cx: &mut Cx<'_>, rhs: ExprId, found: &Types, reads: &[VarId]) -> Result<Value, Error> {
    let mut domains = Vec::with_capacity(reads.len());
    for var in reads {
        let bound = found
            .get(var)
            .ok_or_else(|| Error::Bug("a read layout variable without its bound".to_owned()))?;
        let keys = dialect::static_set(cx, bound).map_err(|error| match error {
            Error::Refusal(_) => Error::refusal(format!(
                "layout bound reads {} outside a constant set of scalars",
                cx.model.names.get(var.index()).map_or("?", String::as_str)
            )),
            other => other,
        })?;
        domains.push(keys);
    }
    let total = domains.iter().fold(1_u128, |product, keys| {
        product.saturating_mul(u128::try_from(keys.len()).unwrap_or(u128::MAX))
    });
    require(
        total <= DEPENDENT_LIMIT,
        "layout bound reads more than 100000 states",
    )?;
    if total == 0 {
        // An empty earlier bound admits no state: no value is needed.
        return Ok(Members::default().into());
    }
    let mut positions = vec![0_usize; domains.len()];
    let mut joined: Option<Value> = None;
    loop {
        let mut assigned = Assigned::new();
        for ((var, keys), &position) in reads.iter().zip(&domains).zip(&positions) {
            let key = keys
                .get(position)
                .ok_or_else(|| Error::Bug("a binding outside its domain".to_owned()))?;
            assigned.insert(*var, ops::atom(cx, key)?);
        }
        let value = eval::eval(cx, rhs, &Env::default(), &assigned)?;
        let value = ground(cx, &value)?;
        joined = Some(match joined {
            Some(known) => join_layout(cx, &known, &value)?,
            None => value,
        });
        let mut index = positions.len();
        loop {
            if index == 0 {
                return joined.ok_or_else(|| Error::Bug("an empty join".to_owned()));
            }
            index -= 1;
            positions[index] += 1;
            if positions[index] < domains[index].len() {
                break;
            }
            positions[index] = 0;
        }
    }
}

/// `value` with every member that is absent dropped, so that a join is the
/// union of the members that are present.
fn ground(cx: &mut Cx<'_>, value: &Value) -> Result<Value, Error> {
    match value {
        Value::Members(members) => {
            let mut items = Vec::with_capacity(members.items.len());
            for (key, present) in members.items.iter() {
                if cx.manager.is_true(present) {
                    items.push((key.clone(), present.clone()));
                } else {
                    require(
                        cx.manager.is_false(present),
                        "state-dependent layout bound with a nonconstant member",
                    )?;
                }
            }
            Ok(items.into_iter().collect::<Members>().into())
        }
        Value::FunctionSpace(space) => {
            let domain = ground(cx, &space.domain)?;
            let codomain = ground(cx, &space.codomain)?;
            Ok(Value::function_space(domain, codomain))
        }
        Value::PowerSet(set) => Ok(Value::powerset(ground(cx, &set.domain)?)),
        _ => Err(Error::refusal(
            "state-dependent layout bound of an unsupported kind",
        )),
    }
}

/// Requires one bound for every state variable. Base body of the
/// [`complete_layout`](crate::dialect::Dialect::complete_layout) hook.
///
/// # Errors
///
/// A refusal unless the bound variables are exactly the state variables.
pub fn complete_layout(cx: &mut Cx<'_>, found: &mut Types) -> Result<(), Error> {
    let bound: BTreeSet<usize> = found.keys().map(|var| var.index()).collect();
    let width = cx.model.names.len();
    require(
        bound.len() == width && bound.iter().all(|&var| var < width),
        "need one finite bound for every state variable",
    )
}
