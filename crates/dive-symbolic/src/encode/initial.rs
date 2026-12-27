//! The initial states, built as a predicate.

use super::Conjunct;
use crate::bdd::{Bdd, Bit};
use crate::branches::Call;
use crate::dialect;
use crate::error::{Error, require};
use crate::eval;
use crate::eval::core::call;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Enumeration, Value};
use dive_ir::{BuiltinOp, Expr, ExprId, JunctionKind, VarId};
use num_bigint::BigUint;

/// The most `Init` witnesses [`build_initial`] expands.
pub const INIT_LIMIT: usize = 100_000;

/// Builds the initial states from the witnesses of `Init`, each ground or
/// standing for a whole set of values. Base body of the
/// [`build_initial`](crate::dialect::Dialect::build_initial)
/// hook.
///
/// When the dialect allows it, outside refinement, an `Init` of the shape
/// [`initial_predicate`] reads with more initial states than
/// [`Limits::initial_predicate_above`](crate::Limits::initial_predicate_above)
/// is built as that predicate instead, with the same states and counts.
///
/// # Errors
///
/// The refusals `Init exceeds 100000 expanded witnesses`, `nonconstant Init
/// guard` and `nonground Init`, the walk's and the encoding's refusals, or
/// a stop.
pub fn build_initial(cx: &mut Cx<'_>, init: ExprId) -> Result<(), Error> {
    if cx.dialect.initial_predicate()
        && !cx.model.refining
        && let Some((initial, generated)) = initial_predicate(cx, init)?
    {
        cx.model.initial = initial;
        cx.model.initial_generated = generated;
        return Ok(());
    }
    let env = Env::default();
    let unassigned = Assigned::new();
    let call = Call {
        expr: init,
        env: &env,
        init: true,
        guard: cx.manager.constant(true),
        assigned: &unassigned,
        action_conjunct: false,
    };
    let mut index = 0_usize;
    dialect::branches(cx, &call, &mut |cx, guard, assignments| {
        require(index < INIT_LIMIT, "Init exceeds 100000 expanded witnesses")?;
        index += 1;
        if cx.manager.is_false(&guard) {
            return Ok(());
        }
        if cx.model.unexpanded.open > 0 {
            return record_unexpanded(cx, &guard, assignments);
        }
        require(cx.manager.is_true(&guard), "nonconstant Init guard")?;
        let bits = dialect::encode(cx, assignments, None)?;
        let mut point = Vec::with_capacity(bits.len());
        for (bit, value) in bits.iter() {
            let ground = cx.manager.is_true(value) || cx.manager.is_false(value);
            require(ground, "nonground Init")?;
            point.push((*bit, cx.manager.is_true(value)));
        }
        let cube = cx.manager.cube(&point)?;
        dialect::record_initial(cx, &cube)
    })
}

/// Adds a witness in which some variables hold a choice left unexpanded
/// over their own fields: the states where `guard` holds and every field
/// has its assigned value. The other variables follow from the choices, so
/// each state is one witness of the enumeration, and counts as one.
fn record_unexpanded(cx: &mut Cx<'_>, guard: &Bdd, assignments: &Assigned) -> Result<(), Error> {
    cx.model.unexpanded.guard = Some(guard.clone());
    let bits = dialect::encode(cx, assignments, None);
    cx.model.unexpanded.guard = None;
    let mut states = guard.clone();
    for (bit, value) in bits?.iter() {
        let current = cx.manager.current(*bit)?;
        let equal = cx.manager.equiv(&current, value)?;
        states = cx.manager.and(&states, &equal)?;
    }
    let bits: Vec<Bit> = cx.model.variables().collect();
    cx.model.initial_generated += cx.manager.sat_count(&states, &bits)?;
    cx.model.initial = cx.manager.or(&cx.model.initial, &states)?;
    Ok(())
}

/// Adds one ground `Init` witness. Base body of the
/// [`record_initial`](crate::dialect::Dialect::record_initial) hook.
///
/// # Errors
///
/// A stop.
pub fn record_initial(cx: &mut Cx<'_>, cube: &Bdd) -> Result<(), Error> {
    cx.model.initial = cx.manager.or(&cx.model.initial, cube)?;
    cx.model.initial_generated += 1_u32;
    Ok(())
}

/// One conjunct of a product-form `Init`: the set a variable ranges over,
/// or the one value it is given.
#[derive(Clone, Debug)]
pub enum Choice {
    /// `v \in S`: the value of `S`.
    Member(Value),
    /// `v = e`: the value of `e`.
    Equal(Value),
}

impl Choice {
    /// The scalars this conjunct offers, in enumeration order: every member
    /// of a set whose members are included unconditionally and enumerate
    /// once, or one scalar. `None` for anything else.
    #[must_use]
    pub fn scalars(&self, cx: &Cx<'_>) -> Option<Vec<Key>> {
        match self {
            Self::Member(Value::Members(set)) => {
                if set.enumeration == Enumeration::Unproved {
                    return None;
                }
                let mut keys = Vec::with_capacity(set.items.len());
                for (key, included) in set.items.iter() {
                    if cx.manager.is_false(included) {
                        continue;
                    }
                    if !cx.manager.is_true(included) {
                        return None;
                    }
                    keys.push(key.clone());
                }
                Some(keys)
            }
            Self::Equal(Value::Atom(atom)) => {
                let mut keys = atom.0.iter();
                match (keys.next(), keys.next()) {
                    (Some((key, when)), None) if cx.manager.is_true(when) => {
                        Some(vec![key.clone()])
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// `Init` as a product: a conjunction, read through definitions without
/// arguments, of exactly one `v \in S` or `v = e` per state variable, with
/// `S` and `e` evaluated; each conjunct's [`Choice::scalars`] with them.
/// `None` for any other shape, a conjunct whose values are not plain
/// scalars, a refusal on the way, or a product of at most
/// [`Limits::initial_predicate_above`](crate::Limits::initial_predicate_above)
/// states.
///
/// # Errors
///
/// A stop or a bug.
pub fn large_product(cx: &mut Cx<'_>, init: ExprId) -> Result<Option<Vec<Conjunct>>, Error> {
    let mut choices: OrderedMap<VarId, Choice> = OrderedMap::new();
    match product_conjuncts(cx, init, &mut choices) {
        Ok(true) => {}
        Ok(false) | Err(Error::Refusal(_) | Error::NeedsValuePermutation(_)) => return Ok(None),
        Err(error) => return Err(error),
    }
    if choices.len() != cx.model.names.len() {
        return Ok(None);
    }
    let mut product = BigUint::from(1_u8);
    let mut found = Vec::with_capacity(choices.len());
    for (var, choice) in choices.iter() {
        let Some(keys) = choice.scalars(cx) else {
            return Ok(None);
        };
        product *= keys.len();
        found.push((*var, choice.clone(), keys));
    }
    if product <= BigUint::from(cx.limits.initial_predicate_above) {
        return Ok(None);
    }
    Ok(Some(found))
}

/// `Init` as an exact predicate over the layout, with its generated count,
/// for a [`large_product`] whose every value is an alternative of its
/// variable's scalar field. `None` otherwise: [`build_initial`] then
/// enumerates as before.
///
/// Enumeration emits one witness per element of `S_1 x ... x S_n`, all
/// distinct, and counts each as generated, as TLC does. So the generated
/// count is the product of the sizes, and the predicate holds on exactly
/// those states.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] when the predicate's state count is not the
/// product.
pub fn initial_predicate(cx: &mut Cx<'_>, init: ExprId) -> Result<Option<(Bdd, BigUint)>, Error> {
    let Some(choices) = large_product(cx, init)? else {
        return Ok(None);
    };
    let mut product = BigUint::from(1_u8);
    let mut terms = Vec::with_capacity(choices.len());
    for (var, choice, keys) in &choices {
        let Some(Value::Atom(state)) = cx.model.state.get(var).cloned() else {
            return Ok(None);
        };
        if !keys.iter().all(|key| state.0.contains_key(key)) {
            return Ok(None);
        }
        let state = Value::Atom(state);
        let term = match choice {
            Choice::Member(set) => ops::contains(cx, &state, set),
            Choice::Equal(value) => dialect::same(cx, &state, value),
        };
        let term = match term {
            Ok(term) => term,
            Err(Error::Refusal(_) | Error::NeedsValuePermutation(_)) => return Ok(None),
            Err(error) => return Err(error),
        };
        product *= keys.len();
        terms.push(term);
    }
    let initial = cx.manager.conjunction(&terms)?;
    let bits: Vec<Bit> = cx.model.variables().collect();
    let states = cx.manager.sat_count(&initial, &bits)?;
    if states != product {
        return Err(Error::Bug(format!(
            "Init predicate holds on {states} states, not its product {product}"
        )));
    }
    Ok(Some((initial, product)))
}

/// Adds the conjuncts of `expr` to `choices`; `false` when one is not
/// `v \in S` or `v = e` on an unprimed variable bound nowhere else.
pub(super) fn product_conjuncts(
    cx: &mut Cx<'_>,
    expr: ExprId,
    choices: &mut OrderedMap<VarId, Choice>,
) -> Result<bool, Error> {
    cx.nested(|cx| {
        let ir = cx.ir;
        match &eval::node(ir, expr)?.expr {
            Expr::Def(def) => {
                let (body, _) = call(cx, *def, &[], &Env::default(), &Assigned::new())?;
                product_conjuncts(cx, body, choices)
            }
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => {
                for &item in items {
                    if !product_conjuncts(cx, item, choices)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Expr::Builtin {
                op: op @ (BuiltinOp::In | BuiltinOp::Eq),
                args,
            } => {
                let &[lhs, rhs] = &**args else {
                    return Ok(false);
                };
                let &Expr::Var { var, primed: false } = &eval::node(ir, lhs)?.expr else {
                    return Ok(false);
                };
                if choices.contains_key(&var) {
                    return Ok(false);
                }
                let env = Env::default();
                let assigned = Assigned::new();
                let choice = if *op == BuiltinOp::In {
                    Choice::Member(dialect::member_domain(cx, rhs, &env, &assigned)?)
                } else {
                    Choice::Equal(eval::eval(cx, rhs, &env, &assigned)?)
                };
                choices.insert(var, choice);
                Ok(true)
            }
            _ => Ok(false),
        }
    })
}
