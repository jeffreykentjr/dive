//! `CHOOSE x \in S : P` over a finite set.
//!
//! Core walks `S` in the run's value order and takes the first member that
//! satisfies `P` (`eval_choose` in `dive-eval`), so in each state the result
//! is the least member, in that order, for which `P` holds. Over the layout
//! that is one guarded scalar: candidate `k` under `m_k /\ P_k` and no
//! earlier candidate's `m_j /\ P_j`, where `m_k` is the states in which `k`
//! is a member of `S` and `P_k` is `P` with `x` bound to `k`.
//!
//! The order is Core's, among members of one kind: integers numerically,
//! `FALSE` before `TRUE`, strings or model values by their UTF-8 bytes, sets
//! by size and then members, tuples by length and then components, and
//! records by size, field names and then values. Under the TLC profile names
//! follow TLC's intern order, which is not ported, so a choice whose order
//! depends on it is refused.
//!
//! A spare code of a layout field is a member of `S` only in states outside
//! the layout's valid codes, which no search reaches, so it is no candidate.
//!
//! Where no member satisfies `P`, Core stops with an evaluation error. The
//! choice is refused unless no such state is one in which Core evaluates
//! it: [`Model::choose_guard`](crate::model::Model::choose_guard), the path
//! condition of the assignment whose right side is being read, and the
//! evaluation context ([`crate::ops::partial`]). A `LET` value whose
//! eager reading meets a missing witness is read where it is used, under
//! that use's context ([`crate::eval::comprehension::let_scope`]). A dialect that checks partial operators against the
//! states it reaches records those states instead ([`crate::ops::reached`]).
//!
//! Ported from `scripts/symbolic/engine.py` (`choose`). Refusals carry its
//! text and come in its order: the binder, then the domain and every
//! binding's body, then the kinds, then the missing witness.

use std::cmp::Ordering;

use dive_ir::{Bound, ExprId};
use num_bigint::BigInt;

use crate::bdd::Bdd;
use crate::branches;
use crate::dialect::{self, Binder};
use crate::error::{Error, require};
use crate::input::Profile;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Value};

/// The refusal of a state in which no member satisfies the predicate.
pub const NO_WITNESS: &str = "CHOOSE with no element satisfying its predicate";

/// The refusal of members whose order is not ported.
pub const KINDS: &str = "CHOOSE over members of more than one scalar kind";

/// The refusal of a spare layout code that is a member in a valid state.
pub const SPARE: &str = "CHOOSE over a spare layout code";

/// The refusal of a choice between names under the TLC profile.
pub const INTERN_ORDER: &str = "CHOOSE over names in TLC's intern order";

fn integer(key: &Key) -> Option<BigInt> {
    match key {
        Key::Int(value) => Some(BigInt::from(*value)),
        Key::BigInt(value) => Some(value.clone()),
        _ => None,
    }
}

/// What the comparisons of one choice met that leaves their order unused.
#[derive(Default)]
pub(super) struct Met {
    /// Two kinds of value, which TLA+ does not order.
    pub(super) kinds: bool,
    /// Names whose order under the TLC profile is its intern order.
    pub(super) names: bool,
}

/// Core's place of a value's kind (`dive_value::Value::cmp_with`).
fn rank(key: &Key) -> u8 {
    match key {
        Key::Model(_) => 0,
        Key::Bool(_) => 1,
        Key::Int(_) | Key::BigInt(_) => 2,
        Key::Str(_) => 3,
        Key::Subset(_) => 4,
        Key::Tuple(_) | Key::Record(_) => 5,
        Key::Padding(_) => 6,
    }
}

/// Lexicographic [`compare`] of two equally long lists.
fn each<'a>(pairs: impl Iterator<Item = (&'a Key, &'a Key)>, met: &mut Met) -> Ordering {
    pairs
        .map(|(left, right)| compare(left, right, met))
        .find(|&ordering| ordering != Ordering::Equal)
        .unwrap_or(Ordering::Equal)
}

/// Core's canonical order: sets by size and then by their members in order,
/// tuples by length and then by components, records by size, then field
/// names, then values.
pub(super) fn compare(left: &Key, right: &Key, met: &mut Met) -> Ordering {
    match (left, right) {
        (Key::Bool(a), Key::Bool(b)) => a.cmp(b),
        (Key::Str(a), Key::Str(b)) | (Key::Model(a), Key::Model(b)) => {
            met.names |= a != b;
            a.as_bytes().cmp(b.as_bytes())
        }
        (Key::Int(_) | Key::BigInt(_), Key::Int(_) | Key::BigInt(_)) => {
            integer(left).cmp(&integer(right))
        }
        (Key::Tuple(a), Key::Tuple(b)) => a
            .len()
            .cmp(&b.len())
            .then_with(|| each(a.iter().zip(b), met)),
        (Key::Record(a), Key::Record(b)) => a.len().cmp(&b.len()).then_with(|| {
            let names = a
                .iter()
                .map(|(name, _)| name)
                .cmp(b.iter().map(|(name, _)| name));
            // TLC orders the fields themselves by its intern order.
            met.names |= a.len() > 1 || names != Ordering::Equal;
            names.then_with(|| each(a.iter().zip(b).map(|((_, a), (_, b))| (a, b)), met))
        }),
        (Key::Subset(a), Key::Subset(b)) => a.len().cmp(&b.len()).then_with(|| {
            let mut a: Vec<&Key> = a.iter().collect();
            let mut b: Vec<&Key> = b.iter().collect();
            a.sort_by(|left, right| compare(left, right, met));
            b.sort_by(|left, right| compare(left, right, met));
            each(a.into_iter().zip(b), met)
        }),
        _ => {
            met.kinds = true;
            rank(left).cmp(&rank(right))
        }
    }
}

/// `CHOOSE x \in S : P` or `CHOOSE <<x, y>> \in S : P` (`Quant` of kind
/// `Choose`).
///
/// # Errors
///
/// The refusals `unbounded CHOOSE`, [`SPARE`], [`KINDS`],
/// [`INTERN_ORDER`] and [`NO_WITNESS`], the binder's and the body's refusals, and a stop.
pub fn choose(
    cx: &mut Cx<'_>,
    bounds: &[Bound],
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    if bounds.iter().any(|bound| bound.domain.is_none()) {
        unbounded(cx, "unbounded CHOOSE")?;
        return Ok(Atom(OrderedMap::new()).into());
    }
    let binder = Binder {
        bounds,
        multiple: false,
        known_domains: None,
        by_value: true,
    };
    let mut candidates: Vec<(Key, Bdd)> = Vec::new();
    // The candidates that are functions, whose key is only their place.
    let mut functions: OrderedMap<Key, Value> = OrderedMap::new();
    dialect::bindings(
        cx,
        &binder,
        env,
        assigned,
        &mut |cx, keys, member, scope| {
            let [key] = keys else {
                return Err(Error::Bug(
                    "a single-variable binder bound several keys".to_owned(),
                ));
            };
            // A spare code of a layout field is no value, and neither is a
            // record or tuple that holds one. It is a member only in states outside the layout's valid codes, which no search reaches;
            // one that is a member in a valid state is refused.
            if key.holds_padding() {
                let legal = branches::legal_codes(cx)?;
                let valid = cx.manager.and(&member, &legal)?;
                return require(cx.manager.is_false(&valid), SPARE);
            }
            let value = super::eval(cx, body, scope, assigned)?;
            let holds = dialect::boolean(cx, &value)?;
            if !cx.manager.is_false(&member) {
                let satisfied = cx.manager.and(&member, &holds)?;
                if let [bound] = bounds
                    && let [slot] = *bound.vars
                    && let Some(function @ Value::Function(_)) = scope.locals.get(&slot)
                    && super::functions::is_place(key)
                {
                    functions.insert(key.clone(), function.clone());
                }
                candidates.push((key.clone(), satisfied));
            }
            Ok(())
        },
    )?;
    if candidates.iter().any(|(k, _)| ops::typed_model(k)) {
        ops::comparable([candidates.iter().map(|(k, _)| k)])?;
    }
    let of_sets = candidates
        .iter()
        .any(|(key, _)| matches!(key, Key::Subset(_)));
    let mut met = Met::default();
    candidates.sort_by(|(left, _), (right, _)| compare(left, right, &mut met));
    // Functions compare argument by argument, in the order of their domain.
    for (key, _) in candidates
        .iter()
        .filter(|(key, _)| functions.contains_key(key))
    {
        if let Key::Tuple(parts) = key
            && let Some(Key::Tuple(domain)) = parts.first()
        {
            domain
                .clone()
                .sort_by(|left, right| compare(left, right, &mut met));
        }
    }
    require(!met.kinds, KINDS)?;
    require(
        cx.model.doc.profile != Profile::Tlc || !met.names,
        INTERN_ORDER,
    )?;
    let mut result: OrderedMap<Key, Bdd> = OrderedMap::new();
    let mut taken = cx.manager.constant(false);
    for (key, satisfied) in candidates {
        let untaken = cx.manager.not(&taken)?;
        let chosen = cx.manager.and(&satisfied, &untaken)?;
        if !cx.manager.is_false(&chosen) {
            let chosen = match result.get(&key) {
                Some(before) => cx.manager.or(before, &chosen)?,
                None => chosen,
            };
            result.insert(key, chosen);
        }
        taken = cx.manager.or(&taken, &satisfied)?;
    }
    let none = cx.manager.not(&taken)?;
    without_value(cx, none, NO_WITNESS)?;
    if !functions.is_empty() {
        return chosen_function(cx, &result, &functions);
    }
    // In a dead context nothing may be chosen. That leaves no value rather
    // than the empty set, which an integer or tuple operator would refuse.
    if result.is_empty() && !of_sets {
        return Ok(Atom(result).into());
    }
    crate::eval::families::sets::set_operand(cx, Atom(result).into())
}

/// A `CHOOSE`, `\A` or `\E` without a domain: TLC has no value for it in any
/// state, so it is refused as `reason` wherever a search reads it.
///
/// # Errors
///
/// The refusal `reason`; a stop.
pub(crate) fn unbounded(cx: &mut Cx<'_>, reason: &str) -> Result<(), Error> {
    let everywhere = cx.manager.constant(true);
    without_value(cx, everywhere, reason)
}

/// Refuses `reason` where an expression has no value, in the states `none`.
fn without_value(cx: &mut Cx<'_>, mut none: Bdd, reason: &str) -> Result<(), Error> {
    if let Some(path) = cx.model.choose_guard.clone() {
        none = cx.manager.and(&none, &path)?;
    }
    if !cx.manager.is_false(&none) {
        let legal = branches::legal_codes(cx)?;
        none = cx.manager.and(&none, &legal)?;
    }
    // Under the evaluation context too, as every partial operator: a
    // choice in a `LET` definition that can fail is read at each use.
    crate::ops::partial(cx, &none, reason)
}

/// The function that is chosen in each state: `result` gives the place of
/// each and where it is chosen. Where none is, as outside the evaluation
/// context, any of them will do.
fn chosen_function(
    cx: &mut Cx<'_>,
    result: &OrderedMap<Key, Bdd>,
    functions: &OrderedMap<Key, Value>,
) -> Result<Value, Error> {
    let mut chosen: Option<Value> = None;
    for (key, when) in result.iter() {
        let Some(function) = functions.get(key) else {
            return Err(Error::refusal(KINDS));
        };
        chosen = Some(match chosen {
            None => function.clone(),
            Some(before) => ops::select_branch(cx, when, function, &before)?,
        });
    }
    chosen.ok_or_else(|| Error::refusal("CHOOSE of a function that no state takes"))
}
