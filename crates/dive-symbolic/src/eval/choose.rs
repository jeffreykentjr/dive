//! `CHOOSE x \in S : P` over a finite set of scalars.
//!
//! Core walks `S` in the run's value order and takes the first member that
//! satisfies `P` (`eval_choose` in `dive-eval`), so in each state the result
//! is the least member, in that order, for which `P` holds. Over the layout
//! that is one guarded scalar: candidate `k` under `m_k /\ P_k` and no
//! earlier candidate's `m_j /\ P_j`, where `m_k` is the states in which `k`
//! is a member of `S` and `P_k` is `P` with `x` bound to `k`.
//!
//! The order is ported for one kind of member at a time: integers
//! numerically, `FALSE` before `TRUE`, and strings or model values by their
//! UTF-8 bytes. Under the TLC profile names follow TLC's intern order, which
//! is not ported, so a choice between two names is refused.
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

/// The kinds of member whose order is ported.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Integer,
    Boolean,
    String,
    Model,
}

pub(super) fn kind(key: &Key) -> Option<Kind> {
    match key {
        Key::Int(_) | Key::BigInt(_) => Some(Kind::Integer),
        Key::Bool(_) => Some(Kind::Boolean),
        Key::Str(_) => Some(Kind::String),
        Key::Model(_) => Some(Kind::Model),
        Key::Record(_) | Key::Tuple(_) | Key::Subset(_) | Key::Padding(_) => None,
    }
}

fn integer(key: &Key) -> Option<BigInt> {
    match key {
        Key::Int(value) => Some(BigInt::from(*value)),
        Key::BigInt(value) => Some(value.clone()),
        _ => None,
    }
}

/// Core's order on two members of one kind.
pub(super) fn order(left: &Key, right: &Key) -> Ordering {
    match (left, right) {
        (Key::Bool(a), Key::Bool(b)) => a.cmp(b),
        (Key::Str(a), Key::Str(b)) | (Key::Model(a), Key::Model(b)) => {
            a.as_bytes().cmp(b.as_bytes())
        }
        _ => integer(left).cmp(&integer(right)),
    }
}

/// `CHOOSE x \in S : P` (`Quant` of kind `Choose`).
///
/// # Errors
///
/// The refusals `unbounded or tuple CHOOSE`, [`SPARE`], [`KINDS`],
/// [`INTERN_ORDER`] and [`NO_WITNESS`], the binder's and the body's refusals, and a stop.
pub fn choose(
    cx: &mut Cx<'_>,
    bounds: &[Bound],
    body: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    require(
        bounds
            .iter()
            .all(|bound| !bound.tuple && bound.domain.is_some()),
        "unbounded or tuple CHOOSE",
    )?;
    let binder = Binder {
        bounds,
        multiple: false,
        known_domains: None,
    };
    let mut candidates: Vec<(Key, Bdd)> = Vec::new();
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
            // A spare code of a layout field is no value. It is a member only in
            // states outside the layout's valid codes, which no search reaches;
            // one that is a member in a valid state is refused.
            if key.is_padding() {
                let legal = branches::legal_codes(cx)?;
                let valid = cx.manager.and(&member, &legal)?;
                return require(cx.manager.is_false(&valid), SPARE);
            }
            let value = super::eval(cx, body, scope, assigned)?;
            let holds = dialect::boolean(cx, &value)?;
            if !cx.manager.is_false(&member) {
                let satisfied = cx.manager.and(&member, &holds)?;
                candidates.push((key.clone(), satisfied));
            }
            Ok(())
        },
    )?;
    let mut kinds = candidates.iter().map(|(key, _)| kind(key));
    let first = kinds.next().flatten();
    require(
        candidates.is_empty() || (first.is_some() && kinds.all(|other| other == first)),
        KINDS,
    )?;
    require(
        cx.model.doc.profile != Profile::Tlc
            || !matches!(first, Some(Kind::String | Kind::Model))
            || candidates.len() <= 1,
        INTERN_ORDER,
    )?;
    candidates.sort_by(|(left, _), (right, _)| order(left, right));
    let mut result: OrderedMap<Key, Bdd> = OrderedMap::new();
    let mut taken = cx.manager.constant(false);
    for (key, satisfied) in candidates {
        let untaken = cx.manager.not(&taken)?;
        let chosen = cx.manager.and(&satisfied, &untaken)?;
        if !cx.manager.is_false(&chosen) {
            result.insert(key, chosen);
        }
        taken = cx.manager.or(&taken, &satisfied)?;
    }
    let mut none = cx.manager.not(&taken)?;
    if let Some(path) = cx.model.choose_guard.clone() {
        none = cx.manager.and(&none, &path)?;
    }
    if !cx.manager.is_false(&none) {
        let legal = branches::legal_codes(cx)?;
        none = cx.manager.and(&none, &legal)?;
    }
    // Under the evaluation context too, as every partial operator: a
    // choice in a `LET` definition that can fail is read at each use.
    crate::ops::partial(cx, &none, NO_WITNESS)?;
    Ok(Atom(result).into())
}
