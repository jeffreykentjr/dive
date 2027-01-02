//! Literals and the comparison helpers of the value model.
//!
//! Everything here is a method of the Python `SourceModel` that works on
//! values without looking at an expression: reading a configured value,
//! taking the ground key of an atom, equality, subset, membership, `IF`
//! selection and the bridges between a Boolean expression and a
//! Boolean-valued scalar.
//!
//! Ported from `scripts/symbolic/engine.py` (`atom`, `literal`, `key`,
//! `static_set`, `boolean`, `boolean_atom`, `comparable`, `same`, `subset`,
//! `contains`, `select`, `bound_value`, `integer`). Refusals carry the Python
//! engine's text and come in its order. Where the Python method calls one a
//! subclass overrides (`same`, `boolean`, `static_set`), the port calls
//! the [`dialect`] function, so a dialect's hook also sees the members of a
//! compound value.
//!
//! A configured value arrives as JSON, and two malformed shapes that the
//! Python engine meets by accident are refused by name instead: a model
//! value whose name is not a string and a set whose members are not a list
//! are both an `unsupported configuration value`.

mod integers;
mod literal;
mod powerset;
pub use integers::ENGINE_BITS;
pub use integers::OUTSIDE_ENGINE;
pub use integers::OUTSIDE_TLC;
pub use integers::integer;
pub use literal::literal;
pub use powerset::SUBSET_ALPHABET;
#[cfg(test)]
pub(crate) use powerset::combinations;
pub use powerset::subset_choices;

use std::collections::HashMap;

use crate::bdd::{Bdd, Bit};
use crate::dialect;
use crate::error::{Error, require};
use crate::eval::families::sets::set_operand;
use crate::eval::{functions, records, sparse, structural};
use crate::input::Profile;
use crate::limits::ALTERNATIVES;
use crate::model::{Cx, Deferred};
use crate::ordered::OrderedMap;
use crate::pyrepr::{self, Key};
use crate::value::{Atom, Enumeration, Function, Members, Value};

/// The value that is exactly `key`.
///
/// The key of a set ([`Key::Subset`]) stands for that set, so a bound
/// element of a set of sets is the set itself, with a unique enumeration.
///
/// # Errors
///
/// None; the hook's signature.
pub fn atom(cx: &mut Cx<'_>, key: &Key) -> Result<Value, Error> {
    Ok(key_value(cx, key))
}

/// Decode a key in a binder or a record field. A subset key denotes the
/// set itself, so a record chosen from a set can compare with its literal.
fn key_value(cx: &Cx<'_>, key: &Key) -> Value {
    let truth = cx.manager.constant(true);
    match key {
        Key::Subset(members) => Members::new(
            members.iter().map(|member| (member.clone(), truth.clone())),
            Enumeration::Unique,
        )
        .into(),
        _ => Atom::from_iter([(key.clone(), truth)]).into(),
    }
}

/// Refuses `reason` for a partial operator whose bad alternative holds
/// under `guard`, when TLC can reach it: where `guard` meets the
/// evaluation context ([`Cx::context`]). Outside the context TLC never
/// evaluates the operator there, and the caller drops the alternative.
///
/// # Errors
///
/// The refusal `reason`; a stop.
pub fn partial(cx: &mut Cx<'_>, guard: &Bdd, reason: &str) -> Result<(), Error> {
    let live = match cx.context.clone() {
        Some(context) => cx.manager.and(guard, &context)?,
        None => guard.clone(),
    };
    reached(cx, &live, reason)
}

/// Refuses `reason` where a partial operator fails, in the states `bad`,
/// unless the formula being read is recorded for a check against the
/// states the search reaches
/// ([`Model::deferring`](crate::model::Model::deferring)). Then `bad`, projected
/// onto the current state, joins the recorded states of `reason`: a state
/// is bad when any alternative TLC evaluates there fails, whatever the
/// choices and next-state values that alternative has taken.
///
/// # Errors
///
/// The refusal `reason`; a stop.
pub fn reached(cx: &mut Cx<'_>, bad: &Bdd, reason: &str) -> Result<(), Error> {
    if cx.manager.is_false(bad) {
        return Ok(());
    }
    cx.model.partials_met += 1;
    let Some(deferred) = cx.model.deferring else {
        return Err(Error::refusal(reason));
    };
    let width = cx.model.width;
    let others: Vec<_> = cx
        .manager
        .support(bad)?
        .into_iter()
        .filter(|&var| {
            let (bit, next) = Bit::of(var);
            next || bit.0 >= width
        })
        .collect();
    let projected = if others.is_empty() {
        bad.clone()
    } else {
        cx.manager.exist(bad, &others)?
    };
    record(cx, deferred, reason, &projected)
}

/// Joins `bad` to the recorded states of `reason` in the table of
/// `deferred`, and to every [`Lazy`](crate::model::Lazy) reading in
/// progress ([`Model::partial_logs`](crate::model::Model::partial_logs)).
///
/// # Errors
///
/// A stop.
pub fn record(cx: &mut Cx<'_>, deferred: Deferred, reason: &str, bad: &Bdd) -> Result<(), Error> {
    let mut logs = std::mem::take(&mut cx.model.partial_logs);
    for log in &mut logs {
        let key = (deferred, reason.to_owned());
        let joined = match log.get(&key) {
            Some(earlier) => cx.manager.or(earlier, bad)?,
            None => bad.clone(),
        };
        log.insert(key, joined);
    }
    cx.model.partial_logs = logs;
    let table = match deferred {
        Deferred::Invariants => &cx.model.invariant_partials,
        Deferred::Actions => &cx.model.action_partials,
    };
    let joined = match table.get(&reason.to_owned()).cloned() {
        Some(earlier) => cx.manager.or(&earlier, bad)?,
        None => bad.clone(),
    };
    let table = match deferred {
        Deferred::Invariants => &mut cx.model.invariant_partials,
        Deferred::Actions => &mut cx.model.action_partials,
    };
    table.insert(reason.to_owned(), joined);
    Ok(())
}

/// Runs `body` with the evaluation context narrowed by `condition`, then
/// restores it.
///
/// # Errors
///
/// `body`'s errors; a stop.
pub fn narrowed<'a, T>(
    cx: &mut Cx<'a>,
    condition: &Bdd,
    body: impl FnOnce(&mut Cx<'a>) -> Result<T, Error>,
) -> Result<T, Error> {
    let saved = cx.context.clone();
    let narrowed = match &saved {
        Some(context) => cx.manager.and(context, condition)?,
        None => condition.clone(),
    };
    cx.context = if cx.manager.is_true(&narrowed) {
        None
    } else {
        Some(narrowed)
    };
    let result = body(cx);
    cx.context = saved;
    result
}

/// The key of a set whose members do not depend on the state: its members
/// in `repr` order. The inverse of [`atom`] on a [`Key::Subset`].
///
/// # Errors
///
/// A refusal of a set with a member that is there only in some states, and
/// of members of different kinds.
pub fn set_key(cx: &mut Cx<'_>, set: &Members) -> Result<Key, Error> {
    let mut live = Vec::new();
    for (member, when) in set.items.iter() {
        if cx.manager.is_true(when) {
            live.push(member.clone());
        } else {
            require(
                cx.manager.is_false(when),
                "set-valued element with state-dependent members",
            )?;
        }
    }
    comparable([live.iter()])?;
    Ok(Key::Subset(pyrepr::sorted(live)?))
}

/// Represent a set or a record with finite set fields as one element of
/// another set. A set with members that depend on the state is one
/// alternative for each set it can be. Other values keep their
/// representation.
///
/// # Errors
///
/// The refusals of [`set_key`], a refusal of a set that can be more than
/// 4,096 sets and of a record with too many alternatives; a stop.
pub fn element(cx: &mut Cx<'_>, value: Value) -> Result<Value, Error> {
    if let Value::Function(record) = &value
        && let Some(member) = records::record_element(cx, record)?
    {
        return Ok(member);
    }
    let Value::Members(set) = &value else {
        return Ok(value);
    };
    let ground = set
        .items
        .values()
        .all(|when| cx.manager.is_true(when) || cx.manager.is_false(when));
    if ground
        || cx.model.doc.symmetry.is_some()
        || !set.empty_products.is_empty()
        || set.tuple_required.is_some()
    {
        let key = set_key(cx, set)?;
        let truth = cx.manager.constant(true);
        return Ok(Atom::from_iter([(key, truth)]).into());
    }
    let sets = records::set_alternatives(cx, set, ELEMENT_SETS)?;
    let mut out = Atom::default();
    for (key, when) in sets.0.iter() {
        // A set read with a spare layout code in it is no value.
        if key.holds_padding() {
            require(!live_spare(cx, when)?, ELEMENT_SPARE)?;
            continue;
        }
        out.0.insert(key.clone(), when.clone());
    }
    Ok(out.into())
}

/// The refusal of a set that can be too many sets to be an element.
const ELEMENT_SETS: &str = "set-valued element exceeds 4096 alternatives";
/// The refusal of a set that holds a spare layout code in a legal state.
const ELEMENT_SPARE: &str = "set-valued element with a spare layout code";

/// The single key of a ground scalar, or the [`set_key`] of a set.
///
/// # Errors
///
/// A refusal of a value that is neither a scalar nor a set, of a scalar
/// that is not one alternative under every state, and the refusals of
/// [`set_key`].
pub fn key(cx: &mut Cx<'_>, value: &Value) -> Result<Key, Error> {
    if let Value::Members(set) = value {
        return set_key(cx, set);
    }
    let whole = structural::whole(cx, value)?;
    let Value::Atom(atom) = &whole else {
        return Err(Error::refusal("expected a ground model value"));
    };
    let mut live = atom.0.iter().filter(|(_, when)| !cx.manager.is_false(when));
    match (live.next(), live.next()) {
        (Some((key, when)), None) if cx.manager.is_true(when) => Ok(key.clone()),
        _ => Err(Error::refusal("symbolic function index or binder element")),
    }
}

/// A binder's domain can include a spare layout code that its own
/// evaluation context rules out. Only legal states can reach the operand.
fn live_spare(cx: &mut Cx<'_>, when: &Bdd) -> Result<bool, Error> {
    let legal = crate::branches::legal_codes(cx)?;
    let mut reached = cx.manager.and(when, &legal)?;
    if let Some(context) = cx.context.clone() {
        reached = cx.manager.and(&reached, &context)?;
    }
    Ok(!cx.manager.is_false(&reached))
}

/// The live alternatives of a state-dependent scalar index: every key whose
/// condition is not false, in key order, or `None` when `value` is a set or
/// one alternative under every state (the ground case [`key`] reads). A
/// spare layout code is no value: it is skipped only where
/// `branches::legal_codes` or the evaluation context ([`Cx::context`])
/// rules it out, the states no search reaches there, and one live in a
/// legal state of the context refuses with `spare`.
///
/// # Errors
///
/// A refusal of a value that is not a scalar, of one with no live
/// alternative, and `spare`; a stop.
pub fn live_alternatives(
    cx: &mut Cx<'_>,
    value: &Value,
    spare: &str,
) -> Result<Option<Vec<(Key, Bdd)>>, Error> {
    if matches!(value, Value::Members(_)) {
        return Ok(None);
    }
    let whole = structural::whole(cx, value)?;
    let Value::Atom(atom) = &whole else {
        return Err(Error::refusal("expected a ground model value"));
    };
    let live: Vec<(Key, Bdd)> = atom
        .0
        .iter()
        .filter(|(_, when)| !cx.manager.is_false(when))
        .map(|(key, when)| (key.clone(), when.clone()))
        .collect();
    match live.as_slice() {
        [] => return Err(Error::refusal("symbolic function index or binder element")),
        [(key, when)] if !key.is_padding() && cx.manager.is_true(when) => return Ok(None),
        _ => {}
    }
    let mut out = Vec::with_capacity(live.len());
    for (key, when) in live {
        if key.is_padding() {
            require(!live_spare(cx, &when)?, spare)?;
            continue;
        }
        out.push((key, when));
    }
    Ok(Some(out))
}

/// The value a bound variable takes for `key`.
///
/// # Errors
///
/// None; the signature of [`atom`].
pub fn bound_value(cx: &mut Cx<'_>, key: &Key) -> Result<Value, Error> {
    match key {
        Key::Bool(truth) => Ok(Value::Bool(cx.manager.constant(*truth))),
        _ => atom(cx, key),
    }
}

/// The members of a constant set in `repr` order. Base body of the
/// [`static_set`](crate::dialect::Dialect::static_set) hook. A candidate
/// that is absent in every state, such as `FALSE` in `{TRUE}`, is no member.
///
/// # Errors
///
/// A refusal of a value that is not a set, of a member that is there in
/// some states only, and of members of different kinds.
pub fn static_set(cx: &mut Cx<'_>, value: &Value) -> Result<Vec<Key>, Error> {
    let constant = match value {
        Value::Members(set)
            if set
                .items
                .values()
                .all(|when| cx.manager.is_true(when) || cx.manager.is_false(when)) =>
        {
            set
        }
        _ => return Err(Error::refusal("nonconstant domain")),
    };
    comparable([constant.items.keys()])?;
    let present = constant
        .items
        .iter()
        .filter(|(_, when)| cx.manager.is_true(when))
        .map(|(key, _)| key.clone());
    pyrepr::sorted(present)
}

/// A singleton Boolean domain still has one spare bit pattern. That
/// pattern never denotes a value. Reject an empty or all-padding atom.
fn boolean_domain(atom: &Atom) -> bool {
    atom.0.keys().any(|key| matches!(key, Key::Bool(_)))
        && atom
            .0
            .keys()
            .all(|key| matches!(key, Key::Bool(_) | Key::Padding(_)))
}

/// `value` as a Boolean expression: a Boolean expression, or a scalar over
/// `FALSE` and `TRUE`, such as a variable whose layout is `BOOLEAN`. Base
/// body of the [`boolean`](crate::dialect::Dialect::boolean) hook.
///
/// # Errors
///
/// A refusal of any other kind of value.
pub fn boolean(cx: &mut Cx<'_>, value: &Value) -> Result<Bdd, Error> {
    match value {
        Value::Bool(function) => Ok(function.clone()),
        Value::Atom(atom) if boolean_domain(atom) => Ok(atom
            .0
            .get(&Key::Bool(true))
            .cloned()
            .unwrap_or_else(|| cx.manager.constant(false))),
        _ => Err(Error::refusal("expected a Boolean expression")),
    }
}

/// A Boolean expression as a Boolean-valued scalar.
///
/// # Errors
///
/// A stop.
pub fn boolean_atom(cx: &mut Cx<'_>, value: &Bdd) -> Result<Value, Error> {
    let negation = cx.manager.not(value)?;
    Ok(Atom::from_iter([
        (Key::Bool(false), negation),
        (Key::Bool(true), value.clone()),
    ])
    .into())
}

/// One step into a compound key: a record field, a tuple position, or the
/// members of a set, which the Python engine files under the name `element`
/// and so together with a record field of that name.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Step {
    Name(String),
    /// The tuple's length and the position in it.
    Position(usize, usize),
}

/// TLC gives a name such as `A_1` the type `A`, using UTF-16 units.
/// Names ending at the underscore remain untyped.
#[must_use]
pub fn model_type(name: &str) -> Option<u16> {
    let mut units = name.encode_utf16();
    let first = units.next()?;
    (units.next() == Some(u16::from(b'_')) && units.next().is_some()).then_some(first)
}

/// A comparison at any level of a structured key can reach a typed value.
pub(crate) fn typed_model(key: &Key) -> bool {
    match key {
        Key::Model(name) => model_type(name).is_some(),
        Key::Tuple(items) | Key::Subset(items) => items.iter().any(typed_model),
        Key::Record(items) => items.iter().any(|(_, value)| typed_model(value)),
        _ => false,
    }
}

/// Empty products have lost their component kinds. Even an empty product
/// can reject an ill-typed candidate. A constructed set can hide one of
/// these in a branch or an operand. Literal sets and intervals, even
/// empty ones, can be checked directly over the keys they enumerate.
pub(crate) fn typed_domain(keys: &OrderedMap<Key, Bdd>, set: &Members) -> Result<(), Error> {
    if set.enumeration != Enumeration::Reducible && keys.keys().any(typed_model) {
        return Err(Error::refusal(
            "typed model membership without a known element type",
        ));
    }
    Ok(())
}

/// The typed kinds of a key.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Model(u16),
    Str,
    Int,
    Bool,
    Record,
    Tuple,
    Subset,
}

/// One operand of a source comparison. Only homogeneous primitive
/// alternatives qualify. Compound values, model values and live spare
/// codes keep their original refusal. An all-padding atom has no kind.
fn scalar_operand(
    cx: &mut Cx<'_>,
    operand: &Value,
    set: bool,
) -> Result<Option<(Kind, Bdd)>, Error> {
    let keys = match (operand, set) {
        (Value::Bool(_), false) => return Ok(Some((Kind::Bool, cx.manager.constant(true)))),
        (Value::Atom(atom), false) => &atom.0,
        (Value::Members(members), true) => &members.items,
        _ => return Ok(None),
    };
    let mut kind = None;
    for (key, when) in keys.iter() {
        let next = match key {
            Key::Padding(_) if !live_spare(cx, when)? => continue,
            Key::Str(_) => Kind::Str,
            Key::Bool(_) => Kind::Bool,
            Key::Int(_) | Key::BigInt(_) => Kind::Int,
            _ => return Ok(None),
        };
        if *kind.get_or_insert(next) != next {
            return Ok(None);
        }
    }
    let active = keys
        .iter()
        .filter(|(key, _)| !key.is_padding())
        .map(|(_, when)| when);
    kind.map(|k| cx.manager.any(active).map(|live| (k, live)))
        .transpose()
}

/// A rejected scalar comparison in a source expression can fail only
/// where both operands are present. For membership, an empty set gives
/// FALSE without comparing any element. All live incompatible pairs are
/// recorded before returning that placeholder. Internal equality tests
/// for domain layouts and assignments never come through this route.
pub(crate) fn source_comparison(
    cx: &mut Cx<'_>,
    result: Result<Bdd, Error>,
    left: &Value,
    right: &Value,
    membership: bool,
) -> Result<Bdd, Error> {
    if cx.model.deferring.is_some()
        && let Err(Error::Refusal(reason)) = &result
        && let Some((a, x)) = scalar_operand(cx, left, false)?
        && let Some((b, y)) = scalar_operand(cx, right, membership)?
        && a != b
    {
        let bad = cx.manager.and(&x, &y)?;
        partial(cx, &bad, reason)?;
        return Ok(cx.manager.constant(false));
    }
    result
}

/// The scalar kinds seen so far at each position of a group of keys.
///
/// [`comparable`] takes groups of one type; a caller that compares the keys
/// of maps of different types admits them one by one.
///
/// ```
/// use dive_symbolic::ops::Comparison;
/// use dive_symbolic::pyrepr::Key;
///
/// let mut seen = Comparison::default();
/// seen.admit([&Key::Int(1), &Key::Model("a".to_owned())])?;
/// let mixed = seen.admit([&Key::Str("one".to_owned())]);
/// assert!(mixed.is_err_and(|error| error.to_string() == "incomparable finite values"));
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
#[derive(Default)]
pub struct Comparison {
    /// The kind of the keys themselves: the empty path.
    top: Option<Kind>,
    /// The kinds inside compound keys.
    nested: HashMap<Vec<Step>, Kind>,
}

impl Comparison {
    /// Admits `keys` beside the ones seen so far.
    ///
    /// # Errors
    ///
    /// A refusal when two typed scalars of different kinds meet at one
    /// position. Untyped model values and spare bit patterns compare with
    /// every kind.
    pub fn admit<'a>(&mut self, keys: impl IntoIterator<Item = &'a Key>) -> Result<(), Error> {
        let mut path = Vec::new();
        for key in keys {
            self.visit(key, &mut path)?;
        }
        Ok(())
    }

    fn visit(&mut self, key: &Key, path: &mut Vec<Step>) -> Result<(), Error> {
        let kind = match key {
            Key::Model(name) => match model_type(name) {
                Some(kind) => Kind::Model(kind),
                None => return Ok(()),
            },
            Key::Padding(_) => return Ok(()),
            Key::Str(_) => Kind::Str,
            Key::Int(_) | Key::BigInt(_) => Kind::Int,
            Key::Bool(_) => Kind::Bool,
            Key::Record(_) => Kind::Record,
            Key::Tuple(_) => Kind::Tuple,
            Key::Subset(_) => Kind::Subset,
        };
        let seen = if path.is_empty() {
            *self.top.get_or_insert(kind)
        } else if let Some(seen) = self.nested.get(path.as_slice()) {
            *seen
        } else {
            self.nested.insert(path.clone(), kind);
            kind
        };
        if matches!(seen, Kind::Model(_)) || matches!(kind, Kind::Model(_)) {
            require(seen == kind, "typed model value compared outside its type")?;
        }
        require(seen == kind, "incomparable finite values")?;
        match key {
            Key::Record(fields) => {
                for (field, member) in fields {
                    path.push(Step::Name(field.clone()));
                    let visited = self.visit(member, path);
                    path.pop();
                    visited?;
                }
            }
            Key::Tuple(members) => {
                // Tuples of different lengths are unequal whatever they
                // hold, so only tuples of one length share positions.
                for (position, member) in members.iter().enumerate() {
                    path.push(Step::Position(members.len(), position));
                    let visited = self.visit(member, path);
                    path.pop();
                    visited?;
                }
            }
            Key::Subset(members) => {
                for member in members {
                    path.push(Step::Name("element".to_owned()));
                    let visited = self.visit(member, path);
                    path.pop();
                    visited?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

/// Refuses a mixed scalar comparison that the nominal TLC profile can
/// reject: the keys of every group together.
///
/// ```
/// use dive_symbolic::ops;
/// use dive_symbolic::pyrepr::Key;
///
/// let left = [Key::Int(1), Key::Int(2)];
/// let right = [Key::Model("a".to_owned())];
/// assert!(ops::comparable([&left[..], &right[..]]).is_ok());
/// assert!(ops::comparable([&left[..], &[Key::Bool(true)][..]]).is_err());
/// ```
///
/// # Errors
///
/// As [`Comparison::admit`].
pub fn comparable<'a, G>(groups: impl IntoIterator<Item = G>) -> Result<(), Error>
where
    G: IntoIterator<Item = &'a Key>,
{
    let mut seen = Comparison::default();
    for group in groups {
        seen.admit(group)?;
    }
    Ok(())
}

/// Pairs with different integer first components are unequal in both
/// profiles. The second components only need a common scalar kind within
/// each group sharing a first component. Check every alternative, including
/// the member being sought, before comparing whole keys by identity.
pub(crate) fn comparable_elements(groups: &[&OrderedMap<Key, Bdd>]) -> Result<(), Error> {
    let Err(error) = comparable(groups.iter().map(|group| group.keys())) else {
        return Ok(());
    };
    let mut seconds = HashMap::new();
    for key in groups.iter().flat_map(|group| group.keys()) {
        let Key::Tuple(fields) = key else {
            return Err(error);
        };
        let [Key::Int(first), second] = fields.as_slice() else {
            return Err(error);
        };
        let kind = match second {
            Key::Str(_) => Kind::Str,
            Key::Bool(_) => Kind::Bool,
            Key::Int(_) => Kind::Int,
            _ => return Err(error),
        };
        if *seconds.entry(first).or_insert(kind) != kind {
            return Err(error);
        }
    }
    Ok(())
}

/// Counting two literal terms compares both present members. An unequal
/// integer prefix already distinguishes pairs. Within each prefix group,
/// overlap of two scalar kinds is exactly the failing comparison.
pub(crate) fn counted_members(cx: &mut Cx<'_>, items: &OrderedMap<Key, Bdd>) -> Result<(), Error> {
    let Err(error) = comparable_elements(&[items]) else {
        return Ok(());
    };
    let pairs = matches!(items.keys().next(), Some(Key::Tuple(_)));
    let mut groups: HashMap<i64, Vec<(Kind, Bdd)>> = HashMap::new();
    let mut bad = cx.manager.constant(false);
    for (key, when) in items.iter() {
        let (prefix, scalar) = if pairs {
            let Key::Tuple(fields) = key else {
                return Err(error);
            };
            let [Key::Int(first), second] = fields.as_slice() else {
                return Err(error);
            };
            (*first, second)
        } else {
            (0, key)
        };
        let kind = match scalar {
            Key::Int(_) => Kind::Int,
            Key::Str(_) => Kind::Str,
            Key::Bool(_) => Kind::Bool,
            _ => return Err(error),
        };
        let group = groups.entry(prefix).or_default();
        let mut merged = false;
        for (seen, present) in group.iter_mut() {
            if *seen == kind {
                *present = cx.manager.or(present, when)?;
                merged = true;
            } else {
                let overlap = cx.manager.and(present, when)?;
                bad = cx.manager.or(&bad, &overlap)?;
            }
        }
        if !merged {
            group.push((kind, when.clone()));
        }
    }
    partial(cx, &bad, "incomparable finite values")
}

/// The keys of `left`, then the new ones of `right`: the Python engine's
/// `merged_keys`.
///
/// ```
/// use dive_symbolic::OrderedMap;
/// use dive_symbolic::ops::merged_keys;
/// use dive_symbolic::pyrepr::Key;
///
/// let left: OrderedMap<Key, ()> = [(Key::Int(2), ()), (Key::Int(1), ())].into_iter().collect();
/// let right: OrderedMap<Key, ()> = [(Key::Int(3), ()), (Key::Int(2), ())].into_iter().collect();
/// assert_eq!(
///     merged_keys(&left, &right).collect::<Vec<_>>(),
///     [&Key::Int(2), &Key::Int(1), &Key::Int(3)]
/// );
/// ```
pub fn merged_keys<'a, L, R>(
    left: &'a OrderedMap<Key, L>,
    right: &'a OrderedMap<Key, R>,
) -> impl Iterator<Item = &'a Key> {
    left.keys()
        .chain(right.keys().filter(|key| !left.contains_key(key)))
}

fn same_keys<L, R>(left: &OrderedMap<Key, L>, right: &OrderedMap<Key, R>) -> bool {
    left.len() == right.len() && left.keys().all(|key| right.contains_key(key))
}

/// Whether two maps of conditions agree on every key, a missing key being
/// false.
fn pointwise(
    cx: &mut Cx<'_>,
    left: &OrderedMap<Key, Bdd>,
    right: &OrderedMap<Key, Bdd>,
) -> Result<Bdd, Error> {
    let absent = cx.manager.constant(false);
    let mut equal = cx.manager.constant(true);
    for key in merged_keys(left, right) {
        let term = cx.manager.equiv(
            left.get(key).unwrap_or(&absent),
            right.get(key).unwrap_or(&absent),
        )?;
        equal = cx.manager.and(&equal, &term)?;
    }
    Ok(equal)
}

/// A layout learned from several states may have room for a string
/// and a set without a single state storing both. Limit the fallback to
/// these two groups, each comparable on its own.
pub(crate) fn split_members<'a>(keys: impl IntoIterator<Item = &'a Key>) -> Result<(), Error> {
    let mut sets = Comparison::default();
    for key in keys {
        match key {
            Key::Str(_) => {}
            Key::Subset(_) => sets.admit([key])?,
            _ => return Err(Error::refusal("incomparable finite values")),
        }
    }
    Ok(())
}

/// Presence of at least one string and of at least one set, respectively.
fn groups(cx: &mut Cx<'_>, set: &Members) -> Result<(Bdd, Bdd), Error> {
    let strings = cx.manager.any(
        set.items
            .iter()
            .filter_map(|(key, when)| matches!(key, Key::Str(_)).then_some(when)),
    )?;
    let sets = cx.manager.any(
        set.items
            .iter()
            .filter_map(|(key, when)| matches!(key, Key::Subset(_)).then_some(when)),
    )?;
    Ok((strings, sets))
}

/// Require comparable members where the sets are actually read. An
/// equality against a fixed set can first decide unequal cardinalities.
pub(crate) fn check_members(
    cx: &mut Cx<'_>,
    left: &std::rc::Rc<Members>,
    right: &std::rc::Rc<Members>,
    equality: bool,
) -> Result<(), Error> {
    let checked = comparable_elements(&[&left.items, &right.items]);
    if checked.is_ok() || !cx.model.grown_layout || cx.model.deferring.is_none() {
        return checked;
    }
    split_members(left.items.keys().chain(right.items.keys()))?;
    let (x, a) = groups(cx, left)?;
    let (y, b) = groups(cx, right)?;
    let first = cx.manager.and(&x, &a)?;
    let second = cx.manager.and(&y, &b)?;
    let mixed = cx.manager.or(&first, &second)?;
    let one = cx.manager.and(&x, &b)?;
    let two = cx.manager.and(&y, &a)?;
    let mut across = cx.manager.or(&one, &two)?;
    if equality {
        for (fixed, variable) in [(left, right), (right, left)] {
            if fixed.items.values().all(|when| cx.manager.is_true(when)) {
                let count = i64::try_from(fixed.items.len())
                    .map_err(|_| Error::refusal("set cardinality outside integer range"))?;
                let value = Value::Members(variable.clone());
                let up_to = crate::eval::numeric::cardinality_bound(cx, &value, count)?;
                let fewer = crate::eval::numeric::cardinality_bound(cx, &value, count - 1)?;
                let enough = cx.manager.not(&fewer)?;
                let same_size = cx.manager.and(&up_to, &enough)?;
                across = cx.manager.and(&across, &same_size)?;
                break;
            }
        }
    }
    let bad = cx.manager.or(&mixed, &across)?;
    partial(cx, &bad, "incomparable finite values")
}

/// Whether `left` equals `right`. Base body of the
/// [`same`](crate::dialect::Dialect::same) hook; it compares members through
/// [`dialect::same`].
///
/// # Errors
///
/// A refusal of values of different kinds (a Boolean expression compares
/// with a Boolean-valued scalar), of keys of different kinds, and of
/// function spaces and powersets.
pub fn same(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Bdd, Error> {
    if matches!(
        (left, right),
        (Value::Sparse(_), _)
            | (_, Value::Sparse(_))
            | (Value::Sequence(_), Value::Function(_))
            | (Value::Function(_), Value::Sequence(_))
    ) {
        return crate::eval::sparse::same(cx, left, right);
    }
    // Boolean expressions and Boolean-valued function cells have different
    // representations. Preserve the full alternatives when comparing them.
    let (left, right) = match (left, right) {
        (Value::Bool(_), Value::Atom(_)) => (right, left),
        _ => (left, right),
    };
    let bridged;
    let right = match (left, right) {
        // A spare layout code is no value, so it does not stop the bridge.
        (Value::Atom(atom), Value::Bool(function)) if boolean_domain(atom) => {
            bridged = boolean_atom(cx, function)?;
            &bridged
        }
        _ => right,
    };
    if matches!(left, Value::Sequence(_)) || matches!(right, Value::Sequence(_)) {
        // A function on `1..n` is the tuple of its values.
        let left = records::tuple_of(cx, left.clone())?;
        let right = records::tuple_of(cx, right.clone())?;
        let a = structural::as_sequence(cx, &left)?;
        let b = structural::as_sequence(cx, &right)?;
        let (Some(a), Some(b)) = (a, b) else {
            return Err(Error::refusal("mixed-type equality"));
        };
        return structural::same(cx, &a, &b);
    }
    // A record with scalar fields is a scalar alternative; one whose fields
    // are functions or sets is the function on its field names. The two
    // forms are equal when the record is that function.
    match (left, right) {
        (Value::Atom(atom), Value::Function(function))
        | (Value::Function(function), Value::Atom(atom)) => {
            if let Some(records) = record_functions(cx, atom) {
                let function = Value::Function(function.clone());
                return over_records(cx, &records, |cx, record| {
                    dialect::same(cx, record, &function)
                });
            }
            // A function on `1..n` is the tuple of its values.
            if let Some(tuples) = records::function_tuple(cx, function)? {
                return dialect::same(cx, &Value::Atom(atom.clone()), &tuples.into());
            }
            if let Some(equal) = records::same_tuple(cx, function, atom)? {
                return Ok(equal);
            }
            if records::never_tuple(function)
                && atom
                    .0
                    .keys()
                    .all(|key| key.is_padding() || matches!(key, Key::Tuple(_)))
            {
                return Ok(cx.manager.constant(false));
            }
        }
        _ => {}
    }
    if let (Value::Atom(atom), Value::Members(set)) | (Value::Members(set), Value::Atom(atom)) =
        (left, right)
        && let Some(equal) = chosen_set(cx, atom, set)?
    {
        return Ok(equal);
    }
    if let Some(equal) = functions::same(cx, left, right)? {
        return Ok(equal);
    }
    require(left.same_kind(right), "mixed-type equality")?;
    match (left, right) {
        (Value::Atom(a), Value::Atom(b)) => {
            if cx.model.doc.profile == Profile::Default
                && let Some(equal) = string_tuple(cx, a, b)?
            {
                return Ok(equal);
            }
            if let Some(equal) = record_tuple(cx, a, b)? {
                return Ok(equal);
            }
            cx.limits.reading(&a.0)?;
            cx.limits.reading(&b.0)?;
            comparable([a.0.keys(), b.0.keys()])?;
            pointwise(cx, &a.0, &b.0)
        }
        (Value::Members(a), Value::Members(b)) => {
            check_members(cx, a, b, true)?;
            pointwise(cx, &a.items, &b.items)
        }
        (Value::Function(a), Value::Function(b)) => same_functions(cx, a, b),
        _ => {
            let a = dialect::boolean(cx, left)?;
            let b = dialect::boolean(cx, right)?;
            cx.manager.equiv(&a, &b)
        }
    }
}

/// Whether two functions have the same keys and equal values.
fn same_functions(cx: &mut Cx<'_>, a: &Function, b: &Function) -> Result<Bdd, Error> {
    comparable([a.0.keys(), b.0.keys()])?;
    if !same_keys(&a.0, &b.0) {
        return Ok(cx.manager.constant(false));
    }
    let mut equal = cx.manager.constant(true);
    for (key, member) in a.0.iter() {
        let Some(other) = b.0.get(key) else {
            return Err(Error::Bug("equal domains differ".to_owned()));
        };
        let term = cx.nested(|cx| dialect::same(cx, member, other))?;
        equal = cx.manager.and(&equal, &term)?;
    }
    Ok(equal)
}

/// Whether `scalar`, whose alternatives are whole sets and untyped
/// model values, equals `set`. A record field read as a value holds whole
/// sets, and a variable can hold a placeholder before its first set. An
/// untyped model value equals no set. `None` when `scalar` has no set or
/// has another alternative.
fn chosen_set(
    cx: &mut Cx<'_>,
    scalar: &Atom,
    set: &std::rc::Rc<Members>,
) -> Result<Option<Bdd>, Error> {
    let known = |key: &Key| match key {
        Key::Model(name) => model_type(name).is_none(),
        Key::Subset(_) | Key::Padding(_) => true,
        _ => false,
    };
    if !scalar.0.keys().all(known) || !scalar.0.keys().any(|key| matches!(key, Key::Subset(_))) {
        return Ok(None);
    }
    let mut equal = cx.manager.constant(false);
    for (key, when) in scalar.0.iter() {
        if !matches!(key, Key::Subset(_)) || cx.manager.is_false(when) {
            continue;
        }
        let Value::Members(chosen) = atom(cx, key)? else {
            return Err(Error::Bug("a set key that is no set".to_owned()));
        };
        let same = narrowed(cx, when, |cx| {
            check_members(cx, &chosen, set, true)?;
            pointwise(cx, &chosen.items, &set.items)
        })?;
        let both = cx.manager.and(when, &same)?;
        equal = cx.manager.or(&equal, &both)?;
    }
    Ok(Some(equal))
}

/// `=` between strings and tuples, where TLA+ determines it (ADR 0172): a
/// string is the tuple of its characters, so `"" = <<>>`, and a string and a
/// tuple of different lengths are unequal. `None` unless every live
/// alternative of one side is a string and of the other a tuple, or when
/// some pair of one nonzero length can hold together.
fn string_tuple(cx: &mut Cx<'_>, left: &Atom, right: &Atom) -> Result<Option<Bdd>, Error> {
    let live = |cx: &Cx<'_>, atom: &Atom| {
        atom.0
            .iter()
            .filter(|(key, when)| !key.is_padding() && !cx.manager.is_false(when))
            .map(|(key, when)| (key.clone(), when.clone()))
            .collect::<Vec<_>>()
    };
    let (mut strings, mut tuples) = (live(cx, left), live(cx, right));
    if matches!(strings.first(), Some((Key::Tuple(_), _))) {
        std::mem::swap(&mut strings, &mut tuples);
    }
    if strings.is_empty()
        || tuples.is_empty()
        || !strings.iter().all(|(key, _)| matches!(key, Key::Str(_)))
        || !tuples.iter().all(|(key, _)| matches!(key, Key::Tuple(_)))
    {
        return Ok(None);
    }
    let mut equal = cx.manager.constant(false);
    for (string, when) in &strings {
        for (tuple, holds) in &tuples {
            let (Key::Str(text), Key::Tuple(members)) = (string, tuple) else {
                return Ok(None);
            };
            if text.chars().count() != members.len() {
                continue;
            }
            let both = cx.manager.and(when, holds)?;
            if members.is_empty() {
                equal = cx.manager.or(&equal, &both)?;
            } else if !cx.manager.is_false(&both) {
                return Ok(None);
            }
        }
    }
    Ok(Some(equal))
}

/// `=` between records and tuples. Both are functions, on field names and on
/// `1..n`. With domains of different sizes they are unequal; TLA+ does not
/// say whether a field name is an integer, so domains of one size are
/// "incomparable finite values" where both alternatives hold (ADR 0172). The
/// TLC profile takes no answer from sizes. `None` unless every live
/// alternative of one side is a record and of the other a tuple.
fn record_tuple(cx: &mut Cx<'_>, left: &Atom, right: &Atom) -> Result<Option<Bdd>, Error> {
    let live = |cx: &Cx<'_>, atom: &Atom| {
        let mut kind = None;
        let mut sizes: OrderedMap<usize, Vec<Bdd>> = OrderedMap::new();
        for (key, when) in atom.0.iter() {
            if key.is_padding() || cx.manager.is_false(when) {
                continue;
            }
            let (next, size) = match key {
                Key::Record(fields) => (Kind::Record, fields.len()),
                Key::Tuple(members) => (Kind::Tuple, members.len()),
                _ => return None,
            };
            if *kind.get_or_insert(next) != next {
                return None;
            }
            sizes.get_or_insert_with(size, Vec::new).push(when.clone());
        }
        kind.map(|kind| (kind, sizes))
    };
    let (Some((kind, sizes)), Some((other, others))) = (live(cx, left), live(cx, right)) else {
        return Ok(None);
    };
    if kind == other {
        return Ok(None);
    }
    let by_size = cx.model.doc.profile == Profile::Default;
    let mut open = cx.manager.constant(false);
    for (size, whens) in sizes.iter() {
        let when = cx.manager.any(whens)?;
        for (against, holds) in others.iter() {
            if by_size && size != against {
                continue;
            }
            let holds = cx.manager.any(holds)?;
            let both = cx.manager.and(&when, &holds)?;
            open = cx.manager.or(&open, &both)?;
        }
    }
    partial(cx, &open, "incomparable finite values")?;
    Ok(Some(cx.manager.constant(false)))
}

/// The live alternatives of `atom` as ground functions on their field names,
/// with their conditions, when every one is a record; spare bit patterns
/// are left out. `None` when one is not a record or none is live.
fn record_functions(cx: &Cx<'_>, atom: &Atom) -> Option<Vec<(Value, Bdd)>> {
    let mut records = Vec::new();
    for (key, when) in atom.0.iter() {
        if cx.manager.is_false(when) || key.is_padding() {
            continue;
        }
        let Key::Record(fields) = key else {
            return None;
        };
        records.push((record_function(cx, fields), when.clone()));
    }
    (!records.is_empty()).then_some(records)
}

/// The members of `set` as ground functions on their field names, with
/// their conditions, when every candidate is a record.
fn record_members(cx: &Cx<'_>, set: &Members) -> Option<Vec<(Value, Bdd)>> {
    let mut records = Vec::new();
    for (key, present) in set.items.iter() {
        if key.is_padding() {
            continue;
        }
        let Key::Record(fields) = key else {
            return None;
        };
        records.push((record_function(cx, fields), present.clone()));
    }
    (!records.is_empty()).then_some(records)
}

/// A record as the function on its field names.
fn record_function(cx: &Cx<'_>, fields: &[(String, Key)]) -> Value {
    let mut function = OrderedMap::new();
    for (name, key) in fields {
        function.insert(Key::Str(name.clone()), key_value(cx, key));
    }
    Value::from(Function(function))
}

/// The disjunction over `records` of each condition and `test` of its
/// record.
fn over_records(
    cx: &mut Cx<'_>,
    records: &[(Value, Bdd)],
    mut test: impl FnMut(&mut Cx<'_>, &Value) -> Result<Bdd, Error>,
) -> Result<Bdd, Error> {
    let mut found = cx.manager.constant(false);
    for (record, when) in records {
        let holds = cx.nested(|cx| test(cx, record))?;
        let term = cx.manager.and(when, &holds)?;
        found = cx.manager.or(&found, &term)?;
    }
    Ok(found)
}

/// Whether `left` is a subset of `right`.
///
/// # Errors
///
/// A refusal unless both are sets with members of one kind, or `right` is a
/// powerset and the members of `left` are sets.
pub fn subset(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Bdd, Error> {
    if let (Value::Members(sets), Value::PowerSet(_)) = (left, right) {
        // A powerset is tested member by member, so its size does not matter.
        let mut inside = cx.manager.constant(true);
        for (key, when) in sets.items.iter() {
            if key.is_padding() || cx.manager.is_false(when) {
                continue;
            }
            let set = bound_value(cx, key)?;
            let holds = narrowed(cx, when, |cx| cx.nested(|cx| contains(cx, &set, right)))?;
            let absent = cx.manager.not(when)?;
            let term = cx.manager.or(&absent, &holds)?;
            inside = cx.manager.and(&inside, &term)?;
        }
        return Ok(inside);
    }
    let a = records::record_choices(cx, left)?;
    let b = records::record_choices(cx, right)?;
    let (Value::Members(a), Value::Members(b)) =
        (a.as_ref().unwrap_or(left), b.as_ref().unwrap_or(right))
    else {
        return Err(Error::refusal("subset of non-set"));
    };
    typed_domain(&a.items, b)?;
    comparable([a.items.keys(), b.items.keys()])?;
    records::check_empty_product_members(cx, a, b)?;
    let absent = cx.manager.constant(false);
    let mut inside = cx.manager.constant(true);
    for (key, when) in a.items.iter() {
        let outside = cx.manager.not(when)?;
        let term = cx
            .manager
            .or(&outside, b.items.get(key).unwrap_or(&absent))?;
        inside = cx.manager.and(&inside, &term)?;
    }
    Ok(inside)
}

/// A finite codomain has already been evaluated, even for an empty map.
fn function_member(
    cx: &mut Cx<'_>,
    value: &Value,
    functions: &crate::value::FunctionSpace,
) -> Result<Bdd, Error> {
    if matches!(value, Value::Sparse(_) | Value::Sequence(_)) {
        let map = crate::eval::sparse::entries(cx, value)?;
        return crate::eval::sparse::test(cx, &map, &functions.domain, |cx, _, member| {
            contains(cx, member, &functions.codomain)
        });
    }
    let Value::Function(function) = value else {
        return Err(Error::refusal("function-space element kind"));
    };
    let truth = cx.manager.constant(true);
    let domain: Members = function
        .0
        .keys()
        .map(|key| (key.clone(), truth.clone()))
        .collect();
    let domain = dialect::same(cx, &Value::from(domain), &functions.domain)?;
    let mut inside = truth;
    for member in function.0.values() {
        let term = cx.nested(|cx| contains(cx, member, &functions.codomain))?;
        inside = cx.manager.and(&inside, &term)?;
    }
    cx.manager.and(&domain, &inside)
}

/// Whether `value` is in `space`.
///
/// # Errors
///
/// A refusal unless `value` is a function and `space` a function space,
/// `space` a powerset, `value` a set and `space` a set of sets, or `value` a
/// scalar and `space` a set; then the refusals of [`same`] and [`subset`].
pub fn contains(cx: &mut Cx<'_>, value: &Value, space: &Value) -> Result<Bdd, Error> {
    records::check_product_member(cx, value, space)?;
    // A record with scalar fields in a set of functions or of records with
    // nonscalar fields: each alternative as the function on its field names.
    if let (Value::Atom(atom), Value::FunctionSpace(_) | Value::RecordSpace(_)) = (value, space)
        && let Some(records) = record_functions(cx, atom)
    {
        return over_records(cx, &records, |cx, record| contains(cx, record, space));
    }
    // A function on field names in a set of records with scalar fields:
    // equal to one of its members.
    if let (Value::Function(_), Value::Members(set)) = (value, space)
        && let Some(records) = record_members(cx, set)
    {
        return over_records(cx, &records, |cx, record| dialect::same(cx, value, record));
    }
    match space {
        Value::FunctionSpace(functions) => function_member(cx, value, functions),
        Value::Functions(members) => functions::contains(cx, value, members),
        Value::RecordSpace(records) => {
            // A record is the function on its field names.
            let Value::Function(function) = value else {
                return Err(Error::refusal("record-set element kind"));
            };
            let truth = cx.manager.constant(true);
            let domain: Members = function
                .0
                .keys()
                .map(|key| (key.clone(), truth.clone()))
                .collect();
            let names: Members = records
                .0
                .iter()
                .map(|(key, _)| (key.clone(), truth.clone()))
                .collect();
            let domain = dialect::same(cx, &Value::from(domain), &Value::from(names))?;
            if cx.manager.is_false(&domain) {
                return Ok(domain);
            }
            let mut inside = truth;
            for (key, field) in &records.0 {
                let member = function.0.get(key).ok_or_else(|| {
                    Error::Bug("a record without a field of its domain".to_owned())
                })?;
                let term = cx.nested(|cx| records::field_membership(cx, member, field))?;
                inside = cx.manager.and(&inside, &term)?;
            }
            cx.manager.and(&domain, &inside)
        }
        Value::PowerSet(subsets) => subset(cx, value, &subsets.domain),
        Value::Members(family) if matches!(value, Value::Members(_)) => {
            require(
                family.items.keys().all(|key| matches!(key, Key::Subset(_))),
                "set membership requires a finite family of sets",
            )?;
            let mut found = cx.manager.constant(false);
            for (key, active) in family.items.iter() {
                let member = atom(cx, key)?;
                let equal = dialect::same(cx, value, &member)?;
                let term = cx.manager.and(active, &equal)?;
                found = cx.manager.or(&found, &term)?;
            }
            Ok(found)
        }
        _ => {
            let whole = structural::whole(cx, value)?;
            let scalar;
            let value = match &whole {
                Value::Bool(function) => {
                    scalar = boolean_atom(cx, function)?;
                    &scalar
                }
                other => other,
            };
            let (Value::Members(set), Value::Atom(atom)) = (space, value) else {
                return Err(Error::refusal("membership kind"));
            };
            cx.limits.reading(&atom.0)?;
            typed_domain(&atom.0, set)?;
            comparable_elements(&[&atom.0, &set.items])?;
            // The Python engine reads each term through `boolean`, which
            // every dialect leaves alone on a Boolean expression.
            let absent = cx.manager.constant(false);
            let mut found = cx.manager.constant(false);
            for (key, when) in atom.0.iter() {
                let term = cx
                    .manager
                    .and(when, set.items.get(key).unwrap_or(&absent))?;
                found = cx.manager.or(&found, &term)?;
            }
            Ok(found)
        }
    }
}

/// Does the literal contain the value itself on every assignment? No
/// decision about equality across kinds is needed in that case. A miss
/// proves nothing: distinguishing the other alternatives may be undefined.
pub(crate) fn literal_covers(
    cx: &mut Cx<'_>,
    value: &Value,
    members: &Members,
) -> Result<bool, Error> {
    fn primitive(key: &Key) -> bool {
        matches!(key, Key::Bool(_) | Key::Int(_) | Key::Str(_))
    }
    fn simple(key: &Key) -> bool {
        primitive(key) || matches!(key, Key::Tuple(fields) if fields.iter().all(primitive))
    }
    for (key, when) in &members.items {
        if !simple(key) && (!key.is_padding() || live_spare(cx, when)?) {
            return Ok(false);
        }
    }
    let value = match value {
        Value::Bool(function) => boolean_atom(cx, function)?,
        other => structural::whole(cx, other)?,
    };
    let Value::Atom(atom) = value else {
        return Ok(false);
    };
    let mut covered = cx.manager.constant(false);
    for (key, when) in atom.0.iter() {
        if cx.manager.is_false(when) {
            continue;
        }
        let Some(present) = members.items.get(key) else {
            return Ok(false);
        };
        if cx.manager.and(when, present)? != *when {
            return Ok(false);
        }
        covered = cx.manager.or(&covered, when)?;
    }
    Ok(cx.manager.is_true(&covered))
}

/// `IF cond THEN .. ELSE ..` on two maps of conditions, a missing key being
/// false: the keys of `then` first, then the new ones of `other`.
fn choose(
    cx: &mut Cx<'_>,
    cond: &Bdd,
    then: &OrderedMap<Key, Bdd>,
    other: &OrderedMap<Key, Bdd>,
) -> Result<OrderedMap<Key, Bdd>, Error> {
    let absent = cx.manager.constant(false);
    let mut chosen = OrderedMap::new();
    for key in merged_keys(then, other) {
        let when = cx.manager.ite(
            cond,
            then.get(key).unwrap_or(&absent),
            other.get(key).unwrap_or(&absent),
        )?;
        chosen.insert(key.clone(), when);
    }
    Ok(chosen)
}

/// The branches of an IF or CASE, each with the states that take it, without
/// those no state of the layout gives a value, such as a field that no record
/// there has. They are refused by name where a reached state takes one. They
/// stay beside scalars only, which can be absent themselves.
///
/// # Errors
///
/// A refusal outside a deferred reading; a stop.
pub(crate) fn valued_branches(
    cx: &mut Cx<'_>,
    branches: Vec<(Bdd, Value)>,
) -> Result<Vec<(Bdd, Value)>, Error> {
    let valueless = |value: &Value| matches!(value, Value::Atom(atom) if atom.0.is_empty());
    if branches
        .iter()
        .all(|(_, value)| matches!(value, Value::Atom(_)))
        || !branches.iter().any(|(_, value)| valueless(value))
    {
        return Ok(branches);
    }
    let legal = crate::branches::legal_codes(cx)?;
    let mut kept = Vec::with_capacity(branches.len());
    for (taken, value) in branches {
        if valueless(&value) {
            let taken = cx.manager.and(&legal, &taken)?;
            partial(cx, &taken, "IF or CASE branch has no value")?;
        } else {
            kept.push((taken, value));
        }
    }
    Ok(kept)
}

/// An IF or CASE expression can return functions with distinct domains.
/// Keep that choice at the expression boundary. Selecting cells within
/// a fixed layout still requires a common domain.
pub(crate) fn select_branch(
    cx: &mut Cx<'_>,
    cond: &Bdd,
    then: &Value,
    other: &Value,
) -> Result<Value, Error> {
    match (then, other) {
        (Value::Function(a), Value::Function(b)) if !same_keys(&a.0, &b.0) => {
            return sparse::select(cx, cond, then, other);
        }
        (Value::Function(map), Value::Sequence(_) | Value::Atom(_))
        | (Value::Sequence(_) | Value::Atom(_), Value::Function(map))
            if map.0.keys().all(|key| key.as_integer().is_some()) =>
        {
            return sparse::select(cx, cond, then, other);
        }
        // A record with a set or function in a field beside one of scalars.
        (Value::Function(_), Value::Atom(records)) | (Value::Atom(records), Value::Function(_))
            if records.0.keys().any(|key| matches!(key, Key::Record(_)))
                && records.0.keys().all(|key| {
                    key.is_padding() || matches!(key, Key::Record(_) | Key::Tuple(_))
                }) =>
        {
            let joined = sparse::select(cx, cond, then, other)?;
            return Ok(sparse::fixed(cx, joined));
        }
        _ => {}
    }
    select(cx, cond, then, other)
}

/// [`select`] of `chosen` where `when` holds and `value` elsewhere, for one of
/// the `among` alternatives of an index or of a folded sequence. Among more
/// than [`ALTERNATIVES`] tuples or records, each choice counts what `value`
/// has so far, which can grow with every one.
///
/// # Errors
///
/// Those of [`select`], and the refusal of a value too large for the check.
pub(crate) fn select_among(
    cx: &mut Cx<'_>,
    among: usize,
    when: &Bdd,
    chosen: &Value,
    value: &Value,
) -> Result<Value, Error> {
    if among > ALTERNATIVES {
        cx.limits
            .reread(weight(value), "tuple domain exceeds 16384 alternatives")?;
    }
    select(cx, when, chosen, value)
}

/// The conditions `value` holds.
fn weight(value: &Value) -> usize {
    match value {
        Value::Atom(atom) => atom.0.len(),
        Value::Members(set) => set.items.len(),
        Value::Function(function) => function.0.values().map(weight).sum(),
        Value::Sequence(sequence) => sequence.slots.iter().map(weight).sum(),
        _ => 1,
    }
}

/// `value` as a scalar over whole sets and untyped model values, for a choice
/// between a set and a scalar that holds both. A set has one alternative for
/// each of its subsets, under the condition that it equals that subset.
///
/// # Errors
///
/// The refusal `mixed-type IF` of any other value, and of a scalar without a
/// set; the refusals of [`subset_choices`]; a stop.
fn whole_sets(cx: &mut Cx<'_>, value: Value) -> Result<Value, Error> {
    let untyped = |key: &Key| matches!(key, Key::Model(name) if model_type(name).is_none());
    match &value {
        Value::Atom(atom)
            if atom.0.keys().any(|key| matches!(key, Key::Subset(_)))
                && atom
                    .0
                    .keys()
                    .all(|key| untyped(key) || matches!(key, Key::Subset(_) | Key::Padding(_))) =>
        {
            Ok(value)
        }
        Value::Members(_) => {
            let Value::Members(choices) = subset_choices(cx, &value)? else {
                return Err(Error::Bug("a powerset without choices".to_owned()));
            };
            let mut alternatives = Atom::default();
            for key in choices.items.keys() {
                let set = atom(cx, key)?;
                let equal = dialect::same(cx, &value, &set)?;
                alternatives.0.insert(key.clone(), equal);
            }
            Ok(alternatives.into())
        }
        _ => Err(Error::refusal("mixed-type IF")),
    }
}

/// `IF cond THEN then ELSE other` on values of one kind. A Boolean
/// expression against a scalar is first lifted into the scalar, which tags
/// each alternative's kind by its key. A chosen set is a new set: its
/// enumeration is unproved.
///
/// # Errors
///
/// A refusal of values of different kinds, of functions with different
/// domains, and of function spaces and powersets.
pub fn select(cx: &mut Cx<'_>, cond: &Bdd, then: &Value, other: &Value) -> Result<Value, Error> {
    if matches!(then, Value::Sparse(_)) || matches!(other, Value::Sparse(_)) {
        return sparse::select(cx, cond, then, other);
    }
    if matches!(then, Value::Sequence(_)) || matches!(other, Value::Sequence(_)) {
        let a = structural::as_sequence(cx, then)?;
        let b = structural::as_sequence(cx, other)?;
        let (Some(a), Some(b)) = (a, b) else {
            return Err(Error::refusal("mixed-type IF"));
        };
        return Ok(structural::select(cx, cond, &a, &b)?.into());
    }
    // A Boolean expression and a scalar over FALSE and TRUE, such as a state
    // read of a BOOLEAN cell, are one value in two forms: lift the expression
    // into the scalar, whose keys already tag each alternative's kind.
    if let (Value::Atom(_), Value::Bool(function)) = (then, other) {
        let lifted = boolean_atom(cx, function)?;
        return select(cx, cond, then, &lifted);
    }
    if let (Value::Bool(function), Value::Atom(_)) = (then, other) {
        let lifted = boolean_atom(cx, function)?;
        return select(cx, cond, &lifted, other);
    }
    // A set read from a record is a scalar over whole sets. Beside a set
    // variable it is the set of its members.
    if let (Value::Atom(_), Value::Members(_)) | (Value::Members(_), Value::Atom(_)) = (then, other)
    {
        let mut then = set_operand(cx, then.clone())?;
        let mut other = set_operand(cx, other.clone())?;
        // Another message can hold a model value in the same field. The
        // choice is then a scalar too, and a step that stores it in a set
        // variable is refused where the model value can be the one stored.
        if !then.same_kind(&other) {
            // The scalar comes first: only one that holds sets gives the
            // subsets of the other side a use.
            if matches!(then, Value::Atom(_)) {
                then = whole_sets(cx, then)?;
                other = whole_sets(cx, other)?;
            } else {
                other = whole_sets(cx, other)?;
                then = whole_sets(cx, then)?;
            }
        }
        return select(cx, cond, &then, &other);
    }
    require(then.same_kind(other), "mixed-type IF")?;
    match (then, other) {
        (Value::Atom(a), Value::Atom(b)) => {
            cx.limits.reading(&a.0)?;
            cx.limits.reading(&b.0)?;
            Ok(Atom(choose(cx, cond, &a.0, &b.0)?).into())
        }
        (Value::Members(a), Value::Members(b)) => Ok(Members {
            items: choose(cx, cond, &a.items, &b.items)?,
            enumeration: Enumeration::Unproved,
            tuple_required: records::selected_product(cx, cond, a, b)?,
            empty_products: records::selected_empty_products(cx, cond, a, b)?,
        }
        .into()),
        (Value::Function(a), Value::Function(b)) => {
            require(same_keys(&a.0, &b.0), "varying function domain")?;
            let mut chosen = OrderedMap::new();
            for (key, member) in a.0.iter() {
                let Some(alternative) = b.0.get(key) else {
                    return Err(Error::Bug("equal domains differ".to_owned()));
                };
                let member = cx.nested(|cx| select(cx, cond, member, alternative))?;
                chosen.insert(key.clone(), member);
            }
            Ok(Function(chosen).into())
        }
        _ => {
            let a = dialect::boolean(cx, then)?;
            let b = dialect::boolean(cx, other)?;
            Ok(Value::Bool(cx.manager.ite(cond, &a, &b)?))
        }
    }
}
