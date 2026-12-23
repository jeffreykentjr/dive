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

use std::collections::HashMap;

use num_bigint::BigInt;
use num_traits::ToPrimitive;

use crate::bdd::{Bdd, Bit};
use crate::dialect;
use crate::error::{Error, require, require_index_permutation};
use crate::eval::{records, structural};
use crate::input::Profile;
use crate::model::{Cx, Deferred};
use crate::ordered::OrderedMap;
use crate::pyjson;
use crate::pyrepr::{self, Key};
use crate::value::{Atom, Enumeration, Function, Members, Value};

/// The value of a configured constant or override, from its trace value
/// form. The bind reads the document's constants through
/// [`dialect::constant`].
///
/// # Errors
///
/// A refusal of a value outside Booleans, integers in the profile's
/// range, strings, untyped model values, finite sets of those, and
/// functions from those to such values (written `{"fcn": ...}`, or
/// `{"record": ...}` on strings), and tuples of scalars (`{"seq": ...}`).
pub fn literal(cx: &mut Cx<'_>, value: &serde_json::Value) -> Result<Value, Error> {
    use serde_json::Value as J;
    // A JSON integer or `{"int": "<digits>"}`; a number written as a float
    // is not a value.
    if let Some(number) = pyjson::read_integer(value)? {
        let key = integer(&number, cx.model.doc.profile)?;
        return atom(cx, &key);
    }
    match value {
        J::Bool(truth) => Ok(Value::Bool(cx.manager.constant(*truth))),
        J::String(text) => atom(cx, &Key::Str(text.clone())),
        J::Object(fields) => {
            let mut entries = fields.iter();
            match (entries.next(), entries.next()) {
                (Some((tag, J::String(name))), None) if tag == "model" => {
                    // TLC types a model value by its second character:
                    // `a_1` is of type `a`.
                    let mut units = name.encode_utf16().skip(1);
                    let typed = units.next() == Some(u16::from(b'_')) && units.next().is_some();
                    require(!typed, "typed model values")?;
                    atom(cx, &Key::Model(name.clone()))
                }
                (Some((tag, J::Array(members))), None) if tag == "set" => {
                    let truth = cx.manager.constant(true);
                    let mut items = OrderedMap::new();
                    for member in members {
                        let member = cx.nested(|cx| literal(cx, member))?;
                        items.insert(key(cx, &member)?, truth.clone());
                    }
                    Ok(Members {
                        items,
                        enumeration: Enumeration::Reducible,
                    }
                    .into())
                }
                // Core writes a function whose domain is all strings as a
                // record. TLC does not tell the two apart; the evaluators
                // apply it as a function on its field names.
                (Some((tag, J::Object(fields))), None) if tag == "record" => {
                    let mut out = OrderedMap::new();
                    for (name, member) in fields {
                        let member = cx.nested(|cx| literal(cx, member))?;
                        out.insert(Key::Str(name.clone()), member);
                    }
                    Ok(Function(out).into())
                }
                (Some((tag, J::Array(pairs))), None) if tag == "fcn" => {
                    let mut shaped = Vec::with_capacity(pairs.len());
                    for pair in pairs {
                        let Some([argument, member]) = pair.as_array().map(Vec::as_slice) else {
                            return Err(Error::refusal("unsupported configuration value"));
                        };
                        shaped.push((argument, member));
                    }
                    let mut out = OrderedMap::new();
                    for (argument, member) in shaped {
                        let argument = cx.nested(|cx| literal(cx, argument))?;
                        let argument = key(cx, &argument)?;
                        let member = cx.nested(|cx| literal(cx, member))?;
                        out.insert(argument, member);
                    }
                    Ok(Function(out).into())
                }
                (Some((tag, J::Array(components))), None) if tag == "seq" => {
                    require_index_permutation(
                        cx.model.doc.symmetry.is_none(),
                        "symmetry on tuple-valued finite domains",
                    )?;
                    let mut keys = Vec::with_capacity(components.len());
                    for component in components {
                        let mut component = cx.nested(|cx| literal(cx, component))?;
                        if let Value::Bool(truth) = &component {
                            component = boolean_atom(cx, truth)?;
                        }
                        require(
                            matches!(component, Value::Atom(_)),
                            "tuple components must have finite scalar values",
                        )?;
                        keys.push(key(cx, &component)?);
                    }
                    atom(cx, &Key::Tuple(keys))
                }
                (Some((tag, _)), None)
                    if ["model", "set", "record", "fcn", "seq"].contains(&tag.as_str()) =>
                {
                    Err(Error::refusal("unsupported configuration value"))
                }
                _ => Err(Error::refusal(
                    "configured value outside model-value or finite set fragment",
                )),
            }
        }
        J::Null | J::Number(_) | J::Array(_) => {
            Err(Error::refusal("unsupported configuration value"))
        }
    }
}

/// The key of an integer in the range of `profile`: TLC's 32-bit integers,
/// or, in the default profile, every integer whose magnitude is below
/// 2^[`ENGINE_BITS`].
///
/// ```
/// use dive_symbolic::input::Profile;
/// use dive_symbolic::ops;
/// use dive_symbolic::pyrepr::Key;
/// use num_bigint::BigInt;
///
/// assert_eq!(ops::integer(&BigInt::from(-7), Profile::Tlc)?, Key::Int(-7));
/// assert!(ops::integer(&BigInt::from(1_u64 << 31), Profile::Tlc).is_err());
/// assert_eq!(
///     ops::integer(&BigInt::from(1_u64 << 31), Profile::Default)?,
///     Key::Int(1 << 31)
/// );
/// let wide = BigInt::from(1_u8) << 64_u32;
/// assert_eq!(ops::integer(&wide, Profile::Default)?, Key::BigInt(wide.clone()));
/// let past = BigInt::from(1_u8) << ops::ENGINE_BITS;
/// assert!(ops::integer(&past, Profile::Default).is_err());
/// assert!(ops::integer(&(past - 1_u8), Profile::Default).is_ok());
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// A refusal of an integer outside `-2^31 .. 2^31 - 1` in the TLC profile,
/// "integer outside the nominal TLC range", and of one whose magnitude is
/// 2^[`ENGINE_BITS`] or more in the default one, "integer outside the
/// symbolic engine's range".
pub fn integer(value: &BigInt, profile: Profile) -> Result<Key, Error> {
    match profile {
        Profile::Tlc => match value.to_i32() {
            Some(small) => Ok(Key::Int(i64::from(small))),
            None => Err(Error::refusal(OUTSIDE_TLC)),
        },
        Profile::Default if value.bits() <= ENGINE_BITS => Ok(Key::integer(value.clone())),
        Profile::Default => Err(Error::refusal(OUTSIDE_ENGINE)),
    }
}

/// The bits of the largest magnitude the default profile holds: every
/// integer strictly between -2^4096 and 2^4096. The bound keeps every
/// integer's decimal text (at most 1234 digits) inside `CPython`'s
/// 4300-digit conversion limit, which the Python engine's `repr` needs.
// Revisit when #1588 removes the Python engine (#1687).
pub const ENGINE_BITS: u64 = 4096;

/// The refusal of an integer outside TLC's 32-bit range in the TLC profile.
pub const OUTSIDE_TLC: &str = "integer outside the nominal TLC range";

/// The refusal of an integer outside [`ENGINE_BITS`] in the default profile.
pub const OUTSIDE_ENGINE: &str = "integer outside the symbolic engine's range";

/// The value that is exactly `key`.
///
/// The key of a set ([`Key::Subset`]) stands for that set, so a bound
/// element of a set of sets is the set itself, with a unique enumeration.
///
/// # Errors
///
/// None; the hook's signature.
pub fn atom(cx: &mut Cx<'_>, key: &Key) -> Result<Value, Error> {
    let truth = cx.manager.constant(true);
    if let Key::Subset(members) = key {
        return Ok(Members::new(
            members.iter().map(|member| (member.clone(), truth.clone())),
            Enumeration::Unique,
        )
        .into());
    }
    Ok(Atom::from_iter([(key.clone(), truth)]).into())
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

/// The most members of a powerset alphabet a binder ranges over: 4096
/// subsets.
pub const SUBSET_ALPHABET: usize = 12;

/// `self.subset_choices(members)`, the members of `SUBSET members` as a
/// binder walks them: every subset of the members whose condition can hold,
/// as a scalar, by size and then in `repr` order; each is present when all
/// its members are.
///
/// # Errors
///
/// The refusals `expected a finite powerset alphabet`, `powerset binder
/// exceeds 4096 subsets`, incomparable members, or a stop.
pub fn subset_choices(cx: &mut Cx<'_>, members: &Value) -> Result<Value, Error> {
    let Value::Members(members) = members else {
        return Err(Error::refusal("expected a finite powerset alphabet"));
    };
    comparable([members.items.keys()])?;
    let live = members
        .items
        .iter()
        .filter(|(_, when)| !cx.manager.is_false(when))
        .map(|(key, _)| key.clone());
    let keys = pyrepr::sorted(live)?;
    require(
        keys.len() <= SUBSET_ALPHABET,
        "powerset binder exceeds 4096 subsets",
    )?;
    let mut items = OrderedMap::new();
    for size in 0..=keys.len() {
        for subset in combinations(keys.len(), size) {
            let mut terms = Vec::with_capacity(size);
            let mut chosen = Vec::with_capacity(size);
            for index in subset {
                let key = &keys[index];
                chosen.push(key.clone());
                if let Some(when) = members.items.get(key) {
                    terms.push(when.clone());
                }
            }
            let present = cx.manager.conjunction(&terms)?;
            items.insert(Key::Subset(chosen), present);
        }
    }
    Ok(Members::new(items, Enumeration::Unique).into())
}

/// The `size`-element combinations of `0..count` in
/// `itertools.combinations` order.
pub(crate) fn combinations(count: usize, size: usize) -> Vec<Vec<usize>> {
    let mut all = Vec::new();
    if size > count {
        return all;
    }
    let mut chosen: Vec<usize> = (0..size).collect();
    loop {
        all.push(chosen.clone());
        // The rightmost position that can still move.
        let Some(position) = (0..size).rev().find(|&i| chosen[i] != i + count - size) else {
            return all;
        };
        chosen[position] += 1;
        for later in position + 1..size {
            chosen[later] = chosen[later - 1] + 1;
        }
    }
}

/// `value` as a scalar where a set may stand: a set whose members do not
/// depend on the state becomes the scalar of its [`set_key`]; anything else
/// is returned as it is.
///
/// # Errors
///
/// The refusals of [`set_key`].
pub fn element(cx: &mut Cx<'_>, value: Value) -> Result<Value, Error> {
    let Value::Members(set) = &value else {
        return Ok(value);
    };
    let key = set_key(cx, set)?;
    let truth = cx.manager.constant(true);
    Ok(Atom::from_iter([(key, truth)]).into())
}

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
            // As for a partial operator, only the evaluation context can
            // reach the code: a binder's domain may hold a spare code that
            // the binding's own condition rules out.
            let legal = crate::branches::legal_codes(cx)?;
            let mut reached = cx.manager.and(&when, &legal)?;
            if let Some(context) = cx.context.clone() {
                reached = cx.manager.and(&reached, &context)?;
            }
            require(cx.manager.is_false(&reached), spare)?;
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
        Value::Atom(atom)
            if !atom.0.is_empty() && atom.0.keys().all(|key| matches!(key, Key::Bool(_))) =>
        {
            Ok(atom
                .0
                .get(&Key::Bool(true))
                .cloned()
                .unwrap_or_else(|| cx.manager.constant(false)))
        }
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

/// The typed kinds of a key.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Str,
    Int,
    Bool,
    Record,
    Tuple,
    Subset,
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
            Key::Model(_) | Key::Padding(_) => return Ok(()),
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
    // Boolean expressions and Boolean-valued function cells have different
    // representations. Preserve the full alternatives when comparing them.
    let (left, right) = match (left, right) {
        (Value::Bool(_), Value::Atom(_)) => (right, left),
        _ => (left, right),
    };
    let bridged;
    let right = match (left, right) {
        // A spare layout code is no value, so it does not stop the bridge.
        (Value::Atom(atom), Value::Bool(function))
            if atom.0.keys().any(|key| matches!(key, Key::Bool(_)))
                && atom
                    .0
                    .keys()
                    .all(|key| matches!(key, Key::Bool(_) | Key::Padding(_))) =>
        {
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
        }
        _ => {}
    }
    require(left.same_kind(right), "mixed-type equality")?;
    match (left, right) {
        (Value::Atom(a), Value::Atom(b)) => {
            if cx.model.doc.profile == Profile::Default
                && let Some(equal) = string_tuple(cx, a, b)?
            {
                return Ok(equal);
            }
            comparable([a.0.keys(), b.0.keys()])?;
            pointwise(cx, &a.0, &b.0)
        }
        (Value::Members(a), Value::Members(b)) => {
            comparable([a.items.keys(), b.items.keys()])?;
            pointwise(cx, &a.items, &b.items)
        }
        (Value::Function(a), Value::Function(b)) => {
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
        _ => {
            let a = dialect::boolean(cx, left)?;
            let b = dialect::boolean(cx, right)?;
            cx.manager.equiv(&a, &b)
        }
    }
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

/// `[f |-> k, ...]` as the function on its field names, each value the
/// scalar `k`.
fn record_function(cx: &Cx<'_>, fields: &[(String, Key)]) -> Value {
    let truth = cx.manager.constant(true);
    let mut function = OrderedMap::new();
    for (name, key) in fields {
        let mut value = Atom::default();
        value.0.insert(key.clone(), truth.clone());
        function.insert(Key::Str(name.clone()), Value::from(value));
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
/// A refusal unless both are sets with members of one kind.
pub fn subset(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Bdd, Error> {
    let (Value::Members(a), Value::Members(b)) = (left, right) else {
        return Err(Error::refusal("subset of non-set"));
    };
    comparable([a.items.keys(), b.items.keys()])?;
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

/// Whether `value` is in `space`.
///
/// # Errors
///
/// A refusal unless `value` is a function and `space` a function space,
/// `space` a powerset, `value` a set and `space` a set of sets, or `value` a
/// scalar and `space` a set; then the refusals of [`same`] and [`subset`].
pub fn contains(cx: &mut Cx<'_>, value: &Value, space: &Value) -> Result<Bdd, Error> {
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
        Value::FunctionSpace(functions) => {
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
                let term = cx.nested(|cx| contains(cx, member, field))?;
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
            comparable([atom.0.keys(), set.items.keys()])?;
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
    require(then.same_kind(other), "mixed-type IF")?;
    match (then, other) {
        (Value::Atom(a), Value::Atom(b)) => Ok(Atom(choose(cx, cond, &a.0, &b.0)?).into()),
        (Value::Members(a), Value::Members(b)) => Ok(Members {
            items: choose(cx, cond, &a.items, &b.items)?,
            enumeration: Enumeration::Unproved,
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
