//! Lowering assignments to bits.
//!
//! A witness assigns engine values to state variables; the layout says which
//! bits hold each field. [`encode`] turns a complete assignment into the
//! function each bit takes: the value of a membership bit is the member's
//! condition, and bit `i` of a scalar field is true where the alternative's
//! code has bit `i` set. An action keeps only what it changes: a field
//! assigned the very value the layout holds for it is skipped.
//!
//! An assignment that leaves the layout is refused, except while wide set
//! fields are narrowed or the checker defers escapes: then the sources
//! that emit it are recorded, as `invalid_sources` or, for a member of the
//! field's full domain, as a missing coordinate.
//!
//! A scalar value must also be total: where the guard holds in a state of
//! the layout, one of its alternatives holds, unless a recorded partial
//! operator fails there. A value with no alternative would otherwise be
//! written silently as code 0, the first alternative.
//!
//! Ported from `scripts/symbolic/engine.py` (`encode`, `layout_escape`,
//! `build_initial`, `record_initial`).

use dive_ir::{BuiltinOp, Expr, ExprId, JunctionKind, VarId};
use num_bigint::BigUint;

use crate::allocate::sequence_path;
use crate::bdd::{Bdd, Bit};
use crate::branches::{Call, legal_codes};
use crate::dialect;
use crate::error::{Coord, Error, require};
use crate::eval;
use crate::eval::core::call;
use crate::eval::structural;
use crate::model::{Assigned, Bits, Cx, Env, Path};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use std::rc::Rc;
use crate::value::{Atom, Enumeration, Function, Members, Sequence, Value};

/// The most `Init` witnesses [`build_initial`] expands.
pub const INIT_LIMIT: usize = 100_000;

/// The bits of a complete assignment. Base body of the
/// [`encode`](crate::dialect::Dialect::encode) hook.
///
/// `guard` is the action's guard, or none for `Init`. Under a guard, a
/// field assigned the value the layout holds for it is left out, also for a
/// shared subtree of a functional `EXCEPT`.
///
/// # Errors
///
/// The refusals `incomplete state assignment`, `function domain mismatch`,
/// `expected a finite set`, `scalar assignment outside finite layout`, the
/// [`layout_escape`](crate::dialect::layout_escape) hook's refusal, or a
/// stop.
pub fn encode(cx: &mut Cx<'_>, assigned: &Assigned, guard: Option<&Bdd>) -> Result<Bits, Error> {
    require(
        assigned.len() == cx.model.names.len()
            && assigned
                .keys()
                .all(|var| var.index() < cx.model.names.len()),
        "incomplete state assignment",
    )?;
    let mut out = Bits::new();
    for (var, value) in assigned.iter() {
        let name = cx.model.names.get(var.index()).cloned().unwrap_or_default();
        let schema = cx
            .model
            .state
            .get(var)
            .cloned()
            .ok_or_else(|| Error::Bug(format!("state variable {name} has no layout value")))?;
        visit(cx, &schema, value, &vec![Key::Model(name)], guard, &mut out)?;
    }
    Ok(out)
}

/// The bits of one field, or of every field below a function.
fn visit(
    cx: &mut Cx<'_>,
    schema: &Value,
    value: &Value,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    // Next's caller keeps changed bits only. Reusing the exact current-state
    // value at this path is an identity assignment, even for a shared
    // subtree of a functional EXCEPT update.
    if guard.is_some() && value.is(schema) {
        return Ok(());
    }
    match schema {
        Value::Function(fields) => {
            let split = split_records(cx, fields, value)?;
            let value = split.as_ref().unwrap_or(value);
            let Value::Function(values) = value else {
                return Err(Error::refusal(format!(
                    "function domain mismatch at {path:?}: not a function: {value:?}"
                )));
            };
            require(
                fields.0.len() == values.0.len()
                    && fields.0.keys().all(|key| values.0.contains_key(key)),
                &format!(
                    "function domain mismatch at {path:?}: layout {:?} value {:?}",
                    fields.0.keys().collect::<Vec<_>>(),
                    values.0.keys().collect::<Vec<_>>()
                ),
            )?;
            for (key, field) in fields.0.iter() {
                let Some(item) = values.0.get(key) else {
                    return Err(Error::refusal("function domain mismatch"));
                };
                let mut inner = path.clone();
                inner.push(key.clone());
                visit(cx, field, item, &inner, guard, out)?;
            }
            Ok(())
        }
        Value::Members(layout) => {
            let Value::Members(members) = value else {
                return Err(Error::refusal("expected a finite set"));
            };
            set_field(cx, layout, members, path, guard, out)
        }
        Value::Sequence(layout) => {
            let Some(sequence) = structural::as_sequence(cx, value)? else {
                return Err(Error::refusal("scalar assignment outside finite layout"));
            };
            sequence_field(cx, layout, &sequence, path, guard, out)
        }
        _ => scalar_field(cx, value, path, guard, out),
    }
}

/// A scalar choice among records, as the function on the fields that a
/// record layout expects. `None` when `value` is not one.
fn split_records(
    cx: &mut Cx<'_>,
    fields: &Function,
    value: &Value,
) -> Result<Option<Value>, Error> {
    let Value::Atom(atom) = value else {
        return Ok(None);
    };
    let mut out = OrderedMap::new();
    for (name, schema) in fields.0.iter() {
        let Key::Str(name_text) = name else {
            return Ok(None);
        };
        let mut scalars: OrderedMap<Key, Bdd> = OrderedMap::new();
        let mut members: OrderedMap<Key, Bdd> = OrderedMap::new();
        for (key, condition) in atom.0.iter() {
            let Key::Record(record) = key else {
                return Ok(None);
            };
            let Some((_, item)) = record.iter().find(|(f, _)| f == name_text) else {
                return Ok(None);
            };
            let (map, items): (_, Vec<&Key>) = match (schema, item) {
                (Value::Members(_), Key::Subset(keys)) => (&mut members, keys.iter().collect()),
                _ => (&mut scalars, vec![item]),
            };
            for item in items {
                let old = map
                    .get(item)
                    .cloned()
                    .unwrap_or_else(|| cx.manager.constant(false));
                let joined = cx.manager.or(&old, condition)?;
                map.insert(item.clone(), joined);
            }
        }
        let item = if matches!(schema, Value::Members(_)) {
            Value::Members(Rc::new(Members::new(
                members.iter().map(|(k, c)| (k.clone(), c.clone())),
                Enumeration::Unproved,
            )))
        } else {
            Value::Atom(Rc::new(Atom(scalars)))
        };
        out.insert(name.clone(), item);
    }
    Ok(Some(Value::Function(Rc::new(Function(out)))))
}

/// The bits of the structural sequence field at `path`: its length, and
/// each position up to the length. A position past the length holds the
/// first alternative, so a sequence has one encoding. A longer sequence or
/// an element outside the layout escapes it, as its tuple alternatives or
/// as the one-element sequence of the element.
fn sequence_field(
    cx: &mut Cx<'_>,
    layout: &Sequence,
    sequence: &Sequence,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let capacity = layout.slots.len();
    let mut within = OrderedMap::new();
    let mut beyond = OrderedMap::new();
    for (key, condition) in sequence.len.0.iter() {
        let fits = match key {
            Key::Int(length) => usize::try_from(*length).is_ok_and(|length| length <= capacity),
            // A spare length code of the layout, copied from a state.
            Key::Padding(_) => true,
            _ => {
                return Err(Error::Bug(
                    "a sequence length that is not an integer".to_owned(),
                ));
            }
        };
        if fits {
            within.insert(key.clone(), condition.clone());
        } else {
            beyond.insert(key.clone(), condition.clone());
        }
    }
    let outside = longer_escapes(cx, &beyond, sequence)?;
    dialect::layout_escape(
        cx,
        path,
        &outside,
        guard,
        "scalar assignment outside finite layout",
    )?;
    let covered = cx.manager.any(sequence.len.0.values())?;
    require_total(cx, &covered, path, guard)?;
    let length = Atom(within.clone());
    write_scalar(cx, &length, &sequence_path(path, 0)?, guard, out)?;
    for position in 0..capacity {
        // The lengths that reach this position and those that do not.
        let mut reach = Vec::new();
        let mut short = Vec::new();
        for (key, condition) in within.iter() {
            let Key::Int(length) = key else {
                continue;
            };
            if usize::try_from(*length).is_ok_and(|length| length > position) {
                reach.push(condition.clone());
            } else {
                short.push(condition.clone());
            }
        }
        let reach = cx.manager.any(&reach)?;
        let short = cx.manager.any(&short)?;
        let field = sequence_path(path, position + 1)?;
        let alphabet = cx
            .model
            .layout
            .get(&field)
            .and_then(|leaf| leaf.choices.clone())
            .ok_or_else(|| Error::Bug("a sequence position outside the layout".to_owned()))?;
        let mut value = Atom::default();
        let mut escaped = OrderedMap::new();
        let mut covered = cx.manager.not(&reach)?;
        if let Some(slot) = sequence.slots.get(position) {
            let slot = structural::scalar(cx, slot)?;
            let any = cx.manager.any(slot.0.values())?;
            covered = cx.manager.or(&covered, &any)?;
            for (key, condition) in slot.0.iter() {
                let holds = cx.manager.and(condition, &reach)?;
                if alphabet.contains(key) {
                    value.0.insert(key.clone(), holds);
                } else if !cx.manager.is_false(&holds) {
                    escaped.insert(Key::Tuple(vec![key.clone()]), holds);
                }
            }
        }
        dialect::layout_escape(
            cx,
            path,
            &escaped,
            guard,
            "scalar assignment outside finite layout",
        )?;
        let first = alphabet
            .first()
            .ok_or_else(|| Error::Bug("a sequence position without choices".to_owned()))?;
        let pinned = match value.0.get(first) {
            Some(before) => cx.manager.or(before, &short)?,
            None => short,
        };
        value.0.insert(first.clone(), pinned);
        require_total(cx, &covered, &field, guard)?;
        write_scalar(cx, &value, &field, guard, out)?;
    }
    Ok(())
}

/// The membership bits of the set field at `path`. A member outside the
/// layout escapes it, or is a missing coordinate of a narrowed field.
fn set_field(
    cx: &mut Cx<'_>,
    layout: &Members,
    members: &Members,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let mut outside = OrderedMap::new();
    for (key, condition) in members.items.iter() {
        if layout.items.contains_key(key) {
            continue;
        }
        let bit = match guard {
            Some(guard) if cx.model.refining => cx.manager.and(condition, guard)?,
            _ => condition.clone(),
        };
        if cx.manager.is_false(&bit) {
            continue;
        }
        let whole = match cx.model.whole_domains.get(path) {
            Some(Value::Members(domain)) => domain.items.contains_key(key),
            _ => false,
        };
        if !whole {
            outside.insert(key.clone(), bit);
            continue;
        }
        let coord = Coord {
            path: path.clone(),
            key: key.clone(),
        };
        if guard.is_none() {
            if !cx.model.initial_missing.contains(&coord) {
                cx.model.initial_missing.push(coord);
            }
        } else {
            let before = match cx.model.missing.get(&coord) {
                Some(known) => known.clone(),
                None => cx.manager.constant(false),
            };
            let joined = cx.manager.or(&before, &bit)?;
            cx.model.missing.insert(coord, joined);
        }
    }
    dialect::layout_escape(
        cx,
        path,
        &outside,
        guard,
        "set assignment outside finite layout",
    )?;
    for key in layout.items.keys() {
        let mut field = path.clone();
        field.push(key.clone());
        let bit = first_bit(cx, &field)?;
        let condition = match members.items.get(key) {
            Some(condition) => condition.clone(),
            None => cx.manager.constant(false),
        };
        out.insert(bit, condition);
    }
    Ok(())
}

/// The escapes of the lengths in `beyond`, past the layout: for each length
/// `l` and each element `e` at a position, the sequence of `l` copies of
/// `e`, where the length is `l` and the position holds `e`. Growing by
/// them gives the layout the length and every element, as the sequences
/// themselves would, without enumerating them.
fn longer_escapes(
    cx: &mut Cx<'_>,
    beyond: &OrderedMap<Key, Bdd>,
    sequence: &Sequence,
) -> Result<OrderedMap<Key, Bdd>, Error> {
    let mut outside: OrderedMap<Key, Bdd> = OrderedMap::new();
    for (key, condition) in beyond.iter() {
        let Key::Int(length) = key else {
            return Err(Error::Bug(
                "a sequence length that is not an integer".to_owned(),
            ));
        };
        if cx.manager.is_false(condition) {
            continue;
        }
        let length = usize::try_from(*length)
            .map_err(|_| Error::Bug("a negative sequence length".to_owned()))?;
        for position in 0..length {
            let slot = sequence
                .slots
                .get(position)
                .ok_or_else(|| Error::Bug("a sequence shorter than its length".to_owned()))?;
            let slot = structural::scalar(cx, slot)?;
            for (element, holds) in slot.0.iter() {
                if element.is_padding() {
                    continue;
                }
                let both = cx.manager.and(condition, holds)?;
                if cx.manager.is_false(&both) {
                    continue;
                }
                let escape = Key::Tuple(vec![element.clone(); length]);
                let joined = match outside.get(&escape) {
                    Some(before) => cx.manager.or(before, &both)?,
                    None => both,
                };
                outside.insert(escape, joined);
            }
        }
    }
    Ok(outside)
}

/// The bits of the scalar field at `path`: bit `i` holds where the
/// alternative's code has bit `i` set.
fn scalar_field(
    cx: &mut Cx<'_>,
    value: &Value,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let Some(leaf) = cx.model.layout.get(path) else {
        return Err(Error::Bug("a scalar field outside the layout".to_owned()));
    };
    let alphabet = leaf.choices.clone().unwrap_or_default();
    // A Boolean expression assigned to a field over `FALSE` and `TRUE`, or
    // a set assigned to a field over sets.
    let scalar;
    let value = match value {
        Value::Bool(function) => {
            scalar = ops::boolean_atom(cx, function)?;
            &scalar
        }
        Value::Members(_) if alphabet.iter().any(|key| matches!(key, Key::Subset(_))) => {
            scalar = ops::element(cx, value.clone())?;
            &scalar
        }
        other => other,
    };
    let Value::Atom(atom) = value else {
        return Err(Error::refusal("scalar assignment outside finite layout"));
    };
    let covered = cx.manager.any(atom.0.values())?;
    require_total(cx, &covered, path, guard)?;
    write_scalar(cx, atom, path, guard, out)
}

/// The bits of `atom` in the scalar field at `path`, once it is known total.
fn write_scalar(
    cx: &mut Cx<'_>,
    atom: &Atom,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let Some(leaf) = cx.model.layout.get(path) else {
        return Err(Error::Bug("a scalar field outside the layout".to_owned()));
    };
    let bits = leaf.bits.clone();
    let alphabet = leaf.choices.clone().unwrap_or_default();
    let outside: OrderedMap<Key, Bdd> = atom
        .0
        .iter()
        .filter(|(key, _)| !alphabet.contains(key))
        .map(|(key, condition)| (key.clone(), condition.clone()))
        .collect();
    dialect::layout_escape(
        cx,
        path,
        &outside,
        guard,
        "scalar assignment outside finite layout",
    )?;
    for (position, bit) in bits.iter().enumerate() {
        let mut terms = Vec::new();
        for (code, key) in alphabet.iter().enumerate() {
            if code >> position & 1 == 1 {
                terms.push(match atom.0.get(key) {
                    Some(condition) => condition.clone(),
                    None => cx.manager.constant(false),
                });
            }
        }
        let function = cx.manager.any(&terms)?;
        out.insert(*bit, function);
    }
    Ok(())
}

/// Fails with a bug when the value of the field at `path`, whose
/// alternatives hold in `covered`, has none in a state of the layout where
/// `guard` holds (in every state for `Init`) and no partial operator of an
/// action is recorded.
fn require_total(
    cx: &mut Cx<'_>,
    covered: &Bdd,
    path: &Path,
    guard: Option<&Bdd>,
) -> Result<(), Error> {
    if cx.manager.is_true(covered) {
        return Ok(());
    }
    let mut gap = cx.manager.not(covered)?;
    if let Some(guard) = guard {
        gap = cx.manager.and(&gap, guard)?;
    }
    if cx.manager.is_false(&gap) {
        return Ok(());
    }
    let legal = legal_codes(cx)?;
    gap = cx.manager.and(&gap, &legal)?;
    let partials: Vec<Bdd> = cx.model.action_partials.values().cloned().collect();
    for bad in &partials {
        let defined = cx.manager.not(bad)?;
        gap = cx.manager.and(&gap, &defined)?;
    }
    if cx.manager.is_false(&gap) {
        return Ok(());
    }
    Err(Error::Bug(format!(
        "a guarded value with no alternative for {path:?}"
    )))
}

/// The membership bit of the set field at `path`.
fn first_bit(cx: &Cx<'_>, path: &Path) -> Result<Bit, Error> {
    cx.model
        .layout
        .get(path)
        .and_then(|leaf| leaf.bits.first().copied())
        .ok_or_else(|| Error::Bug("a set member outside the layout".to_owned()))
}

/// Refuses an assignment that leaves the layout, or records its sources
/// while refining or deferring escapes. Base body of the
/// [`layout_escape`](crate::dialect::Dialect::layout_escape) hook.
///
/// # Errors
///
/// The refusal `reason` when an alternative outside the layout can hold (in
/// an action, where its guard holds in a state that is no padding code), or
/// a stop.
pub fn layout_escape(
    cx: &mut Cx<'_>,
    path: &Path,
    outside: &OrderedMap<Key, Bdd>,
    guard: Option<&Bdd>,
    reason: &'static str,
) -> Result<(), Error> {
    let _ = path;
    if outside.is_empty() {
        return Ok(());
    }
    let invalid = cx.manager.any(outside.values())?;
    match guard {
        // Recorded, the sources are refused only once one is reached.
        Some(guard) if cx.model.refining || cx.model.defer_escapes => {
            let emitted = cx.manager.and(guard, &invalid)?;
            cx.model.add_invalid(cx.manager, &emitted)?;
            Ok(())
        }
        // In an action, an alternative outside the layout matters only
        // where the witness's guard holds: elsewhere TLC and Core never
        // take the step, as in `count < 2 /\ count' = count + 1` at the
        // bound.
        Some(guard) => {
            let mut emitted = cx.manager.and(guard, &invalid)?;
            // A padding code is no state: a value read from one, such as
            // `y` in `x \cup {y}`, need not be in any layout.
            if !cx.manager.is_false(&emitted) {
                let legal = legal_codes(cx)?;
                emitted = cx.manager.and(&emitted, &legal)?;
            }
            require(cx.manager.is_false(&emitted), reason)
        }
        None => require(cx.manager.is_false(&invalid), reason),
    }
}

/// Builds the initial states from the ground witnesses of `Init`. Base
/// body of the [`build_initial`](crate::dialect::Dialect::build_initial)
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
        let constant = cx.manager.is_true(&guard) || cx.manager.is_false(&guard);
        require(constant, "nonconstant Init guard")?;
        if cx.manager.is_false(&guard) {
            return Ok(());
        }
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

/// One conjunct of a [`large_product`]: its variable, its choice and the
/// scalars it offers.
pub type Conjunct = (VarId, Choice, Vec<Key>);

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
fn product_conjuncts(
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
