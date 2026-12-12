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
//! fields are narrowed: then the sources that emit it are recorded, as
//! `invalid_sources` or, for a member of the field's full domain, as a
//! missing coordinate.
//!
//! Ported from `scripts/symbolic/engine.py` (`encode`, `layout_escape`,
//! `build_initial`, `record_initial`).

use dive_ir::ExprId;

use crate::bdd::{Bdd, Bit};
use crate::branches::Call;
use crate::dialect;
use crate::error::{Coord, Error, require};
use crate::model::{Assigned, Bits, Cx, Env, Path};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Members, Value};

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
            let Value::Function(values) = value else {
                return Err(Error::refusal("function domain mismatch"));
            };
            require(
                fields.0.len() == values.0.len()
                    && fields.0.keys().all(|key| values.0.contains_key(key)),
                "function domain mismatch",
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
        _ => scalar_field(cx, value, path, guard, out),
    }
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
    let bits = leaf.bits.clone();
    let alphabet = leaf.choices.clone().unwrap_or_default();
    // A Boolean expression assigned to a field over `FALSE` and `TRUE`.
    let scalar;
    let value = match value {
        Value::Bool(function) => {
            scalar = ops::boolean_atom(cx, function)?;
            &scalar
        }
        other => other,
    };
    let Value::Atom(atom) = value else {
        return Err(Error::refusal("scalar assignment outside finite layout"));
    };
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

/// The membership bit of the set field at `path`.
fn first_bit(cx: &Cx<'_>, path: &Path) -> Result<Bit, Error> {
    cx.model
        .layout
        .get(path)
        .and_then(|leaf| leaf.bits.first().copied())
        .ok_or_else(|| Error::Bug("a set member outside the layout".to_owned()))
}

/// Refuses an assignment that leaves the layout, or records its sources
/// while refining. Base body of the
/// [`layout_escape`](crate::dialect::Dialect::layout_escape) hook.
///
/// # Errors
///
/// The refusal `reason` when an alternative outside the layout can hold (in
/// an action, where its guard holds), or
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
        Some(guard) if cx.model.refining => {
            let emitted = cx.manager.and(guard, &invalid)?;
            cx.model.invalid_sources = cx.manager.or(&cx.model.invalid_sources, &emitted)?;
            Ok(())
        }
        // In an action, an alternative outside the layout matters only
        // where the witness's guard holds: elsewhere TLC and Core never
        // take the step, as in `count < 2 /\ count' = count + 1` at the
        // bound.
        Some(guard) => {
            let emitted = cx.manager.and(guard, &invalid)?;
            require(cx.manager.is_false(&emitted), reason)
        }
        None => require(cx.manager.is_false(&invalid), reason),
    }
}

/// Builds the initial states from the ground witnesses of `Init`. Base
/// body of the [`build_initial`](crate::dialect::Dialect::build_initial)
/// hook.
///
/// # Errors
///
/// The refusals `Init exceeds 100000 expanded witnesses`, `nonconstant Init
/// guard` and `nonground Init`, the walk's and the encoding's refusals, or
/// a stop.
pub fn build_initial(cx: &mut Cx<'_>, init: ExprId) -> Result<(), Error> {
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
