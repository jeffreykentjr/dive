//! Probe events of the bind pipeline.
//!
//! One emitter per stage of `SourceModel.__init__`, called by
//! [`bind::source_model`](crate::bind::source_model) and
//! [`bind::bound`](crate::bind::bound) at the point where the Python probe
//! (class `Probed`) emitted the event, so the frozen digests still hold. An
//! emitter does nothing when the probe is not [enabled](crate::probe::Probe::enabled).
//!
//! The slice that ports the step a stage reports writes its emitter here:
//! K1 `constants`; K2 `assume` and `spec`; K3 `layout.types`,
//! `layout.leaves` and `variables`; K4 `init`, `constraint`, `property` and
//! `witness`; K5 `effects` and `partitions`.

use std::collections::HashMap;

use dive_bdd::BddManager as _;
use dive_bdd::Var;

use crate::bdd::{Bdd, Bit};
use crate::error::Error;
use crate::model::{Assigned, Bits, Cx, Effect, Parts, Types};
use crate::partition;
use crate::probe::encode;
use crate::pyjson::Json;
use crate::pyrepr;
use crate::report::Row;
use crate::value::Value;

/// The stages of this area, in pipeline order.
pub const STAGES: &[&str] = &[
    "constants",
    "assume",
    "spec",
    "layout.types",
    "layout.leaves",
    "variables",
    "init",
    "constraint",
    "property",
    "witness",
    "effects",
    "partitions",
];

/// `constants`: the model's constants in document order and its overrides
/// as `[definition index, value]`, as engine values.
///
/// # Errors
///
/// A stop.
pub fn constants(cx: &mut Cx<'_>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let mut constants = Vec::with_capacity(cx.model.constants.len());
    for constant in &cx.model.constants {
        constants.push(match constant {
            Some(value) => encode::value(cx.manager, cx.probe, value)?,
            // A constant an orbit proof leaves unassigned is Python's `None`.
            None => Json::object([("python", Json::from("None"))]),
        });
    }
    let mut overrides = Vec::with_capacity(cx.model.overrides.len());
    for (definition, value) in cx.model.overrides.iter() {
        overrides.push(Json::Array(vec![
            Json::from(u64::from(definition.0)),
            encode::value(cx.manager, cx.probe, value)?,
        ]));
    }
    let mut fields = Row::new();
    fields
        .insert("constants", Json::Array(constants))
        .insert("overrides", Json::Array(overrides));
    cx.probe.event("constants", &fields);
    Ok(())
}

/// `assume[i]`: the name and the value of one `ASSUME`, before it is
/// required to hold. An unnamed `ASSUME` has the empty name.
///
/// # Errors
///
/// A stop.
pub fn assume(cx: &mut Cx<'_>, name: &str, value: &Value) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let value = encode::value(cx.manager, cx.probe, value)?;
    let mut fields = Row::new();
    fields.insert("name", name).insert("value", value);
    cx.probe.event("assume", &fields);
    Ok(())
}

/// `spec`: the checked `SPECIFICATION`, or none.
///
/// # Errors
///
/// None; the emitters' signature.
pub fn spec(cx: &mut Cx<'_>, name: Option<&str>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let mut fields = Row::new();
    fields.insert("name", name);
    cx.probe.event("spec", &fields);
    Ok(())
}

/// `layout.types`: the bound of each variable as allocation receives it,
/// the permuted model values, and the model's `whole_domains`.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a
/// variable outside the document.
pub fn layout_types(cx: &mut Cx<'_>, types: &Types, atoms: &[String]) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let mut bounds = Vec::with_capacity(types.len());
    for (var, bound) in types.iter() {
        let name = cx.model.names.get(var.index()).cloned().ok_or_else(|| {
            Error::Bug(format!("state variable {} is outside the document", var.0))
        })?;
        bounds.push(Json::Array(vec![
            Json::from(name),
            encode::value(cx.manager, cx.probe, bound)?,
        ]));
    }
    let mut reprs = Vec::with_capacity(atoms.len());
    for atom in atoms {
        reprs.push(Json::from(pyrepr::str_repr(atom)?));
    }
    let mut domains = Vec::with_capacity(cx.model.whole_domains.len());
    for (path, domain) in cx.model.whole_domains.iter() {
        domains.push(Json::Array(vec![
            encode::keys(path)?,
            encode::value(cx.manager, cx.probe, domain)?,
        ]));
    }
    let mut fields = Row::new();
    fields
        .insert("types", Json::Array(bounds))
        .insert("atoms", Json::Array(reprs))
        .insert("whole_domains", Json::Array(domains));
    cx.probe.event("layout.types", &fields);
    Ok(())
}

/// The name of a state bit.
fn bit_name(cx: &Cx<'_>, bit: Bit) -> Result<String, Error> {
    cx.manager
        .name(bit.current())
        .map(str::to_owned)
        .ok_or_else(|| Error::Bug(format!("state bit {} is not declared", bit.0)))
}

/// The ordering group of a state bit.
fn group(cx: &Cx<'_>, bit: Bit) -> Result<i64, Error> {
    cx.model
        .groups
        .get(bit.0 as usize)
        .copied()
        .ok_or_else(|| Error::Bug(format!("state bit {} has no group", bit.0)))
}

/// Each permuted bit's lane and slot among the model's roles.
fn lanes(cx: &Cx<'_>) -> HashMap<Bit, (usize, usize)> {
    let mut lanes = HashMap::new();
    for (lane, bits) in cx.model.roles.iter().enumerate() {
        for (slot, &bit) in bits.iter().enumerate() {
            lanes.insert(bit, (lane, slot));
        }
    }
    lanes
}

/// `layout.leaves[i]`: one event per field of the model's layout, in
/// allocation order.
///
/// # Errors
///
/// [`Error::Bug`] for a field
/// without bits.
pub fn layout_leaves(cx: &mut Cx<'_>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let lanes = lanes(cx);
    let mut events = Vec::with_capacity(cx.model.layout.len());
    for (path, leaf) in cx.model.layout.iter() {
        let first = *leaf
            .bits
            .first()
            .ok_or_else(|| Error::Bug("a layout field has no bit".to_owned()))?;
        let mut bits = Vec::with_capacity(leaf.bits.len());
        for &bit in &leaf.bits {
            bits.push(Json::from(bit_name(cx, bit)?));
        }
        let choices = match &leaf.choices {
            Some(choices) => encode::keys(choices)?,
            None => Json::Null,
        };
        let role = match lanes.get(&first) {
            Some(&(lane, _)) => Json::from(lane),
            None => Json::from(-1_i64),
        };
        let mut fields = Row::new();
        fields
            .insert("path", encode::keys(path)?)
            .insert("bits", Json::Array(bits))
            .insert("choices", choices)
            .insert("group", group(cx, first)?)
            .insert("role", role);
        events.push(fields);
    }
    for fields in &events {
        cx.probe.event("layout.leaves", fields);
    }
    Ok(())
}

/// `variables[i]`: one event per state bit, in allocation order.
///
/// # Errors
///
/// [`Error::Bug`] for a bit the manager does not declare.
pub fn variables(cx: &mut Cx<'_>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let lanes = lanes(cx);
    let mut events = Vec::with_capacity(cx.model.width as usize);
    for bit in cx.model.variables() {
        let level = |var| {
            cx.manager
                .native()
                .level_of_var(var)
                .ok_or_else(|| Error::Bug(format!("state bit {} is not declared", bit.0)))
        };
        let role = match lanes.get(&bit) {
            Some(&(lane, slot)) => Json::Array(vec![Json::from(lane), Json::from(slot)]),
            None => Json::Null,
        };
        let mut fields = Row::new();
        fields
            .insert("name", bit_name(cx, bit)?)
            .insert("level", u64::from(level(bit.current())?))
            .insert("next_level", u64::from(level(bit.next())?))
            .insert("group", group(cx, bit)?)
            .insert("role", role);
        events.push(fields);
    }
    for fields in &events {
        cx.probe.event("variables", fields);
    }
    Ok(())
}

/// `init`: the initial states, the generated count and the members `Init`
/// needs outside a narrowed field, as the sorted `repr`s of their
/// `(path, member)` pairs.
///
/// # Errors
///
/// A stop.
pub fn init(cx: &mut Cx<'_>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let initial = encode::function(cx.manager, cx.probe, &cx.model.initial)?;
    let mut missing = Vec::with_capacity(cx.model.initial_missing.len());
    for coord in &cx.model.initial_missing {
        missing.push(pyrepr::coord_repr(&coord.path, &coord.key)?);
    }
    missing.sort();
    let mut fields = Row::new();
    fields
        .insert("initial", initial)
        .insert("generated", cx.model.initial_generated.clone())
        .insert("missing", missing);
    cx.probe.event("init", &fields);
    Ok(())
}

/// `constraint`: the model's constraint.
///
/// # Errors
///
/// A stop.
pub fn constraint(cx: &mut Cx<'_>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let constraint = encode::function(cx.manager, cx.probe, &cx.model.constraint)?;
    let mut fields = Row::new();
    fields.insert("constraint", constraint);
    cx.probe.event("constraint", &fields);
    Ok(())
}

/// `property[i]`: one event per entry of the model's properties.
///
/// # Errors
///
/// A stop.
pub fn properties(cx: &mut Cx<'_>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let properties = cx.model.properties.clone();
    for (name, predicate) in properties {
        let predicate = encode::function(cx.manager, cx.probe, &predicate)?;
        let mut fields = Row::new();
        fields.insert("name", name).insert("predicate", predicate);
        cx.probe.event("property", &fields);
    }
    Ok(())
}

/// `witness[i]`: one enumerated action witness: its guard, the variables it
/// assigns in assignment order, and the bits it changes.
///
/// # Errors
///
/// A stop.
pub fn witness(
    cx: &mut Cx<'_>,
    guard: &Bdd,
    assigned: &Assigned,
    change: &Bits,
) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let guard = encode::function(cx.manager, cx.probe, guard)?;
    let names: Vec<Json> = assigned
        .keys()
        .map(|var| Json::from(cx.model.names.get(var.index()).cloned().unwrap_or_default()))
        .collect();
    let change = encode::update(cx.manager, cx.probe, change)?;
    let mut fields = Row::new();
    fields
        .insert("guard", guard)
        .insert("assigned", Json::Array(names))
        .insert("change", change);
    cx.probe.event("witness", &fields);
    Ok(())
}

/// `effects[i]`: one event per entry of the model's merged action list.
///
/// # Errors
///
/// A stop.
pub fn effects(cx: &mut Cx<'_>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    let actions = cx.model.action_effects.clone();
    for (guard, effect) in actions {
        let guard = encode::function(cx.manager, cx.probe, &guard)?;
        let map: Bits = effect.iter().cloned().collect();
        let update = encode::update(cx.manager, cx.probe, &map)?;
        let mut fields = Row::new();
        fields.insert("guard", guard).insert("update", update);
        cx.probe.event("effects", &fields);
    }
    Ok(())
}

/// The name of a manager variable.
fn var_name(cx: &Cx<'_>, var: Var) -> Result<Json, Error> {
    cx.manager
        .name(var)
        .map(Json::from)
        .ok_or_else(|| Error::Bug("a relation reads an unnamed bit".to_owned()))
}

/// `partitions[i]`: one event per distinct effect, in the order the effects
/// first occur: the indices of the merged actions with that effect, and
/// each partition's relation, quantified bits and renaming, in image order.
/// The model builds its partitions here, as a search would.
///
/// # Errors
///
/// A stop.
pub fn partitions(cx: &mut Cx<'_>) -> Result<(), Error> {
    if !cx.probe.enabled() {
        return Ok(());
    }
    partition::actions(cx)?;
    let built: Vec<(Effect, Parts)> = match &cx.model.effect_parts {
        Some(parts) => parts
            .iter()
            .map(|(effect, parts)| (effect.clone(), parts.clone()))
            .collect(),
        None => Vec::new(),
    };
    for (effect, parts) in built {
        let users: Vec<Json> = cx
            .model
            .action_effects
            .iter()
            .enumerate()
            .filter(|(_, (_, other))| *other == effect)
            .map(|(index, _)| Json::from(index))
            .collect();
        let mut relations = Vec::with_capacity(parts.len());
        for part in parts.iter() {
            let relation = encode::function(cx.manager, cx.probe, &part.relation)?;
            let mut quantify = Vec::with_capacity(part.quantify.len());
            for var in &part.quantify {
                quantify.push(var_name(cx, *var)?);
            }
            let mut rename = Vec::with_capacity(part.rename.len());
            for (primed, current) in &part.rename {
                rename.push(Json::Array(vec![
                    var_name(cx, *primed)?,
                    var_name(cx, *current)?,
                ]));
            }
            relations.push(Json::object([
                ("relation", relation),
                ("quantify", Json::Array(quantify)),
                ("rename", Json::Array(rename)),
            ]));
        }
        let mut fields = Row::new();
        fields
            .insert("effects", Json::Array(users))
            .insert("parts", Json::Array(relations));
        cx.probe.event("partitions", &fields);
    }
    Ok(())
}
