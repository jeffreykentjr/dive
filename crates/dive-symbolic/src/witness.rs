//! Counterexample candidates.
//!
//! A [`Trace`] is the engine's claim of a shortest path to a violation. It is
//! a candidate: `dive-api` replays it through the independent validator and
//! only then reports a violation.
//!
//! [`witness`] picks one state of the violating states, then walks back one
//! layer at a time: the predecessors of the state picked under each action
//! in action order, inside the previous layer and the `CONSTRAINT`, until
//! one action has some, and one of those is picked. Every pick is the state
//! CUDD's `pick` gives, so the trace is the Python engine's. [`decode`]
//! turns a picked state into the trace value form.
//!
//! Ported from `scripts/symbolic/engine.py` (`decode`, `witness`).

use num_bigint::BigInt;

use dive_bdd::Var;
use dive_ir::VarId;

use crate::allocate::sequence_path;
use crate::bdd::{Bdd, Bit};
use crate::dialect;
use crate::error::{Error, require};
use crate::formats;
use crate::model::{Cx, Path, Point};
use crate::ordered::OrderedMap;
use crate::partition;
use crate::pyjson::{self, Json};
use crate::pyrepr::Key;
use crate::report::Ending;
use crate::step_box;
use crate::value::Value;

/// The values of one state, by variable name in declaration order, in the
/// trace value form.
pub type StateValues = OrderedMap<String, Json>;

/// An unvalidated counterexample.
///
/// ```
/// use dive_symbolic::pyjson;
/// use dive_symbolic::report::Ending;
/// use dive_symbolic::witness::Trace;
///
/// let trace = Trace {
///     variables: vec!["on".into()],
///     states: vec![[("on".to_owned(), false.into())].into_iter().collect()],
///     ending: Ending::Deadlock,
/// };
/// assert_eq!(
///     pyjson::dumps(&trace.to_json())?,
///     r#"{"format": "dive-trace", "version": 1, "variables": ["on"], "states": [{"values": {"on": false}}], "ending": {"kind": "deadlock"}}"#
/// );
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct Trace {
    /// The state variables in declaration order.
    pub variables: Vec<String>,
    /// The states, initial state first.
    pub states: Vec<StateValues>,
    /// What the last state shows.
    pub ending: Ending,
}

fn document(variables: &[String], states: &[StateValues], ending: Json) -> Json {
    let states = states
        .iter()
        .map(|values| Json::object([("values", Json::Object(values.clone()))]))
        .collect();
    Json::object([
        ("format", Json::from(formats::TRACE)),
        ("version", Json::from(u64::from(formats::TRACE_VERSION))),
        (
            "variables",
            Json::Array(
                variables
                    .iter()
                    .map(|name| Json::from(name.as_str()))
                    .collect(),
            ),
        ),
        ("states", Json::Array(states)),
        ("ending", ending),
    ])
}

impl Trace {
    /// The `dive-trace` document, with the Python engine's key order.
    #[must_use]
    pub fn to_json(&self) -> Json {
        let mut document = document(&self.variables, &self.states, self.ending.to_json());
        if let (
            Ending::Lasso { property, .. } | Ending::Stuttering { property },
            Json::Object(members),
        ) = (&self.ending, &mut document)
        {
            members.insert(
                "properties".to_owned(),
                Json::Array(vec![Json::from(property.as_str())]),
            );
        }
        if let (Ending::BadPrefix { .. }, Json::Object(members)) = (&self.ending, &mut document) {
            members.insert(
                "version".to_owned(),
                Json::from(u64::from(formats::BAD_PREFIX_TRACE_VERSION)),
            );
        }
        document
    }
}

/// The values of the state at `point`, one per state variable in
/// declaration order. Base body of the
/// [`decode`](crate::dialect::Dialect::decode) hook.
///
/// A function is `{"fcn": [[key, value], ...]}` in its domain's order (a
/// record whose fields are not all scalars is `{"record": {...}}`), a
/// set `{"set": [...]}` of the members whose bit is set, and a scalar the
/// alternative its bits encode: a model value `{"model": name}`, a record
/// `{"record": {...}}`, a tuple `{"seq": [...]}`, a set of scalars
/// `{"set": [...]}`, or a Boolean, string or integer as itself.
///
/// # Errors
///
/// The refusal `invalid encoded scalar in witness` for a spare bit
/// pattern, or [`Error::Bug`] for a point or layout that does not match the
/// model.
pub fn decode(cx: &mut Cx<'_>, point: &Point) -> Result<StateValues, Error> {
    let model = &*cx.model;
    let mut values = StateValues::new();
    for (index, name) in model.names.iter().enumerate() {
        let var = VarId(u32::try_from(index).map_err(|_| bug("a variable index"))?);
        let schema = model
            .state
            .get(&var)
            .ok_or_else(|| bug("a state variable without a layout"))?;
        let path = vec![Key::Model(name.clone())];
        values.insert(name.clone(), read(model, point, schema, &path)?);
    }
    Ok(values)
}

/// Python's `read(schema, path)`. The depth is the layout's, which the
/// layout builder already walked under the nesting limit.
fn read(
    model: &crate::model::Model,
    point: &Point,
    schema: &Value,
    path: &Path,
) -> Result<Json, Error> {
    match schema {
        Value::Function(function) if model.records.contains(path) => {
            let mut fields = Vec::with_capacity(function.0.len());
            for (key, value) in function.0.iter() {
                let Key::Str(name) = key else {
                    return Err(bug("a record field that is not a string"));
                };
                let mut inner = path.clone();
                inner.push(key.clone());
                fields.push((name.clone(), read(model, point, value, &inner)?));
            }
            Ok(Json::object([("record", Json::object(fields))]))
        }
        Value::Function(function) => {
            let mut pairs = Vec::with_capacity(function.0.len());
            for (key, value) in function.0.iter() {
                let mut inner = path.clone();
                inner.push(key.clone());
                pairs.push(Json::Array(vec![
                    scalar(key)?,
                    read(model, point, value, &inner)?,
                ]));
            }
            Ok(Json::object([("fcn", Json::Array(pairs))]))
        }
        Value::Sparse(map) => {
            let mut pairs = Vec::new();
            for key in map.0.keys() {
                let mut inner = path.clone();
                inner.push(key.clone());
                let Key::Tuple(slot) = code_key(model, point, &inner)? else {
                    return Err(Error::refusal(INVALID_SCALAR));
                };
                match slot.as_slice() {
                    [] => (),
                    [item] => pairs.push(Json::Array(vec![scalar(key)?, scalar(item)?])),
                    _ => return Err(Error::refusal(INVALID_SCALAR)),
                }
            }
            Ok(Json::object([("fcn", Json::Array(pairs))]))
        }
        Value::Members(members) => {
            let mut items = Vec::new();
            for key in members.items.keys() {
                let mut inner = path.clone();
                inner.push(key.clone());
                let bit = leaf(model, &inner)?
                    .bits
                    .first()
                    .copied()
                    .ok_or_else(|| bug("a set member's field without a bit"))?;
                if bit_value(point, bit)? {
                    items.push(scalar(key)?);
                }
            }
            Ok(Json::object([("set", Json::Array(items))]))
        }
        Value::Sequence(layout) => {
            let length = match code_key(model, point, &sequence_path(path, 0)?)? {
                Key::Int(length) => usize::try_from(*length).ok(),
                _ => None,
            };
            let length = length
                .filter(|&length| length <= layout.slots.len())
                .ok_or_else(|| Error::refusal(INVALID_SCALAR))?;
            let mut items = Vec::with_capacity(length);
            for position in 1..=length {
                items.push(scalar(code_key(
                    model,
                    point,
                    &sequence_path(path, position)?,
                )?)?);
            }
            Ok(Json::object([("seq", Json::Array(items))]))
        }
        _ => scalar(code_key(model, point, path)?),
    }
}

/// The alternative the bits of the scalar field at `path` encode.
fn code_key<'m>(
    model: &'m crate::model::Model,
    point: &Point,
    path: &Path,
) -> Result<&'m Key, Error> {
    let field = leaf(model, path)?;
    let mut code = 0_usize;
    for (position, &bit) in field.bits.iter().enumerate() {
        if bit_value(point, bit)? {
            let weight = u32::try_from(position)
                .ok()
                .and_then(|shift| 1_usize.checked_shl(shift))
                .ok_or_else(|| bug("a scalar field wider than its alphabet"))?;
            code += weight;
        }
    }
    field
        .choices
        .as_ref()
        .and_then(|choices| choices.get(code))
        .ok_or_else(|| bug("a scalar code outside its alphabet"))
}

/// Python's `scalar(key)`: the trace form of a scalar alternative.
fn scalar(key: &Key) -> Result<Json, Error> {
    Ok(match key {
        Key::Model(name) => Json::object([("model", Json::from(name.as_str()))]),
        Key::Bool(value) => Json::from(*value),
        Key::Record(fields) => {
            let mut record = OrderedMap::new();
            for (name, value) in fields {
                record.insert(name.clone(), scalar(value)?);
            }
            Json::object([("record", Json::Object(record))])
        }
        Key::Subset(items) => Json::object([(
            "set",
            Json::Array(items.iter().map(scalar).collect::<Result<_, _>>()?),
        )]),
        Key::Tuple(items) => Json::object([(
            "seq",
            Json::Array(items.iter().map(scalar).collect::<Result<_, _>>()?),
        )]),
        Key::Str(text) => Json::from(text.as_str()),
        Key::Int(value) => pyjson::integer(&BigInt::from(*value)),
        Key::BigInt(value) => pyjson::integer(value),
        Key::Padding(_) => return Err(Error::refusal(INVALID_SCALAR)),
    })
}

/// The refusal for a picked state whose scalar field holds a spare bit
/// pattern.
pub const INVALID_SCALAR: &str = "invalid encoded scalar in witness";

/// The refusal for a state of a layer that no action reaches from the
/// layer before: the layers do not belong to the model's relation.
pub const MISSING_PREDECESSOR: &str = "missing predecessor";

fn leaf<'m>(model: &'m crate::model::Model, path: &Path) -> Result<&'m crate::model::Leaf, Error> {
    model
        .layout
        .get(path)
        .ok_or_else(|| bug("a layout path without a field"))
}

fn bit_value(point: &Point, bit: Bit) -> Result<bool, Error> {
    usize::try_from(bit.0)
        .ok()
        .and_then(|index| point.get(index).copied())
        .ok_or_else(|| bug("a picked state without one of its bits"))
}

fn bug(what: &str) -> Error {
    Error::Bug(format!("witness decoding: {what}"))
}

/// A shortest path through `layers` that ends in `target`, the violating
/// states of the last layer. Base body of the
/// [`witness`](crate::dialect::Dialect::witness) hook.
///
/// From the last layer back, the state picked is decoded through the
/// [`decode`](crate::dialect::Dialect::decode) hook; its predecessors are
/// the states of the layer before, inside the `CONSTRAINT`, that the first
/// action able to reach it, in action order, reaches it from. Each
/// partition's relation is applied backwards, last partition first.
///
/// # Errors
///
/// The refusal [`MISSING_PREDECESSOR`] when no action reaches a picked
/// state from the layer before, the [`decode`] hook's error, a stop, or
/// [`Error::Bug`] for no layers or an empty `target`.
pub fn witness(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    target: &Bdd,
    ending: &Ending,
) -> Result<Trace, Error> {
    let states = backtrack(cx, layers, target, Some(ending))?;
    Ok(Trace {
        variables: cx.model.names.clone(),
        states,
        ending: ending.clone(),
    })
}

/// One longest admitted behavior, using the exact-depth layers of this
/// search. No example exists if even the first layer is inadmissible.
pub(crate) fn example(cx: &mut Cx<'_>, layers: &[Bdd]) -> Result<Option<Json>, Error> {
    for (index, layer) in layers.iter().enumerate().rev() {
        let target = cx.manager.and(layer, &cx.model.constraint)?;
        if !cx.manager.is_false(&target) {
            let states = backtrack(cx, &layers[..=index], &target, None)?;
            let ending = Json::object([("kind", Json::from("behavior"))]);
            return Ok(Some(document(&cx.model.names, &states, ending)));
        }
    }
    Ok(None)
}

fn backtrack(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    target: &Bdd,
    ending: Option<&Ending>,
) -> Result<Vec<StateValues>, Error> {
    let bits: Vec<Bit> = cx.model.variables().collect();
    let actions = crate::schedule::expansion(cx)?;
    // Only the last step of a path can be one an `ACTION_CONSTRAINT` rejects.
    let rejected = partition::excluded(cx)?;
    // The last step of an action-property counterexample is one that breaks
    // the property.
    let breaking = match ending {
        Some(Ending::Property { name }) => Some(step_box::last_steps(cx, name)?),
        _ => None,
    };
    let mut target = target.clone();
    let mut path = Vec::with_capacity(layers.len());
    for depth in (0..layers.len()).rev() {
        let point = cx
            .manager
            .pick(&target, &bits)?
            .ok_or_else(|| bug("an empty set of states to pick from"))?;
        path.push(dialect::decode(cx, &point)?);
        let Some(previous) = depth.checked_sub(1).and_then(|before| layers.get(before)) else {
            continue;
        };
        let literals: Vec<(Bit, bool)> = bits.iter().copied().zip(point).collect();
        let cube = cx.manager.cube(&literals)?;
        let admitted = cx.manager.and(previous, &cx.model.constraint)?;
        let (first, last): (&[_], &[_]) = if ending.is_none() || depth + 1 != layers.len() {
            (&actions, &[])
        } else if let Some(breaking) = &breaking {
            (breaking, &[])
        } else {
            (&actions, &rejected)
        };
        for (guard, parts) in first.iter().chain(last) {
            let pred = predecessors(cx, &cube, parts)?;
            let enabled = cx.manager.and(&admitted, guard)?;
            target = cx.manager.and(&enabled, &pred)?;
            if !cx.manager.is_false(&target) {
                break;
            }
        }
        require(!cx.manager.is_false(&target), MISSING_PREDECESSOR)?;
    }
    path.reverse();
    Ok(path)
}

/// Sources whose updates under one action lead to at least one of
/// `target`. The caller intersects this with the action guard.
pub(crate) fn predecessors(
    cx: &mut Cx<'_>,
    target: &Bdd,
    parts: &crate::model::Parts,
) -> Result<Bdd, Error> {
    let mut pred = target.clone();
    for part in parts.iter().rev() {
        let back: Vec<(Var, Var)> = part.rename.iter().map(|&(next, now)| (now, next)).collect();
        let primed = cx.manager.rename(&pred, &back)?;
        let next: Vec<Var> = part.rename.iter().map(|&(next, _)| next).collect();
        pred = cx.manager.and_exists(&primed, &part.relation, &next)?;
    }
    Ok(pred)
}
