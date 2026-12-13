//! Inferred layouts.
//!
//! Without a layout operator named and without a top-level `TypeInvariant`,
//! a property proof reads the layout from the values `Init` assigns
//! ([`initial_layout`]). Each trial binds the relation over its layout and
//! records, through the `layout_escape` hook ([`escape`]), the alternatives
//! an enabled assignment leaves it for; the next trial binds over the layout
//! grown by them ([`grow_layout`]). [`crate::property::model::bind_property`]
//! runs the trials and uses a relation only once no assignment escapes it.
//!
//! Ported from `scripts/symbolic/property_proof.py` (`value_layout`,
//! `join_layout`, `grow_layout`, and the inferred paths of `layout_types`
//! and `layout_escape`), with its refusals in its order.

use std::cell::RefCell;

use crate::bdd::Bdd;
use crate::branches::Call;
use crate::dialect;
use crate::encode;
use crate::error::{Error, require};
use crate::model::{Assigned, Cx, Env, Path, Types};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::{self, Key};
use crate::value::{Members, Value};

/// The most trials `bind_property` binds before it gives up.
pub const TRIALS: usize = 8;

/// The most `Init` witnesses the inference expands.
pub const INIT_LIMIT: usize = crate::encode::INIT_LIMIT;

/// The most alternatives a grown layout may give one field.
pub const FIELD_LIMIT: usize = 256;

/// The alternatives enabled assignments escape an inferred layout to, by
/// variable name, each in the order first found.
pub type Escapes = OrderedMap<String, Vec<Key>>;

/// The layout read from the values of `Init`: the inferred branch of
/// `layout_types` on the first trial. Every ground witness of `Init` must
/// assign every variable; a variable's bound joins the layouts of its
/// values ([`value_layout`], [`join_layout`]).
///
/// # Errors
///
/// The refusals `Init exceeds 100000 expanded witnesses`, `incomplete
/// inferred Init layout`, `no initial values for inferred layout`, those of
/// [`value_layout`] and [`join_layout`], the walk's refusals, or a stop.
pub fn initial_layout(cx: &mut Cx<'_>) -> Result<Types, Error> {
    let init = cx.model.doc.init;
    // A product too large to enumerate, for a dialect that then builds it
    // as a predicate: each variable's bound joins the layouts of the values
    // its conjunct offers, in the order the enumeration would meet them.
    let product = if cx.dialect.initial_predicate() && !cx.model.refining {
        encode::large_product(cx, init)?
    } else {
        None
    };
    if let Some(choices) = product {
        let mut found = Types::new();
        for (var, _, keys) in choices {
            let mut joined: Option<Value> = None;
            for key in &keys {
                let value = ops::atom(cx, key)?;
                let bound = value_layout(cx, &value)?;
                joined = Some(match joined {
                    Some(known) => join_layout(cx, &known, &bound)?,
                    None => bound,
                });
            }
            if let Some(joined) = joined {
                found.insert(var, joined);
            }
        }
        return Ok(found);
    }
    let env = Env::default();
    let unassigned = Assigned::new();
    let call = Call {
        expr: cx.model.doc.init,
        env: &env,
        init: true,
        guard: cx.manager.constant(true),
        assigned: &unassigned,
        action_conjunct: false,
    };
    let width = cx.model.names.len();
    let mut found = Types::new();
    let mut index = 0_usize;
    dialect::branches(cx, &call, &mut |cx, guard, values| {
        require(index < INIT_LIMIT, "Init exceeds 100000 expanded witnesses")?;
        index += 1;
        if cx.manager.is_false(&guard) {
            return Ok(());
        }
        // Assigned keys are distinct state variables, so the key sets are
        // equal exactly when every variable is assigned.
        require(
            cx.manager.is_true(&guard) && values.len() == width,
            "incomplete inferred Init layout",
        )?;
        for (var, value) in values.iter() {
            let bound = value_layout(cx, value)?;
            let joined = match found.get(var) {
                Some(known) => join_layout(cx, known, &bound)?,
                None => bound,
            };
            found.insert(*var, joined);
        }
        Ok(())
    })?;
    require(
        found.len() == width,
        "no initial values for inferred layout",
    )?;
    Ok(found)
}

/// The layout of one ground value of `Init`: a Boolean ranges over both
/// truth values, a scalar over its alternative, a set over the subsets of
/// its members, and a function over the functions from its domain to the
/// joined layouts of its values.
///
/// # Errors
///
/// The refusals `nonground Boolean in inferred Init layout`, `nonground
/// value in inferred Init layout`, `unsupported value in inferred Init
/// layout`, those of [`join_layout`], or a stop.
pub fn value_layout(cx: &mut Cx<'_>, value: &Value) -> Result<Value, Error> {
    cx.nested(|cx| match value {
        Value::Bool(function) => {
            let ground = cx.manager.is_true(function) || cx.manager.is_false(function);
            require(ground, "nonground Boolean in inferred Init layout")?;
            let truth = cx.manager.constant(true);
            Ok(
                Members::from_iter([(Key::Bool(false), truth.clone()), (Key::Bool(true), truth)])
                    .into(),
            )
        }
        Value::Atom(_) | Value::Members(_) => {
            let items = match value {
                Value::Atom(atom) => &atom.0,
                Value::Members(members) => &members.items,
                _ => return Err(Error::Bug("a scalar or set changed shape".to_owned())),
            };
            let ground = items
                .values()
                .all(|present| cx.manager.is_true(present) || cx.manager.is_false(present));
            require(ground, "nonground value in inferred Init layout")?;
            let domain: Members = items
                .iter()
                .filter(|(_, present)| cx.manager.is_true(present))
                .map(|(key, present)| (key.clone(), present.clone()))
                .collect();
            Ok(match value {
                Value::Members(_) => Value::powerset(domain.into()),
                _ => domain.into(),
            })
        }
        Value::Function(function) => {
            let mut codomain: Option<Value> = None;
            for member in function.0.values() {
                let bound = value_layout(cx, member)?;
                codomain = Some(match codomain {
                    Some(known) => join_layout(cx, &known, &bound)?,
                    None => bound,
                });
            }
            let truth = cx.manager.constant(true);
            let domain: Members = function
                .0
                .keys()
                .map(|key| (key.clone(), truth.clone()))
                .collect();
            Ok(Value::function_space(
                domain.into(),
                codomain.unwrap_or_else(|| Members::default().into()),
            ))
        }
        Value::FunctionSpace(_)
        | Value::PowerSet(_)
        | Value::RecordSpace(_)
        | Value::IntegerUpdate(_) => {
            Err(Error::refusal("unsupported value in inferred Init layout"))
        }
    })
}

/// The layout of two layouts of one shape: the union of their alternatives,
/// member by member through function codomains and powersets.
///
/// # Errors
///
/// The refusals `inconsistent shapes in inferred layout` and `changing
/// function domain in inferred layout`, or a stop.
pub fn join_layout(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Value, Error> {
    require(
        left.same_kind(right),
        "inconsistent shapes in inferred layout",
    )?;
    cx.nested(|cx| match (left, right) {
        (Value::FunctionSpace(left), Value::FunctionSpace(right)) => {
            require(
                left.domain == right.domain,
                "changing function domain in inferred layout",
            )?;
            let codomain = join_layout(cx, &left.codomain, &right.codomain)?;
            Ok(Value::function_space(left.domain.clone(), codomain))
        }
        (Value::PowerSet(left), Value::PowerSet(right)) => Ok(Value::powerset(join_layout(
            cx,
            &left.domain,
            &right.domain,
        )?)),
        (Value::Members(known), Value::Members(right)) => {
            // `Members(left | right)`: the left members, then the new right
            // ones; a member both have takes the right condition. When that
            // changes nothing, the left set is the union.
            if right
                .items
                .iter()
                .all(|(key, present)| known.items.get(key) == Some(present))
            {
                return Ok(left.clone());
            }
            let mut items = known.items.clone();
            for (key, present) in right.items.iter() {
                items.insert(key.clone(), present.clone());
            }
            Ok(items.into_iter().collect::<Members>().into())
        }
        _ => Err(Error::Bug(
            "an inferred layout that is not a set, powerset or function space".to_owned(),
        )),
    })
}

/// The inferred branch of the `layout_escape` hook, for an action's
/// assignment (`guard` is its condition): every alternative outside the
/// layout that the guard enables on an encoded state is recorded in
/// `escapes` under the variable at the head of `path`, and its sources in
/// the model's invalid sources. Nothing is refused. `domain` keeps the
/// encoded states, the states whose scalar fields hold no spare bit
/// pattern, once built.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a path that does not start with a
/// variable.
pub fn escape(
    cx: &mut Cx<'_>,
    domain: &RefCell<Option<Bdd>>,
    escapes: &RefCell<Escapes>,
    path: &Path,
    outside: &OrderedMap<Key, Bdd>,
    guard: &Bdd,
) -> Result<(), Error> {
    if outside.is_empty() {
        return Ok(());
    }
    let known = domain.borrow().clone();
    let encoded = if let Some(encoded) = known {
        encoded
    } else {
        let encoded = layout_domain(cx)?;
        *domain.borrow_mut() = Some(encoded.clone());
        encoded
    };
    let Some(Key::Model(name)) = path.first() else {
        return Err(Error::Bug("a layout path without its variable".to_owned()));
    };
    let active = cx.manager.and(guard, &encoded)?;
    for (key, predicate) in outside.iter() {
        let bad = cx.manager.and(&active, predicate)?;
        if !cx.manager.is_false(&bad) {
            let mut escapes = escapes.borrow_mut();
            let keys = escapes.get_or_insert_with(name.clone(), Vec::new);
            if !keys.contains(key) {
                keys.push(key.clone());
            }
            drop(escapes);
            cx.model.invalid_sources = cx.manager.or(&cx.model.invalid_sources, &bad)?;
        }
    }
    Ok(())
}

/// The states no scalar field of which holds a spare bit pattern.
fn layout_domain(cx: &mut Cx<'_>) -> Result<Bdd, Error> {
    let fields: Vec<_> = cx
        .model
        .layout
        .values()
        .filter_map(|leaf| {
            let choices = leaf.choices.as_ref()?;
            (!choices.is_empty()).then(|| (leaf.bits.clone(), choices.clone()))
        })
        .collect();
    let mut domain = cx.manager.constant(true);
    for (bits, choices) in fields {
        let mut currents = Vec::with_capacity(bits.len());
        for bit in bits {
            currents.push(cx.manager.current(bit)?);
        }
        for (code, key) in choices.iter().enumerate() {
            if key.is_padding() {
                let code = u64::try_from(code)
                    .map_err(|_| Error::Bug("a scalar code beyond 2^64".to_owned()))?;
                let pattern = cx.manager.encoding(&currents, code)?;
                let spare = cx.manager.not(&pattern)?;
                domain = cx.manager.and(&domain, &spare)?;
            }
        }
    }
    Ok(domain)
}

/// `grow_layout`: the layout of the next trial, `types` with each escaped
/// variable's innermost alternatives joined with its escapes in `repr`
/// order.
///
/// # Errors
///
/// The refusal `inferred layout exceeds 256 alternatives at one field`, a
/// key `repr` cannot write, or a stop.
pub fn grow_layout(cx: &mut Cx<'_>, escapes: &Escapes) -> Result<Types, Error> {
    let types = cx.model.types.clone();
    let mut grown = Types::new();
    for (var, bound) in types.iter() {
        let name = cx
            .model
            .names
            .get(var.index())
            .ok_or_else(|| Error::Bug("a layout variable without a name".to_owned()))?;
        let bound = match escapes.get(name) {
            Some(keys) => {
                let keys = pyrepr::sorted(keys.iter().cloned())?;
                grow(cx, bound, &keys)?
            }
            None => bound.clone(),
        };
        grown.insert(*var, bound);
    }
    Ok(grown)
}

/// One bound of [`grow_layout`].
fn grow(cx: &mut Cx<'_>, bound: &Value, keys: &[Key]) -> Result<Value, Error> {
    cx.nested(|cx| {
        if let Value::FunctionSpace(space) = bound {
            let codomain = grow(cx, &space.codomain, keys)?;
            return Ok(Value::function_space(space.domain.clone(), codomain));
        }
        let truth = cx.manager.constant(true);
        let domain: Value = keys
            .iter()
            .map(|key| (key.clone(), truth.clone()))
            .collect::<Members>()
            .into();
        let extra = match bound {
            Value::PowerSet(_) => Value::powerset(domain),
            _ => domain,
        };
        let learned = join_layout(cx, bound, &extra)?;
        let size = match &learned {
            Value::PowerSet(set) => match &set.domain {
                Value::Members(members) => members.items.len(),
                _ => return Err(Error::Bug("a powerset layout without members".to_owned())),
            },
            Value::Members(members) => members.items.len(),
            _ => return Err(Error::Bug("a grown layout that is not a set".to_owned())),
        };
        require(
            size <= FIELD_LIMIT,
            "inferred layout exceeds 256 alternatives at one field",
        )?;
        Ok(learned)
    })
}

/// The refusal of the last trial when assignments still leave its layout.
#[must_use]
pub fn gave_up(escapes: &Escapes) -> Error {
    let mut names: Vec<&str> = escapes.keys().map(String::as_str).collect();
    names.sort_unstable();
    Error::refusal(format!(
        "cannot certify inferred finite layout: enabled assignment leaves bounds for {}",
        names.join(", ")
    ))
}
