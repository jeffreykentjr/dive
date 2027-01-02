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
use std::collections::{HashMap, HashSet};

use crate::bdd::{Bdd, Bit};
use crate::branches::Call;
use crate::dialect;
use crate::encode;
use crate::error::{Error, require};
use crate::model::{Assigned, Cx, Env, Path, Types};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::{self, Key};
use crate::value::{Members, RecordSpace, Value};
use dive_ir::{BuiltinOp, Expr, ExprId, VarId};

/// The most trials `bind_property` binds before it gives up.
pub const TRIALS: usize = 8;

/// The most `Init` witnesses the inference expands.
pub const INIT_LIMIT: usize = crate::encode::INIT_LIMIT;

/// The alternatives a grown layout may give one field at no cost. More draw
/// on [`Limits::large_values`](crate::Limits::large_values).
pub const FIELD_LIMIT: usize = 256;

/// The longest sequence a grown structural layout may hold.
pub const SEQUENCE_CAPACITY: usize = 16;

/// The longest sequence the layout of a path may hold. A path stops at its
/// bound, so it can follow a queue that grows without end further than a
/// search, which has to reach the last state.
const PATH_SEQUENCE_CAPACITY: usize = 32;

/// The alternatives enabled assignments escape an inferred layout to, by
/// variable name, each in the order first found. Under a record laid out
/// field by field an alternative is tagged with the fields its path passes
/// through ([`escape`]).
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
    initial_layout_with_sequences(cx, &std::collections::BTreeSet::new())
}

/// Read a function assigned to a variable in `sequences` as its tuple
/// when its actual domain is exactly 1..n and all its entries are scalars.
pub(crate) fn initial_layout_with_sequences(
    cx: &mut Cx<'_>,
    sequences: &std::collections::BTreeSet<String>,
) -> Result<Types, Error> {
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
                    Some(known) => extend_layout(cx, known, &bound)?,
                    None => bound,
                });
            }
            if let Some(joined) = joined {
                found.insert(var, joined);
            }
        }
        return Ok(found);
    }
    encode::witnesses(cx, init, |cx, counter| {
        witness_layout(cx, init, sequences, counter)
    })
}

/// The layout of the values that one walk of `Init` gives the variables.
fn witness_layout(
    cx: &mut Cx<'_>,
    init: ExprId,
    sequences: &std::collections::BTreeSet<String>,
    counter: &mut encode::Counter,
) -> Result<Types, Error> {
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
    let width = cx.model.names.len();
    let mut found = Types::new();
    let mut disabled = None;
    let mut fixed = FixedSets::new(cx);
    dialect::branches(cx, &call, &mut |cx, guard, values| {
        counter.next(cx)?;
        if cx.manager.is_false(&guard) {
            // A later test may have ruled out an otherwise complete
            // assignment. Retain one candidate for the empty case only.
            if disabled.is_none() && values.len() == width && found.is_empty() {
                disabled = Some((values.clone(), cx.model.unexpanded.clone()));
            }
            return Ok(());
        }
        // Assigned keys are distinct state variables, so the key sets are
        // equal exactly when every variable is assigned.
        let open = cx.model.unexpanded.open > 0;
        require(
            (open || cx.manager.is_true(&guard)) && values.len() == width,
            "incomplete inferred Init layout",
        )?;
        let within = open.then_some(&guard);
        fixed.observe(cx, values, open)?;
        for (var, value) in values.iter() {
            let bound = if let Some(layout) = cx.model.unexpanded.layouts.get(var).cloned() {
                layout
            } else if cx
                .model
                .names
                .get(var.index())
                .is_some_and(|name| sequences.contains(name))
            {
                let tuple = crate::eval::records::tuple_of(cx, value.clone())?;
                layout_within(cx, &tuple, within)?
            } else {
                layout_within(cx, value, within)?
            };
            if let Some(known) = found.get_mut(var) {
                let owned = std::mem::replace(known, bound.clone());
                *known = extend_layout(cx, owned, &bound)?;
            } else {
                found.insert(*var, bound);
            }
        }
        Ok(())
    })?;
    // The candidate supplies a finite encoding only. Binding still
    // evaluates Init over that layout and admits no disabled state.
    if found.is_empty()
        && let Some((values, choices)) = disabled
    {
        let everywhere = cx.manager.constant(true);
        let within = (choices.open > 0).then_some(&everywhere);
        for (var, value) in values.iter() {
            let bound = match choices.layouts.get(var) {
                Some(layout) => layout.clone(),
                None => layout_within(cx, value, within)?,
            };
            found.insert(*var, bound);
        }
    }
    require(
        found.len() == width,
        "no initial values for inferred layout",
    )?;
    fixed.lay_out(cx, &mut found);
    Ok(found)
}

/// The sets that `Init` gives the variables no step changes.
struct FixedSets {
    /// Those variables.
    unassigned: HashSet<VarId>,
    /// The one set each holds in the witnesses so far; `None` once two differ
    /// or a value is no such set.
    sets: OrderedMap<VarId, Option<Key>>,
}

impl FixedSets {
    fn new(cx: &Cx<'_>) -> Self {
        Self {
            unassigned: unassigned_variables(cx),
            sets: OrderedMap::new(),
        }
    }

    /// Notes the `values` of one witness of `Init`, `open` when it leaves
    /// choices unexpanded.
    fn observe(&mut self, cx: &mut Cx<'_>, values: &Assigned, open: bool) -> Result<(), Error> {
        for (var, value) in values.iter() {
            if !self.unassigned.contains(var) {
                continue;
            }
            let key = if open { None } else { fixed_set(cx, value)? };
            let same = match self.sets.get(var) {
                Some(known) if *known != key => None,
                _ => key,
            };
            self.sets.insert(*var, same);
        }
        Ok(())
    }

    /// Gives each such variable the layout of a scalar whose one alternative
    /// is its set.
    fn lay_out(&self, cx: &Cx<'_>, found: &mut Types) {
        for (var, key) in self.sets.iter() {
            if let Some(key) = key {
                let truth = cx.manager.constant(true);
                found.insert(*var, Members::from_iter([(key.clone(), truth)]).into());
            }
        }
    }
}

/// The variables no formula of the specification assigns, apart from
/// `UNCHANGED` and `x' = x`. A set such a variable holds is laid out whole,
/// so that its members do not depend on the state. This only chooses a
/// layout: an assignment of another value still escapes it. Empty where a
/// parameter can be primed, which can assign the variable it names.
fn unassigned_variables(cx: &Cx<'_>) -> HashSet<VarId> {
    if cx.model.primes_bindings {
        return HashSet::new();
    }
    let ir = cx.ir;
    let primed = |expr: ExprId| match ir.expr(expr) {
        Expr::Var { var, primed: true } => Some(*var),
        _ => None,
    };
    let mut uses: HashMap<VarId, usize> = HashMap::new();
    let mut kept: HashMap<VarId, usize> = HashMap::new();
    for node in ir.nodes() {
        match &node.expr {
            Expr::Var { var, primed: true } => *uses.entry(*var).or_default() += 1,
            Expr::Builtin {
                op: BuiltinOp::Eq,
                args,
            } => {
                if let [left, right] = args[..]
                    && let Some(var) = primed(left)
                    && matches!(ir.expr(right), Expr::Var { var: same, primed: false } if *same == var)
                {
                    *kept.entry(var).or_default() += 1;
                }
            }
            _ => {}
        }
    }
    ir.vars()
        .iter()
        .enumerate()
        .filter_map(|(index, _)| u32::try_from(index).ok().map(VarId))
        .filter(|var| uses.get(var).copied().unwrap_or(0) <= kept.get(var).copied().unwrap_or(0))
        .collect()
}

/// The key of `value` when it is a set with the same members in every state.
fn fixed_set(cx: &mut Cx<'_>, value: &Value) -> Result<Option<Key>, Error> {
    let Value::Members(set) = value else {
        return Ok(None);
    };
    match ops::set_key(cx, set) {
        Ok(key) => Ok(Some(key)),
        Err(Error::Refusal(_)) => Ok(None),
        Err(error) => Err(error),
    }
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
    layout_within(cx, value, None)
}

/// The layout of the members of `set`, a set of scalars, functions, records
/// or subsets that `Init` chooses a variable from: every scalar field over
/// the alternatives the set gives it.
///
/// # Errors
///
/// The refusal `unsupported value in inferred Init layout`, or a stop.
pub(crate) fn set_layout(cx: &mut Cx<'_>, set: &Value) -> Result<Value, Error> {
    cx.nested(|cx| match set {
        Value::Members(members) => {
            let truth = cx.manager.constant(true);
            let domain: Members = members
                .items
                .iter()
                .filter(|(_, when)| !cx.manager.is_false(when))
                .map(|(key, _)| (key.clone(), truth.clone()))
                .collect();
            if cx.dialect.structural_sequences()
                && let Some(space) = sequence_space(&domain)?
            {
                return Ok(space);
            }
            Ok(domain.into())
        }
        Value::PowerSet(set) => match &set.domain {
            Value::Members(members) => {
                let truth = cx.manager.constant(true);
                let domain: Members = members
                    .items
                    .keys()
                    .map(|key| (key.clone(), truth.clone()))
                    .collect();
                Ok(Value::powerset(domain.into()))
            }
            _ => Err(Error::refusal("unsupported value in inferred Init layout")),
        },
        Value::FunctionSpace(space) => {
            let codomain = set_layout(cx, &space.codomain)?;
            Ok(Value::function_space(space.domain.clone(), codomain))
        }
        Value::RecordSpace(space) => {
            let mut fields = Vec::with_capacity(space.0.len());
            for (name, field) in &space.0 {
                fields.push((name.clone(), set_layout(cx, field)?));
            }
            Ok(Value::RecordSpace(std::rc::Rc::new(RecordSpace(fields))))
        }
        _ => Err(Error::refusal("unsupported value in inferred Init layout")),
    })
}

/// [`value_layout`] of a value that may depend on the choices `Init` has
/// left unexpanded: with `within`, the condition of the witness, over every
/// alternative that holds somewhere in it.
fn layout_within(cx: &mut Cx<'_>, value: &Value, within: Option<&Bdd>) -> Result<Value, Error> {
    cx.nested(|cx| match value {
        Value::Bool(function) => {
            let ground =
                within.is_some() || cx.manager.is_true(function) || cx.manager.is_false(function);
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
            let truth = cx.manager.constant(true);
            let mut domain = Members::default();
            for (key, present) in items.iter() {
                if offered(cx, present, within)? {
                    domain.items.insert(key.clone(), truth.clone());
                }
            }
            Ok(match value {
                Value::Members(_) => Value::powerset(domain.into()),
                _ if cx.dialect.structural_sequences() => match sequence_space(&domain)? {
                    Some(space) => space,
                    None => domain.into(),
                },
                _ => domain.into(),
            })
        }
        Value::Function(function)
            if !function.0.is_empty()
                && function.0.keys().all(|key| matches!(key, Key::Str(_))) =>
        {
            // A record: the layout of each field, laid out field by field
            // when the fields do not share one shape.
            let mut fields = Vec::with_capacity(function.0.len());
            for (key, member) in function.0.iter() {
                fields.push((key.clone(), layout_within(cx, member, within)?));
            }
            let shared = match fields.split_first() {
                Some(((_, first), rest)) => rest.iter().all(|(_, bound)| same_shape(first, bound)),
                None => true,
            };
            if !shared {
                return Ok(Value::RecordSpace(std::rc::Rc::new(RecordSpace(fields))));
            }
            let mut codomain: Option<Value> = None;
            for (_, bound) in fields {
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
        Value::Function(function) => {
            let mut codomain: Option<Value> = None;
            for member in function.0.values() {
                let bound = layout_within(cx, member, within)?;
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
        Value::Sparse(map) => crate::eval::sparse::value_layout(cx, map, within),
        Value::FunctionSpace(_)
        | Value::Functions(_)
        | Value::PowerSet(_)
        | Value::RecordSpace(_)
        | Value::SparseSpace(_)
        | Value::IntegerUpdate(_)
        | Value::Sequence(_)
        | Value::SeqSpace(_) => Err(Error::refusal("unsupported value in inferred Init layout")),
    })
}

/// Whether an alternative that holds where `present` does is one the value
/// takes: somewhere in `within`, or always when the value is ground.
fn offered(cx: &mut Cx<'_>, present: &Bdd, within: Option<&Bdd>) -> Result<bool, Error> {
    if let Some(guard) = within {
        let met = cx.manager.and(guard, present)?;
        return Ok(!cx.manager.is_false(&met));
    }
    let taken = cx.manager.is_true(present);
    require(
        taken || cx.manager.is_false(present),
        "nonground value in inferred Init layout",
    )?;
    Ok(taken)
}

/// Whether [`join_layout`] joins `left` and `right`: one kind, the same
/// function domains and record fields, all the way down.
fn same_shape(left: &Value, right: &Value) -> bool {
    if !left.same_kind(right) {
        return false;
    }
    match (left, right) {
        (Value::FunctionSpace(left), Value::FunctionSpace(right)) => {
            left.domain == right.domain && same_shape(&left.codomain, &right.codomain)
        }
        (Value::RecordSpace(left), Value::RecordSpace(right)) => {
            left.0.len() == right.0.len()
                && left
                    .0
                    .iter()
                    .zip(&right.0)
                    .all(|((mine, one), (yours, other))| mine == yours && same_shape(one, other))
        }
        _ => true,
    }
}

/// The structural layout of the sequences `domain` holds, when every
/// alternative is a sequence and the elements are of one kind: lengths up
/// to the longest, each position over the elements in first-seen order.
/// `None` otherwise, and for no alternatives.
///
/// # Errors
///
/// [`Error::Bug`] only.
fn sequence_space(domain: &Members) -> Result<Option<Value>, Error> {
    if domain.items.is_empty() {
        return Ok(None);
    }
    let mut capacity = 0;
    let mut element = Members::default();
    for key in domain.items.keys() {
        let Key::Tuple(items) = key else {
            return Ok(None);
        };
        capacity = capacity.max(items.len());
        for item in items {
            if !element.items.contains_key(item) {
                element.items.insert(item.clone(), true_of(domain)?);
            }
        }
    }
    if crate::ops::comparable([element.items.keys()]).is_err() {
        return Ok(None);
    }
    Ok(Some(Value::seq_space(capacity, element.into())))
}

/// The truth condition every member of an inferred `domain` carries.
fn true_of(domain: &Members) -> Result<Bdd, Error> {
    domain
        .items
        .values()
        .next()
        .cloned()
        .ok_or_else(|| Error::Bug("an empty inferred domain".to_owned()))
}

/// `value` as a structural sequence layout: itself, or a set of sequence
/// alternatives with elements of one kind; `None` otherwise. An empty set
/// is the layout of no sequence.
fn as_space(value: &Value) -> Result<Option<(usize, Members)>, Error> {
    match value {
        Value::SeqSpace(space) => match &space.element {
            Value::Members(element) => Ok(Some((space.capacity, (**element).clone()))),
            _ => Err(Error::Bug(
                "a sequence layout without element set".to_owned(),
            )),
        },
        Value::Members(members) if members.items.is_empty() => Ok(Some((0, Members::default()))),
        Value::Members(members) => match sequence_space(members)? {
            Some(Value::SeqSpace(space)) => match &space.element {
                Value::Members(element) => Ok(Some((space.capacity, (**element).clone()))),
                _ => Err(Error::Bug(
                    "a sequence layout without element set".to_owned(),
                )),
            },
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// [`join_layout`] of a layout nothing else keeps. A set takes the new
/// members in place, so a layout joined from `n` values costs their number,
/// not its square.
fn extend_layout(cx: &mut Cx<'_>, left: Value, right: &Value) -> Result<Value, Error> {
    let (Value::Members(known), Value::Members(more)) = (&left, right) else {
        return join_layout(cx, &left, right);
    };
    if more
        .items
        .iter()
        .all(|(key, present)| known.items.get(key) == Some(present))
    {
        return Ok(left);
    }
    let Value::Members(known) = left else {
        return Err(Error::Bug("a set layout changed shape".to_owned()));
    };
    let mut items = std::rc::Rc::unwrap_or_clone(known).items;
    for (key, present) in more.items.iter() {
        items.insert(key.clone(), present.clone());
    }
    Ok(Members {
        items,
        ..Members::default()
    }
    .into())
}

/// Whether `left` and `right` are the layouts of functions on different
/// domains, so that only one optional entry for each key holds both.
fn changes_domain(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::FunctionSpace(left), Value::FunctionSpace(right)) => left.domain != right.domain,
        (Value::SeqSpace(_), Value::SeqSpace(_)) => false,
        (
            Value::FunctionSpace(_) | Value::SparseSpace(_) | Value::SeqSpace(_),
            Value::FunctionSpace(_) | Value::SparseSpace(_) | Value::SeqSpace(_),
        ) => true,
        _ => false,
    }
}

/// The layout of two layouts of one shape: the union of their alternatives,
/// member by member through function codomains, record fields and
/// powersets.
///
/// # Errors
///
/// The refusal `inconsistent shapes in inferred layout`, those of
/// `sparse::join` for functions on different domains, or a stop.
pub fn join_layout(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Value, Error> {
    if changes_domain(left, right) {
        return cx.nested(|cx| crate::eval::sparse::join(cx, left, right));
    }
    if matches!(left, Value::SeqSpace(_)) || matches!(right, Value::SeqSpace(_)) {
        let (Some((capacity, known)), Some((longest, more))) = (as_space(left)?, as_space(right)?)
        else {
            return Err(Error::refusal("inconsistent shapes in inferred layout"));
        };
        let element = join_layout(cx, &known.into(), &more.into())?;
        let Value::Members(members) = &element else {
            return Err(Error::Bug("a joined element set changed shape".to_owned()));
        };
        require(
            crate::ops::comparable([members.items.keys()]).is_ok(),
            "inconsistent shapes in inferred layout",
        )?;
        return Ok(Value::seq_space(capacity.max(longest), element));
    }
    require(
        left.same_kind(right),
        "inconsistent shapes in inferred layout",
    )?;
    cx.nested(|cx| match (left, right) {
        (Value::RecordSpace(left), Value::RecordSpace(right)) => {
            require(
                left.0.len() == right.0.len()
                    && left
                        .0
                        .iter()
                        .zip(&right.0)
                        .all(|((mine, _), (yours, _))| mine == yours),
                "changing record fields in inferred layout",
            )?;
            let mut fields = Vec::with_capacity(left.0.len());
            for ((key, one), (_, other)) in left.0.iter().zip(&right.0) {
                fields.push((key.clone(), join_layout(cx, one, other)?));
            }
            Ok(Value::RecordSpace(std::rc::Rc::new(RecordSpace(fields))))
        }
        (Value::FunctionSpace(left), Value::FunctionSpace(right)) => {
            // The domains are equal: `changes_domain` took the others.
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
/// `escapes` under the variable at the head of `path`. The states where the
/// assigned value is that one are returned for each, for the caller to keep
/// as invalid under `guard`. Nothing is refused. They may hold states no
/// search reaches, those with a spare bit pattern, and are not joined with
/// the guard, which can cost far more than the test for one state in both.
/// `domain` keeps the encoded states, the states whose scalar fields hold no
/// spare bit pattern, once built.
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
) -> Result<Vec<Bdd>, Error> {
    let mut taken = Vec::new();
    if outside.is_empty() {
        return Ok(taken);
    }
    let encoded = encoded_states(cx, domain)?;
    let Some(Key::Model(name)) = path.first() else {
        return Err(Error::Bug("a layout path without its variable".to_owned()));
    };
    let bits: Vec<_> = cx.model.variables().map(Bit::current).collect();
    for (key, predicate) in outside.iter() {
        // Whether an encoded state is in both, without building the set.
        let states = cx.manager.and(predicate, &encoded)?;
        let meets = cx.manager.and_exists(guard, &states, &bits)?;
        if !cx.manager.is_false(&meets) {
            let key = escape_key(cx, path, key);
            let mut escapes = escapes.borrow_mut();
            let keys = escapes.get_or_insert_with(name.clone(), Vec::new);
            if !keys.contains(&key) {
                keys.push(key);
            }
            drop(escapes);
            taken.push(predicate.clone());
        }
    }
    Ok(taken)
}

/// [`layout_domain`], built once and kept in `domain`.
pub(crate) fn encoded_states(cx: &mut Cx<'_>, domain: &RefCell<Option<Bdd>>) -> Result<Bdd, Error> {
    let known = domain.borrow().clone();
    if let Some(encoded) = known {
        return Ok(encoded);
    }
    let encoded = layout_domain(cx)?;
    *domain.borrow_mut() = Some(encoded.clone());
    Ok(encoded)
}

/// The states no scalar field of which holds a spare bit pattern, and
/// whose structural sequences hold their one encoding.
pub(crate) fn layout_domain(cx: &mut Cx<'_>) -> Result<Bdd, Error> {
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
    let canonical = crate::eval::structural::canonical(cx)?;
    cx.manager.and(&domain, &canonical)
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
    grow_to(cx, escapes, SEQUENCE_CAPACITY)
}

/// [`grow_layout`] for a path, with sequences of up to
/// [`PATH_SEQUENCE_CAPACITY`] elements.
///
/// # Errors
///
/// Those of [`grow_layout`].
pub(crate) fn grow_path_layout(cx: &mut Cx<'_>, escapes: &Escapes) -> Result<Types, Error> {
    grow_to(cx, escapes, PATH_SEQUENCE_CAPACITY)
}

/// [`grow_layout`] with sequences of up to `capacity` elements.
fn grow_to(cx: &mut Cx<'_>, escapes: &Escapes, capacity: usize) -> Result<Types, Error> {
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
                grow(cx, bound, &keys, capacity)?
            }
            None => bound.clone(),
        };
        grown.insert(*var, bound);
    }
    Ok(grown)
}

/// One bound of [`grow_layout`].
fn grow(cx: &mut Cx<'_>, bound: &Value, keys: &[Key], capacity: usize) -> Result<Value, Error> {
    cx.nested(|cx| {
        if let Value::SparseSpace(space) = bound {
            return crate::eval::sparse::grow(space, keys);
        }
        if let Value::RecordSpace(space) = bound {
            require(
                keys.iter()
                    .all(|key| matches!(key, Key::Tuple(items) if items.len() > 1)),
                "record escape without its field",
            )?;
            let mut fields = Vec::with_capacity(space.0.len());
            for (field, inner) in &space.0 {
                let mine: Vec<Key> = keys
                    .iter()
                    .filter_map(|key| match key {
                        Key::Tuple(items) if items.first() == Some(field) => {
                            Some(match items.as_slice() {
                                [_, only] => only.clone(),
                                [_, rest @ ..] => Key::Tuple(rest.to_vec()),
                                [] => return None,
                            })
                        }
                        _ => None,
                    })
                    .collect();
                let grown = if mine.is_empty() {
                    inner.clone()
                } else {
                    grow(cx, inner, &pyrepr::sorted(mine)?, capacity)?
                };
                fields.push((field.clone(), grown));
            }
            return Ok(Value::RecordSpace(std::rc::Rc::new(RecordSpace(fields))));
        }
        if let Value::FunctionSpace(space) = bound {
            let codomain = grow(cx, &space.codomain, keys, capacity)?;
            return Ok(Value::function_space(space.domain.clone(), codomain));
        }
        let truth = cx.manager.constant(true);
        let domain: Value = keys
            .iter()
            .map(|key| (key.clone(), truth.clone()))
            .collect::<Members>()
            .into();
        if let Value::SeqSpace(_) = bound {
            let learned = join_layout(cx, bound, &domain)?;
            let Value::SeqSpace(space) = &learned else {
                return Err(Error::Bug(
                    "a grown sequence layout changed shape".to_owned(),
                ));
            };
            let Value::Members(element) = &space.element else {
                return Err(Error::Bug(
                    "a sequence layout without element set".to_owned(),
                ));
            };
            cx.limits.field(element.items.len())?;
            if space.capacity > capacity {
                return Err(Error::refusal(format!(
                    "inferred sequence layout exceeds {capacity} elements"
                )));
            }
            return Ok(learned);
        }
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
        cx.limits.field(size)?;
        Ok(learned)
    })
}

/// Where a function is in the layout of a variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Place {
    pub(crate) var: VarId,
    /// The record fields on the way; `None` for a function's entry, as all
    /// entries share one layout.
    pub(crate) steps: Vec<Option<Key>>,
}

/// How a layout holds a function whose domain changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Form {
    /// As a sequence, for a function on `1..n`.
    Sequence,
    /// With one optional entry for each key.
    Optional,
}

/// The place of the field at `path`. `None` where the layout has no function
/// or record on the way.
pub(crate) fn place(cx: &Cx<'_>, path: &Path) -> Option<Place> {
    let (Key::Model(name), inner) = path.split_first()? else {
        return None;
    };
    let var = cx.model.names.iter().position(|known| known == name)?;
    let var = VarId(u32::try_from(var).ok()?);
    let mut bound = cx.model.types.get(&var)?;
    let mut steps = Vec::with_capacity(inner.len());
    for step in inner {
        bound = match bound {
            Value::FunctionSpace(space) => {
                steps.push(None);
                &space.codomain
            }
            Value::RecordSpace(space) => {
                steps.push(Some(step.clone()));
                &space.0.iter().find(|(field, _)| field == step)?.1
            }
            _ => return None,
        };
    }
    Some(Place { var, steps })
}

/// `bound` with the function at `steps` in the given form.
pub(crate) fn reshaped(
    cx: &mut Cx<'_>,
    bound: &Value,
    steps: &[Option<Key>],
    form: Form,
) -> Result<Value, Error> {
    let Some((step, rest)) = steps.split_first() else {
        if form == Form::Sequence
            && let Some(sequences) = of_positions(cx, bound)?
        {
            return Ok(sequences);
        }
        return crate::eval::sparse::layout(cx, bound);
    };
    cx.nested(|cx| match (bound, step) {
        (Value::FunctionSpace(space), None) => {
            let codomain = reshaped(cx, &space.codomain, rest, form)?;
            Ok(Value::function_space(space.domain.clone(), codomain))
        }
        (Value::RecordSpace(space), Some(step)) => {
            let mut fields = Vec::with_capacity(space.0.len());
            for (name, field) in &space.0 {
                let field = if name == step {
                    reshaped(cx, field, rest, form)?
                } else {
                    field.clone()
                };
                fields.push((name.clone(), field));
            }
            Ok(Value::RecordSpace(std::rc::Rc::new(RecordSpace(fields))))
        }
        _ => Ok(bound.clone()),
    })
}

/// The layout of the sequences that a layout of functions on `1..n` with
/// scalar results holds. `None` for another layout.
fn of_positions(cx: &mut Cx<'_>, bound: &Value) -> Result<Option<Value>, Error> {
    match bound {
        Value::SeqSpace(_) => Ok(Some(bound.clone())),
        Value::FunctionSpace(space) if matches!(space.codomain, Value::Members(_)) => {
            let domain = crate::dialect::static_set(cx, &space.domain)?;
            Ok(crate::eval::records::indices(domain.iter())
                .map(|_| Value::seq_space(domain.len(), space.codomain.clone())))
        }
        _ => Ok(None),
    }
}

/// `key`, tagged with the record fields `path` passes through: a
/// record field has its own layout, so its escapes grow only that field.
/// Under a record the key is the tuple of those fields and the key. Function
/// indices are passed over, since every index shares the codomain's layout.
pub(crate) fn escape_key(cx: &Cx<'_>, path: &Path, key: &Key) -> Key {
    let mut bound = path.first().and_then(|head| {
        let Key::Model(name) = head else { return None };
        let var = cx.model.names.iter().position(|known| known == name)?;
        let var = dive_ir::VarId(u32::try_from(var).ok()?);
        cx.model.types.get(&var).cloned()
    });
    let mut prefix = Vec::new();
    for step in path.iter().skip(1) {
        match &bound {
            Some(Value::SparseSpace(_)) => {
                prefix.push(step.clone());
                break;
            }
            Some(Value::RecordSpace(space)) => {
                let next = space
                    .0
                    .iter()
                    .find(|(field, _)| field == step)
                    .map(|(_, field)| field.clone());
                bound = next;
                prefix.push(step.clone());
            }
            // Every index of a function shares its codomain's layout, so
            // the index is no tag; the walk goes on to record fields below.
            Some(Value::FunctionSpace(space)) => bound = Some(space.codomain.clone()),
            _ => break,
        }
    }
    if prefix.is_empty() {
        return key.clone();
    }
    prefix.push(key.clone());
    Key::Tuple(prefix)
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
