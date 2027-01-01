//! `x \in S` in `Init` for a set too large to enumerate, or whose members
//! are functions of records or of functions, as one witness.
//!
//! TLC's `getInitStates` emits one witness per member of `S`. Here the one
//! witness holds a value that ranges over `S`: an independent choice for
//! each function key, record field and set member, under a guard that holds
//! exactly on the choices that are members. The choice is recorded in the
//! variable itself, so distinct members are distinct states and the
//! generated count is the number of choices the finished guard admits
//! ([`build_initial`](crate::encode::build_initial)).
//!
//! Over a layout the value is the variable's own current-state value. While
//! the layout is inferred there is none yet, and the choice is made on
//! scratch bits that no later formula reads.

use super::{Call, extended};
use crate::bdd::{Bdd, Bit};
use crate::dialect::{self, EmitBranch};
use crate::error::{Error, require};
use crate::eval::structural;
use crate::model::{Cx, Path};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::property::infer;
use crate::pyrepr::Key;
use crate::value::{Enumeration, Function, Members, Value};
use dive_ir::VarId;
use num_bigint::BigUint;

/// The refusal of a range this module cannot represent.
const RANGE: &str = "Init choice over a function set with a non-atomic codomain";

/// The choices of [`Model`](crate::model::Model) `Init` has left unexpanded
/// on the branch being walked.
#[derive(Clone, Debug, Default)]
pub(crate) struct Unexpanded {
    /// How many variables hold such a choice.
    pub open: usize,
    /// How many scratch bits their values use.
    scratch: u32,
    /// The layout each needs, while the layout is inferred.
    pub layouts: OrderedMap<VarId, Value>,
    /// The guard of the witness being encoded: a value matters only there.
    pub guard: Option<Bdd>,
}

/// Emits the one witness of `x \in set` for `var`. `false` when the set is
/// to be enumerated instead.
///
/// # Errors
///
/// The refusals of [`initial_choices`](super::initial_choices) for a range
/// that may repeat members or mixes kinds, [`RANGE`] for one that has no
/// such value, `scalar assignment outside finite layout` for a layout
/// narrower than the set, or `emit`'s error.
#[inline(never)]
pub(super) fn choose(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    var: VarId,
    set: &Value,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    if !cx.dialect.initial_predicate() || cx.model.refining {
        return Ok(false);
    }
    let nested = nested(set);
    let many = match set {
        Value::FunctionSpace(_) | Value::RecordSpace(_) | Value::PowerSet(_) => true,
        Value::Members(_) => cx.model.init_open,
        _ => false,
    };
    if !nested && !many {
        return Ok(false);
    }
    let size = size(cx, set)?;
    let limit = if cx.model.init_open {
        1
    } else {
        cx.limits.initial_predicate_above
    };
    let limit = BigUint::from(limit);
    if !nested && size.as_ref().is_none_or(|size| *size <= limit) {
        return Ok(false);
    }
    if size.as_ref().is_some_and(|size| *size == BigUint::ZERO) {
        return Ok(true);
    }
    let before = cx.model.unexpanded.clone();
    let (value, member) = if let Some(state) = cx.model.state.get(&var).cloned() {
        match fit(cx, &state, set)? {
            Fit::Whole => {}
            _ if !nested => return Ok(false),
            Fit::Narrow => {
                return Err(Error::refusal("scalar assignment outside finite layout"));
            }
            Fit::Other => return Err(Error::refusal(RANGE)),
        }
        let member = ops::contains(cx, &state, set)?;
        // A sequence has one encoding, so a member is one state.
        let member = structural::pinned(cx, &state, member)?;
        if let Some(size) = &size {
            counted(cx, var, &member, size)?;
        }
        (state, member)
    } else {
        let layout = infer::set_layout(cx, set)?;
        cx.model.unexpanded.layouts.insert(var, layout);
        scratch(cx, set)?
    };
    cx.model.unexpanded.open += 1;
    let active = cx.manager.and(&call.guard, &member)?;
    let result = emit(cx, active, &extended(call.assigned, var, value));
    cx.model.unexpanded = before;
    result.map(|()| true)
}

/// Whether the members of `set` are functions whose values are not all
/// scalars, at any depth: the sets no enumeration here covers.
fn nested(set: &Value) -> bool {
    match set {
        Value::FunctionSpace(space) => !matches!(space.codomain, Value::Members(_)),
        Value::RecordSpace(space) => space.0.iter().any(|(_, field)| nested(field)),
        _ => false,
    }
}

/// The number of members of `set`, or none when it depends on another
/// choice. Refuses a set TLC might enumerate with duplicates or fail to
/// compare, as the enumeration does, and one no layout can hold.
pub(crate) fn size(cx: &mut Cx<'_>, set: &Value) -> Result<Option<BigUint>, Error> {
    cx.nested(|cx| match set {
        Value::Members(members) => {
            require(
                members.enumeration != Enumeration::Unproved,
                "Init membership may enumerate duplicate witnesses in a lazy set",
            )?;
            ops::comparable([members.items.keys()])?;
            let mut count = 0_usize;
            for when in members.items.values() {
                if cx.manager.is_true(when) {
                    count += 1;
                } else if !cx.manager.is_false(when) {
                    return Ok(None);
                }
            }
            Ok(Some(count.into()))
        }
        Value::PowerSet(set) => {
            if !matches!(set.domain, Value::Members(_)) {
                return Err(Error::refusal("Init choice over a non-atomic set"));
            }
            match size(cx, &set.domain)? {
                Some(count) => {
                    let count = u32::try_from(&count).unwrap_or(u32::MAX);
                    power(cx, &BigUint::from(2_u8), count).map(Some)
                }
                None => Ok(None),
            }
        }
        Value::FunctionSpace(space) => {
            let keys = dialect::static_set(cx, &space.domain)?;
            let keys = u32::try_from(keys.len()).unwrap_or(u32::MAX);
            match size(cx, &space.codomain)? {
                // The empty function is the one function on no keys.
                _ if keys == 0 => Ok(Some(BigUint::from(1_u8))),
                Some(count) => power(cx, &count, keys).map(Some),
                None => Ok(None),
            }
        }
        Value::RecordSpace(space) => {
            let mut product = Some(BigUint::from(1_u8));
            for (_, field) in &space.0 {
                let field = size(cx, field)?;
                product = product.zip(field).map(|(known, more)| known * more);
            }
            Ok(product)
        }
        _ => Err(Error::refusal(RANGE)),
    })
}

/// `base` to the power `exponent`, refused where it has more values than
/// the manager's state bits can tell apart.
fn power(cx: &Cx<'_>, base: &BigUint, exponent: u32) -> Result<BigUint, Error> {
    let bits = base.bits().saturating_sub(1);
    require(
        bits.saturating_mul(u64::from(exponent)) <= u64::from(cx.manager.pairs()),
        "Init choice needs more state bits than a layout may use",
    )?;
    Ok(base.pow(exponent))
}

/// How a layout holds a set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fit {
    /// Every member has its state.
    Whole,
    /// The shapes agree and some member has no state.
    Narrow,
    /// The layout holds the values in another form.
    Other,
}

/// How the layout value `state` holds the members of `set`.
fn fit(cx: &mut Cx<'_>, state: &Value, set: &Value) -> Result<Fit, Error> {
    cx.nested(|cx| match (state, set) {
        (Value::Function(function), Value::FunctionSpace(space)) => {
            let keys = dialect::static_set(cx, &space.domain)?;
            if keys.len() != function.0.len()
                || !keys.iter().all(|key| function.0.contains_key(key))
            {
                return Ok(Fit::Narrow);
            }
            for member in function.0.values() {
                let inner = fit(cx, member, &space.codomain)?;
                if inner != Fit::Whole {
                    return Ok(inner);
                }
            }
            Ok(Fit::Whole)
        }
        (Value::Function(function), Value::RecordSpace(space)) => {
            if space.0.len() != function.0.len() {
                return Ok(Fit::Narrow);
            }
            for (name, field) in &space.0 {
                let Some(member) = function.0.get(name) else {
                    return Ok(Fit::Narrow);
                };
                let inner = fit(cx, member, field)?;
                if inner != Fit::Whole {
                    return Ok(inner);
                }
            }
            Ok(Fit::Whole)
        }
        (Value::Members(layout), Value::PowerSet(set)) => {
            let Value::Members(set) = &set.domain else {
                return Ok(Fit::Other);
            };
            let whole = set
                .items
                .iter()
                .all(|(key, when)| cx.manager.is_false(when) || layout.items.contains_key(key));
            Ok(if whole { Fit::Whole } else { Fit::Narrow })
        }
        (_, Value::Members(set)) => {
            for (key, when) in set.items.iter() {
                if cx.manager.is_false(when) {
                    continue;
                }
                let inner = holds(state, key);
                if inner != Fit::Whole {
                    return Ok(inner);
                }
            }
            Ok(Fit::Whole)
        }
        _ => Ok(Fit::Other),
    })
}

/// How the layout value `state` holds the one value `key`.
fn holds(state: &Value, key: &Key) -> Fit {
    let all = |whole: bool| if whole { Fit::Whole } else { Fit::Narrow };
    match (state, key) {
        (Value::Atom(atom), _) => all(atom.0.contains_key(key)),
        (Value::Members(layout), Key::Subset(items)) => {
            all(items.iter().all(|item| layout.items.contains_key(item)))
        }
        (Value::Sequence(sequence), Key::Tuple(items)) => all(items.len() <= sequence.slots.len()
            && items
                .iter()
                .zip(&sequence.slots)
                .all(|(item, slot)| holds(slot, item) == Fit::Whole)),
        (Value::Function(function), Key::Record(fields)) => {
            if fields.len() != function.0.len() {
                return Fit::Narrow;
            }
            for (name, item) in fields {
                let Some(member) = function.0.get(&Key::Str(name.clone())) else {
                    return Fit::Narrow;
                };
                let inner = holds(member, item);
                if inner != Fit::Whole {
                    return inner;
                }
            }
            Fit::Whole
        }
        _ => Fit::Other,
    }
}

/// Checks that `member`, a condition on the fields of `var` alone, holds on
/// `size` states of them.
fn counted(cx: &mut Cx<'_>, var: VarId, member: &Bdd, size: &BigUint) -> Result<(), Error> {
    let name = super::name(cx, var)?.to_owned();
    let mut bits: Vec<Bit> = Vec::new();
    for (path, leaf) in cx.model.layout.iter() {
        let path: &Path = path;
        if matches!(path.first(), Some(Key::Model(head)) if *head == name) {
            bits.extend(&leaf.bits);
        }
    }
    let states = cx.manager.sat_count(member, &bits)?;
    if states != *size {
        return Err(Error::Bug(format!(
            "Init offers {name} {states} states, not its set's {size}"
        )));
    }
    Ok(())
}

/// A value that ranges over `set` on fresh scratch bits, and the condition
/// under which it is a member. [`size`] has admitted the set.
fn scratch(cx: &mut Cx<'_>, set: &Value) -> Result<(Value, Bdd), Error> {
    cx.nested(|cx| match set {
        Value::Members(members) => {
            let mut choices = Vec::with_capacity(members.items.len());
            for (key, when) in members.items.iter() {
                if !cx.manager.is_false(when) {
                    choices.push((ops::atom(cx, key)?, when.clone()));
                }
            }
            let Some((mut value, mut member)) = choices.pop() else {
                // Reached only below a key-less function, or where another
                // choice empties the set: no member, whatever the value.
                let none = cx.manager.constant(false);
                return Ok((Members::default().into(), none));
            };
            // The codes past the last member repeat it, and are excluded.
            let last = choices.len();
            let width = last.bit_width();
            let mut bits = Vec::with_capacity(width as usize);
            for _ in 0..width {
                bits.push(fresh(cx)?);
            }
            let code = |code: usize| {
                u64::try_from(code).map_err(|_| Error::Bug("a code beyond 2^64".to_owned()))
            };
            let at = cx.manager.encoding(&bits, code(last)?)?;
            member = cx.manager.and(&at, &member)?;
            for (index, (choice, when)) in choices.iter().enumerate() {
                let at = cx.manager.encoding(&bits, code(index)?)?;
                value = ops::select(cx, &at, choice, &value)?;
                member = cx.manager.ite(&at, when, &member)?;
            }
            Ok((value, member))
        }
        Value::PowerSet(set) => {
            let Value::Members(domain) = &set.domain else {
                return Err(Error::refusal("Init choice over a non-atomic set"));
            };
            let mut chosen = Members::default();
            let mut member = cx.manager.constant(true);
            for (key, when) in domain.items.iter() {
                if cx.manager.is_false(when) {
                    continue;
                }
                let bit = fresh(cx)?;
                let absent = cx.manager.not(&bit)?;
                let term = cx.manager.or(&absent, when)?;
                member = cx.manager.and(&member, &term)?;
                chosen.items.insert(key.clone(), bit);
            }
            Ok((chosen.into(), member))
        }
        Value::FunctionSpace(space) => {
            let mut function = Function::default();
            let mut member = cx.manager.constant(true);
            for key in dialect::static_set(cx, &space.domain)? {
                let (value, when) = scratch(cx, &space.codomain)?;
                function.0.insert(key, value);
                member = cx.manager.and(&member, &when)?;
            }
            Ok((function.into(), member))
        }
        Value::RecordSpace(space) => {
            let mut record = Function::default();
            let mut member = cx.manager.constant(true);
            for (name, field) in &space.0 {
                let (value, when) = scratch(cx, field)?;
                record.0.insert(name.clone(), value);
                member = cx.manager.and(&member, &when)?;
            }
            Ok((record.into(), member))
        }
        _ => Err(Error::refusal(RANGE)),
    })
}

/// The next scratch bit of this branch.
fn fresh(cx: &mut Cx<'_>) -> Result<Bdd, Error> {
    let at = cx.model.width.saturating_add(cx.model.unexpanded.scratch);
    require(
        at < cx.manager.pairs(),
        "Init choice needs more state bits than a layout may use",
    )?;
    cx.model.unexpanded.scratch += 1;
    cx.manager.current(Bit(at))
}
