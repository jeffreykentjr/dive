//! Assignments by membership: `x \in S` and `x' \in S`.

use super::{Call, extended, image, member_domain, variable};
use crate::bdd::Bdd;
use crate::dialect::{self, EmitBranch, EmitChoice};
use crate::error::{Error, require};
use crate::model::Cx;
use crate::ops;
use crate::value::{Enumeration, Members, Value};
use dive_ir::ExprId;

/// The values `x \in domain` offers in `Init`. Base body of the
/// [`initial_choices`](crate::dialect::Dialect::initial_choices) hook.
///
/// # Errors
///
/// The refusals `Init choice over a non-atomic set` and `Init membership may
/// enumerate duplicate witnesses in a lazy set`, a refusal of members of
/// kinds TLC cannot compare, or `emit`'s error.
pub fn initial_choices(
    cx: &mut Cx<'_>,
    domain: &Value,
    emit: &mut EmitChoice<'_>,
) -> Result<(), Error> {
    if let Value::FunctionSpace(space) = domain {
        return initial_functions(cx, space, emit);
    }
    if let Value::RecordSpace(space) = domain {
        return initial_records(cx, space, emit);
    }
    if let Value::Functions(functions) = domain {
        for function in functions.iter() {
            emit(cx, function.when.clone(), function.value.clone())?;
        }
        return Ok(());
    }
    if let Value::PowerSet(set) = domain {
        return initial_subsets(cx, &set.domain, emit);
    }
    let Value::Members(members) = domain else {
        return Err(Error::refusal("Init choice over a non-atomic set"));
    };
    require(
        members.enumeration != Enumeration::Unproved,
        "Init membership may enumerate duplicate witnesses in a lazy set",
    )?;
    ops::comparable([members.items.keys()])?;
    for (key, included) in members.items.iter() {
        let value = ops::atom(cx, key)?;
        emit(cx, included.clone(), value)?;
    }
    Ok(())
}

/// The values `x \in SUBSET S` offers in `Init`, for a set `S` of scalars:
/// every subset, one witness each.
fn initial_subsets(cx: &mut Cx<'_>, set: &Value, emit: &mut EmitChoice<'_>) -> Result<(), Error> {
    let Value::Members(members) = set else {
        return Err(Error::refusal("Init choice over a non-atomic set"));
    };
    require(
        members.enumeration != Enumeration::Unproved,
        "Init membership may enumerate duplicate witnesses in a lazy set",
    )?;
    ops::comparable([members.items.keys()])?;
    // Every subset is a witness, so 17 members exceed the limit.
    require(
        members.items.len() < 17,
        "Init exceeds 100000 expanded witnesses",
    )?;
    for chosen in 0..1_u32 << members.items.len() {
        let mut subset = Members::default();
        let mut included = cx.manager.constant(true);
        for (index, (key, when)) in members.items.iter().enumerate() {
            if chosen & (1 << index) != 0 {
                subset.items.insert(key.clone(), cx.manager.constant(true));
                included = cx.manager.and(&included, when)?;
            }
        }
        subset.enumeration = Enumeration::Unique;
        emit(cx, included, subset.into())?;
    }
    Ok(())
}

/// The values `x \in [S -> T]` offers in `Init`, for a constant domain `S`
/// and a set `T` of scalars: every function, one witness each, the first
/// domain element varying slowest.
///
/// TLC enumerates the function set once per function, so the generated
/// count is `|T|` to the power `|S|` under the members' conditions. A
/// codomain of other kinds, or one whose enumeration may repeat members,
/// is refused by name.
pub(super) fn initial_functions(
    cx: &mut Cx<'_>,
    space: &crate::value::FunctionSpace,
    emit: &mut EmitChoice<'_>,
) -> Result<(), Error> {
    let keys = dialect::static_set(cx, &space.domain)?;
    let Value::Members(codomain) = &space.codomain else {
        return Err(Error::refusal(
            "Init choice over a function set with a non-atomic codomain",
        ));
    };
    require(
        codomain.enumeration != Enumeration::Unproved,
        "Init membership may enumerate duplicate witnesses in a lazy set",
    )?;
    ops::comparable([codomain.items.keys()])?;
    let mut choices = Vec::with_capacity(codomain.items.len());
    for (key, included) in codomain.items.iter() {
        choices.push((ops::atom(cx, key)?, included.clone()));
    }
    if choices.is_empty() && !keys.is_empty() {
        return Ok(());
    }
    let mut digits = vec![0_usize; keys.len()];
    loop {
        let mut function = crate::value::Function::default();
        let mut included = cx.manager.constant(true);
        for (key, &digit) in keys.iter().zip(&digits) {
            let (value, when) = &choices[digit];
            function.0.insert(key.clone(), value.clone());
            included = cx.manager.and(&included, when)?;
        }
        emit(cx, included, function.into())?;
        // The next function: the last domain element varies fastest.
        let mut position = digits.len();
        loop {
            if position == 0 {
                return Ok(());
            }
            position -= 1;
            digits[position] += 1;
            if digits[position] < choices.len() {
                break;
            }
            digits[position] = 0;
        }
    }
}

/// The values `x \in [f : S, g : T, ...]` offers in `Init` when a field set
/// is a set of functions or records: every record, one witness each, the
/// first field varying slowest. Each field offers what `x \in S` would offer
/// on its own, so the generated count is the product of the fields' counts.
/// A field offering more than [`INIT_LIMIT`](crate::encode::INIT_LIMIT)
/// values is refused as `Init` would be.
pub(super) fn initial_records(
    cx: &mut Cx<'_>,
    space: &crate::value::RecordSpace,
    emit: &mut EmitChoice<'_>,
) -> Result<(), Error> {
    let mut fields = Vec::with_capacity(space.0.len());
    for (name, set) in &space.0 {
        let mut choices: Vec<(Value, Bdd)> = Vec::new();
        dialect::initial_choices(cx, set, &mut |_, included, value| {
            require(
                choices.len() < crate::encode::INIT_LIMIT,
                "Init exceeds 100000 expanded witnesses",
            )?;
            choices.push((value, included));
            Ok(())
        })?;
        if choices.is_empty() {
            return Ok(());
        }
        fields.push((name, choices));
    }
    let mut digits = vec![0_usize; fields.len()];
    loop {
        let mut record = crate::value::Function::default();
        let mut included = cx.manager.constant(true);
        for ((name, choices), &digit) in fields.iter().zip(&digits) {
            let (value, when) = &choices[digit];
            record.0.insert((*name).clone(), value.clone());
            included = cx.manager.and(&included, when)?;
        }
        emit(cx, included, record.into())?;
        // The next record: the last field varies fastest.
        let mut position = digits.len();
        loop {
            if position == 0 {
                return Ok(());
            }
            position -= 1;
            digits[position] += 1;
            if digits[position] < fields[position].1.len() {
                break;
            }
            digits[position] = 0;
        }
    }
}

/// `x' \in S` in an action with `x'` not yet assigned: one witness per
/// value [`next_choices`] offers. `false` when `args` is not that shape.
/// Kept out of [`base`] so its frame, which a long conjunction stacks once
/// per item, does not grow.
#[inline(never)]
pub(super) fn primed_choice(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    args: &[ExprId],
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    let [left, right] = args else {
        return Ok(false);
    };
    let Some((var, true)) = variable(cx, *left, call)? else {
        return Ok(false);
    };
    if call.assigned.contains_key(&var) {
        return Ok(false);
    }
    if image::choose(cx, call, var, *right, emit)? {
        return Ok(true);
    }
    let before = std::mem::replace(&mut cx.model.enumerating, true);
    let domain = member_domain(cx, call, *right);
    cx.model.enumerating = before;
    let domain = domain?;
    next_choices(cx, &domain, &mut |cx, included, value| {
        let active = cx.manager.and(&call.guard, &included)?;
        // A member of a state-dependent set under a false guard is no
        // successor: TLC never reaches it, and its value may lie outside
        // the layout.
        if cx.manager.is_false(&active) {
            return Ok(());
        }
        emit(cx, active, &extended(call.assigned, var, value))
    })?;
    Ok(true)
}

/// The values `x' \in domain` offers in an action: one witness per member,
/// as TLC's `getNextStates` enumerates the set with the loop its
/// `getInitStates` uses for `x \in S`, so the rules of [`initial_choices`]
/// apply. Not a dialect hook: a dialect's `Init` enumeration is not assumed
/// to hold for actions.
///
/// # Errors
///
/// The refusals `Next choice over a non-atomic set` and `Next membership may
/// enumerate duplicate witnesses in a lazy set`, a refusal of members of
/// kinds TLC cannot compare, or `emit`'s error.
pub(super) fn next_choices(
    cx: &mut Cx<'_>,
    domain: &Value,
    emit: &mut EmitChoice<'_>,
) -> Result<(), Error> {
    let subsets;
    let domain = match domain {
        // Every function or record once, as in `Init`.
        Value::FunctionSpace(_) | Value::RecordSpace(_) | Value::Functions(_) => {
            return initial_choices(cx, domain, emit);
        }
        Value::PowerSet(power) => {
            subsets = ops::subset_choices(cx, &power.domain)?;
            &subsets
        }
        other => other,
    };
    let Value::Members(members) = domain else {
        return Err(Error::refusal("Next choice over a non-atomic set"));
    };
    require(
        members.enumeration != Enumeration::Unproved,
        "Next membership may enumerate duplicate witnesses in a lazy set",
    )?;
    ops::comparable([members.items.keys()])?;
    for (key, included) in members.items.iter() {
        let value = ops::atom(cx, key)?;
        emit(cx, included.clone(), value)?;
    }
    Ok(())
}
