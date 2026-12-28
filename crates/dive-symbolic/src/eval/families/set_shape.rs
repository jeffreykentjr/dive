//! `IsFiniteSet` and `Cardinality` of a product, record set, function set,
//! powerset or `Seq(S)`, decided from its operands.
//!
//! Neither needs a list of the members, so an operand can be infinite, and a
//! factor after an empty one can be a value that is not a set, as in
//! `IsFiniteSet({} \X 7)`, which TLC answers.

use std::collections::BTreeMap;
use std::rc::Rc;

use dive_ir::{BuiltinOp, Expr, ExprId, Field, StdOp};
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};

use super::sets;
use crate::bdd::Bdd;
use crate::error::Error;
use crate::eval::{self, core, numeric};
use crate::input::Profile;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::value::{Atom, Members, Value};

/// The refusal of an operand that is not a set.
const NOT_A_SET: &str = "IsFiniteSet of a value that is not a set";
/// The refusal of `[S -> T]` with an infinite `S` and a `T` whose size the
/// layout does not give.
const OPEN_RANGE: &str = "IsFiniteSet of a function set with an infinite domain";
/// The refusal of an operand of `Cardinality` that is not a finite set.
const NOT_COUNTED: &str = "Cardinality requires a finite set";
/// The refusal of a size of more than [`MAX_SIZE_BITS`] bits.
const TOO_LARGE: &str = "Cardinality of a set of more than 2^(2^20) elements";
/// The most bits a size may have.
const MAX_SIZE_BITS: u64 = 1 << 20;

/// An operand: an expression, or a part of a set already evaluated.
#[derive(Clone, Copy)]
enum Part<'a> {
    Expr(ExprId),
    Value(&'a Value),
}

/// A set by how it is built.
enum Form<'a> {
    Product(Vec<Part<'a>>),
    Records(Vec<Part<'a>>),
    Functions(Part<'a>, Part<'a>),
    Subsets(Part<'a>),
    Sequences(ExprId),
    /// `Nat`, `Int` or `STRING`.
    Infinite,
    /// Any other set, read by its value.
    Other,
}

/// Where a set is finite and where it is empty.
struct Shape {
    finite: Bdd,
    empty: Bdd,
    /// The members, when they are listed.
    items: Option<Rc<Members>>,
}

/// The possible sizes of a set, each with the condition under which it is
/// the size.
type Sizes = BTreeMap<BigInt, Bdd>;

/// `IsFiniteSet(set)` for a set built from other sets, or `None` for a set
/// of another form.
///
/// # Errors
///
/// The operands' refusals, and a refusal of an operand that is not a set,
/// where no earlier factor is empty.
pub(super) fn is_finite(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Bdd>, Error> {
    let (set, env) = resolved(cx, set, env, assigned)?;
    if matches!(form(cx, set)?, Form::Other | Form::Infinite) {
        return Ok(None);
    }
    let open = cx.manager.constant(true);
    Ok(Some(
        shape(cx, Part::Expr(set), &env, assigned, &open)?.finite,
    ))
}

/// `Cardinality(set)` for a powerset, a function set, or a product or record
/// set with such a factor, or `None` for another set, whose members are
/// listed.
///
/// # Errors
///
/// The operands' refusals, and a refusal of an operand that is not a finite
/// set and of a size of more than 2^20 bits.
pub(crate) fn cardinality(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Value>, Error> {
    let (set, env) = resolved(cx, set, env, assigned)?;
    if !counted_by_operands(cx, set, &env, assigned)? {
        return Ok(None);
    }
    let mut result = Atom::default();
    for (size, when) in sizes(cx, Part::Expr(set), &env, assigned)? {
        if !cx.manager.is_false(&when) {
            result
                .0
                .insert(ops::integer(&size, cx.model.doc.profile)?, when);
        }
    }
    Ok(Some(result.into()))
}

/// The set a `LET` name or a definition without parameters stands for, when
/// it is built from other sets, with the frame its body reads.
fn resolved(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<(ExprId, Env), Error> {
    let (mut set, mut env) = (set, env.clone());
    // Each step follows one name, and a definition cannot name itself.
    for _ in 0..cx.limits.depth_limit {
        let next = match &eval::node(cx.ir, set)?.expr {
            Expr::Local(local) => {
                let Some(frame) = env.frame(local.up) else {
                    break;
                };
                if frame.locals.contains_key(&local.slot) {
                    break;
                }
                let Some(binding) = frame.lazy(local.slot) else {
                    break;
                };
                let next = (binding.body, binding.env.clone());
                if !names_a_form(cx, next.0)? {
                    break;
                }
                core::read_stale(cx, frame.is_stale(local.slot))?;
                next
            }
            Expr::Def(def)
                if !cx.ir.def(*def).recursive
                    && !cx.model.overrides.contains_key(def)
                    && names_a_form(cx, cx.ir.def(*def).body)? =>
            {
                core::call(cx, *def, &[], &env, assigned)?
            }
            _ => break,
        };
        (set, env) = next;
    }
    Ok((set, env))
}

/// Whether `set` is built from other sets, or is another name.
fn names_a_form(cx: &Cx<'_>, set: ExprId) -> Result<bool, Error> {
    Ok(
        matches!(eval::node(cx.ir, set)?.expr, Expr::Local(_) | Expr::Def(_))
            || !matches!(form(cx, set)?, Form::Other),
    )
}

fn form<'a>(cx: &Cx<'a>, set: ExprId) -> Result<Form<'a>, Error> {
    if core::integer_set(cx, set)?.is_some() {
        return Ok(Form::Infinite);
    }
    if let Some(range) = core::seq_range(cx, set)? {
        return Ok(Form::Sequences(range));
    }
    Ok(match &eval::node(cx.ir, set)?.expr {
        Expr::Cartesian(items) => Form::Product(items.iter().copied().map(Part::Expr).collect()),
        Expr::RecordSet(fields) => Form::Records(field_parts(fields)),
        Expr::FcnSet { domain, range } => Form::Functions(Part::Expr(*domain), Part::Expr(*range)),
        Expr::Builtin {
            op: BuiltinOp::PowerSet,
            args,
        } => match &**args {
            [base] => Form::Subsets(Part::Expr(*base)),
            _ => Form::Other,
        },
        Expr::Builtin {
            op: BuiltinOp::String,
            ..
        } => Form::Infinite,
        _ => Form::Other,
    })
}

fn field_parts<'a>(fields: &[Field]) -> Vec<Part<'a>> {
    fields.iter().map(|field| Part::Expr(field.value)).collect()
}

fn value_form(value: &Value) -> Form<'_> {
    match value {
        Value::FunctionSpace(space) => {
            Form::Functions(Part::Value(&space.domain), Part::Value(&space.codomain))
        }
        Value::PowerSet(power) => Form::Subsets(Part::Value(&power.domain)),
        Value::RecordSpace(space) => {
            Form::Records(space.0.iter().map(|(_, set)| Part::Value(set)).collect())
        }
        _ => Form::Other,
    }
}

/// The value of an operand of another form. Whether a literal is empty does
/// not depend on which of its members are equal, so the default profile does
/// not compare them (D-062).
fn listed(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
    compared: bool,
) -> Result<Value, Error> {
    if !compared && cx.model.doc.profile == Profile::Default {
        if let Some(literal) = core::local_literal(cx, set, env, assigned)? {
            return Ok(literal.into());
        }
        if let Expr::SetEnum(items) = &eval::node(cx.ir, set)?.expr {
            return cx
                .nested(|cx| core::literal_members(cx, items, env, assigned))
                .map(Into::into);
        }
    }
    let value = cx.nested(|cx| eval::eval(cx, set, env, assigned))?;
    sets::set_operand(cx, value)
}

/// Where `part` is finite and where it is empty. `open` is where no earlier
/// factor has decided the answer. Every operand is evaluated, but only there
/// must it be a set.
fn shape(
    cx: &mut Cx<'_>,
    part: Part<'_>,
    env: &Env,
    assigned: &Assigned,
    open: &Bdd,
) -> Result<Shape, Error> {
    match part {
        Part::Value(value) => {
            let form = value_form(value);
            built(cx, form, value, env, assigned, open)
        }
        Part::Expr(set) => {
            let (set, env) = resolved(cx, set, env, assigned)?;
            let form = form(cx, set)?;
            if !matches!(form, Form::Other) {
                let unread = Value::Atom(Rc::default());
                return cx.nested(|cx| built(cx, form, &unread, &env, assigned, open));
            }
            let value = listed(cx, set, &env, assigned, false)?;
            let form = value_form(&value);
            built(cx, form, &value, &env, assigned, open)
        }
    }
}

/// [`shape`] of a set of the form `form`; `value` is read for
/// [`Form::Other`] only.
fn built(
    cx: &mut Cx<'_>,
    form: Form<'_>,
    value: &Value,
    env: &Env,
    assigned: &Assigned,
    open: &Bdd,
) -> Result<Shape, Error> {
    let (yes, no) = (cx.manager.constant(true), cx.manager.constant(false));
    let (finite, empty) = match form {
        Form::Infinite => (no.clone(), no),
        Form::Subsets(base) => (shape(cx, base, env, assigned, open)?.finite, no),
        Form::Sequences(range) => {
            let range = shape(cx, Part::Expr(range), env, assigned, open)?;
            (cx.manager.and(&range.finite, &range.empty)?, no)
        }
        Form::Functions(domain, range) => {
            let functions = functions(cx, domain, range, env, assigned, open)?;
            (functions.finite, functions.empty)
        }
        Form::Product(parts) => factors(cx, &parts, true, env, assigned, open)?,
        // TLC meets the fields in an order of its own, so an empty field
        // does not excuse one that is not a set.
        Form::Records(parts) => factors(cx, &parts, false, env, assigned, open)?,
        Form::Other => {
            let Value::Members(set) = value else {
                ops::partial(cx, open, NOT_A_SET)?;
                return Ok(Shape {
                    finite: no.clone(),
                    empty: no,
                    items: None,
                });
            };
            let present = present(cx, set)?;
            return Ok(Shape {
                finite: yes,
                empty: cx.manager.not(&present)?,
                items: Some(set.clone()),
            });
        }
    };
    Ok(Shape {
        finite,
        empty,
        items: None,
    })
}

/// Where `set` has a member.
pub(crate) fn present(cx: &mut Cx<'_>, set: &Members) -> Result<Bdd, Error> {
    let members: Vec<Bdd> = set
        .items
        .iter()
        .filter(|(key, _)| !key.is_padding())
        .map(|(_, when)| when.clone())
        .collect();
    cx.manager.any(&members)
}

/// A product or record set is finite where some factor is finite and empty,
/// or where every factor is finite. With `ordered`, a factor need not be a
/// set where an earlier one is finite and empty.
fn factors(
    cx: &mut Cx<'_>,
    parts: &[Part<'_>],
    ordered: bool,
    env: &Env,
    assigned: &Assigned,
    open: &Bdd,
) -> Result<(Bdd, Bdd), Error> {
    let mut decided = cx.manager.constant(false);
    let mut all = cx.manager.constant(true);
    let mut empty = cx.manager.constant(false);
    for &part in parts {
        let undecided = cx.manager.not(&decided)?;
        let now = if ordered {
            cx.manager.and(open, &undecided)?
        } else {
            open.clone()
        };
        let factor = shape(cx, part, env, assigned, &now)?;
        let none = cx.manager.and(&factor.finite, &factor.empty)?;
        decided = cx.manager.or(&decided, &none)?;
        all = cx.manager.and(&all, &factor.finite)?;
        empty = cx.manager.or(&empty, &factor.empty)?;
    }
    Ok((cx.manager.or(&decided, &all)?, empty))
}

/// `[domain -> range]` is finite where the domain is empty, where the range
/// is, where both are finite, and where the range has one member.
fn functions(
    cx: &mut Cx<'_>,
    domain: Part<'_>,
    range: Part<'_>,
    env: &Env,
    assigned: &Assigned,
    open: &Bdd,
) -> Result<Shape, Error> {
    let domain = shape(cx, domain, env, assigned, open)?;
    let nowhere = cx.manager.and(&domain.finite, &domain.empty)?;
    let somewhere = cx.manager.not(&nowhere)?;
    let now = cx.manager.and(open, &somewhere)?;
    let range = shape(cx, range, env, assigned, &now)?;
    let small = cx.manager.or(&domain.finite, &range.empty)?;
    let small = cx.manager.and(&range.finite, &small)?;
    let mut finite = cx.manager.or(&nowhere, &small)?;
    let undecided = cx.manager.not(&finite)?;
    let left = cx.manager.and(&now, &undecided)?;
    let left = cx.manager.and(&left, &range.finite)?;
    if !cx.manager.is_false(&left) {
        if let Some(items) = &range.items {
            ops::comparable([items.items.keys()])?;
            let one = numeric::cardinality_bound(cx, &Value::Members(items.clone()), 1)?;
            let one = cx.manager.and(&one, &range.finite)?;
            finite = cx.manager.or(&finite, &one)?;
        } else {
            ops::partial(cx, &left, OPEN_RANGE)?;
        }
    }
    let inhabited = cx.manager.not(&domain.empty)?;
    Ok(Shape {
        finite,
        empty: cx.manager.and(&inhabited, &range.empty)?,
        items: None,
    })
}

/// Whether the size of `set` comes from its operands' sizes: it is a powerset
/// or a function set, or a product or record set with such a factor.
fn counted_by_operands(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<bool, Error> {
    let parts = match form(cx, set)? {
        Form::Subsets(_) | Form::Functions(..) => return Ok(true),
        Form::Product(parts) | Form::Records(parts) => parts,
        _ => return Ok(false),
    };
    for part in parts {
        if let Part::Expr(part) = part {
            let (part, env) = resolved(cx, part, env, assigned)?;
            if cx.nested(|cx| counted_by_operands(cx, part, &env, assigned))? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn sizes(cx: &mut Cx<'_>, part: Part<'_>, env: &Env, assigned: &Assigned) -> Result<Sizes, Error> {
    let (set, env) = match part {
        Part::Value(value) => return value_sizes(cx, value, env, assigned),
        Part::Expr(set) => resolved(cx, set, env, assigned)?,
    };
    let form = form(cx, set)?;
    if matches!(form, Form::Other) {
        let value = listed(cx, set, &env, assigned, true)?;
        return value_sizes(cx, &value, &env, assigned);
    }
    cx.nested(|cx| built_sizes(cx, form, &env, assigned))
}

fn value_sizes(
    cx: &mut Cx<'_>,
    value: &Value,
    env: &Env,
    assigned: &Assigned,
) -> Result<Sizes, Error> {
    let form = value_form(value);
    if !matches!(form, Form::Other) {
        return built_sizes(cx, form, env, assigned);
    }
    let Value::Atom(counts) = numeric::numeric(
        cx,
        StdOp::FiniteSetsCardinality,
        std::slice::from_ref(value),
    )?
    else {
        return Err(Error::refusal(NOT_COUNTED));
    };
    let mut sizes = Sizes::new();
    for (key, when) in counts.0.iter() {
        let size = key
            .as_integer()
            .ok_or_else(|| Error::Bug("a size that is no integer".to_owned()))?;
        sizes.insert(size, when.clone());
    }
    Ok(sizes)
}

fn built_sizes(
    cx: &mut Cx<'_>,
    form: Form<'_>,
    env: &Env,
    assigned: &Assigned,
) -> Result<Sizes, Error> {
    match form {
        Form::Subsets(base) => {
            let base = sizes(cx, base, env, assigned)?;
            let one = Sizes::from([(BigInt::one(), cx.manager.constant(true))]);
            combined(cx, &base, &one, |members, _| {
                power(&BigInt::from(2), members)
            })
        }
        Form::Functions(domain, range) => {
            let domain = sizes(cx, domain, env, assigned)?;
            let range = sizes(cx, range, env, assigned)?;
            combined(cx, &domain, &range, |domain, range| power(range, domain))
        }
        Form::Product(parts) | Form::Records(parts) => {
            let mut size = Sizes::from([(BigInt::one(), cx.manager.constant(true))]);
            for part in parts {
                let factor = sizes(cx, part, env, assigned)?;
                size = combined(cx, &size, &factor, |a, b| {
                    let product = a * b;
                    (product.bits() <= MAX_SIZE_BITS).then_some(product)
                })?;
            }
            Ok(size)
        }
        Form::Sequences(_) | Form::Infinite | Form::Other => Err(Error::refusal(NOT_COUNTED)),
    }
}

/// `base ^ exponent`, with `0 ^ 0 = 1`, or `None` when it has too many bits.
fn power(base: &BigInt, exponent: &BigInt) -> Option<BigInt> {
    if exponent.is_zero() || base.is_one() {
        return Some(BigInt::one());
    }
    if base.is_zero() {
        return Some(BigInt::zero());
    }
    let exponent = exponent
        .to_u32()
        .filter(|&n| u64::from(n).saturating_mul(base.bits()) <= MAX_SIZE_BITS)?;
    Some(base.pow(exponent))
}

/// `size` of every pair of sizes that can hold together. A pair without one
/// is refused where it is reached.
fn combined(
    cx: &mut Cx<'_>,
    left: &Sizes,
    right: &Sizes,
    size: impl Fn(&BigInt, &BigInt) -> Option<BigInt>,
) -> Result<Sizes, Error> {
    let mut result = Sizes::new();
    for (a, first) in left {
        for (b, second) in right {
            let when = cx.manager.and(first, second)?;
            if cx.manager.is_false(&when) {
                continue;
            }
            let Some(size) = size(a, b) else {
                ops::partial(cx, &when, TOO_LARGE)?;
                continue;
            };
            let when = match result.get(&size) {
                Some(before) => cx.manager.or(before, &when)?,
                None => when,
            };
            result.insert(size, when);
        }
    }
    Ok(result)
}
