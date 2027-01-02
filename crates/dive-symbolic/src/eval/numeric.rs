//! Arithmetic, comparison, intervals and `Cardinality`; the `Sequences`
//! operators are in [`super::sequences`].
//!
//! Every application of a standard-module operator comes here. An
//! operator outside this list is refused as `IR standard operator <name>`,
//! after its operands are evaluated. An `Integers` operator is renamed to
//! its `Naturals` twin before anything else, so every refusal names the
//! `Naturals` operator (`integer operands for NaturalsPlus`, also for
//! `IntegersPlus`).
//!
//! Ported from `scripts/symbolic/engine.py` (`integer`, `cardinality_bound`,
//! `numeric`, and the standard-operator arm of `eval`). Refusals carry the
//! Python engine's text and come in its order. Two behaviors of the Python
//! engine are kept on purpose:
//!
//! - `S..T` walks the operand pairs like every other operator and answers at
//!   the first live pair; when there is none (an operand has no live
//!   alternative, or only spare bit patterns), it returns the empty scalar,
//!   not a set.
//! - `Cardinality(S) <= n` evaluates `n` first. When `n` is not one integer
//!   under every state, both operands are evaluated again in order by the
//!   general path.
//!
//! Where the Python engine fails by accident (unpacking or indexing the
//! argument list), the port refuses by name instead:
//!
//! | Python | Refusal |
//! |---|---|
//! | an operator passed as an argument (`arg["Expr"]`) | `operator argument` |
//! | a standard operator with the wrong number of operands (`a, b = args`) | `standard operator arity: <name>` |
//!
//! No exporter writes either shape.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use dive_ir::{Arg, Expr, ExprId, OpRef, StdOp};
use num_bigint::{BigInt, Sign};
use num_traits::ToPrimitive;

use crate::bdd::Bdd;
use crate::error::{Error, require};
use crate::eval::{self, families::set_shape};
use crate::input::Profile;
use crate::model::{Assigned, Cx, Deferred, Env};
use crate::ops;
use crate::pyrepr::Key;
use crate::value::{Atom, Enumeration, Members, Value};

/// The widest interval `x..y` evaluates: `y - x` must stay below this.
pub const INTERVAL_LIMIT: i128 = 16_384;

/// The most integers an interval with state-dependent ends may hold.
const INTERVAL_LIMIT_MEMBERS: usize = 16_384;
/// The interval ends Core holds inline, `-2^60 .. 2^60 - 1`; it refuses
/// others by name, so the symbolic engine does too.
pub const CORE_INTERVAL: std::ops::RangeInclusive<i128> = -(1 << 60)..=(1 << 60) - 1;

/// The expression of an operand.
fn operand(arg: &Arg) -> Result<ExprId, Error> {
    match arg {
        Arg::Expr { expr, .. } => Ok(*expr),
        Arg::Op { .. } => Err(Error::refusal("operator argument")),
    }
}

/// The operator's name as the Python engine spells it: the IR variant name,
/// with an `Integers` prefix renamed to `Naturals`.
#[must_use]
pub fn python_name(op: StdOp) -> String {
    let name = format!("{op:?}");
    match name.strip_prefix("Integers") {
        Some(rest) => format!("Naturals{rest}"),
        None => name,
    }
}

/// An application of a standard operator, with the `Cardinality(S) <= n`
/// shortcut. The operands are evaluated left to right before the operator
/// is looked at.
///
/// # Errors
///
/// The operands' refusals, then [`numeric`]'s or [`cardinality_bound`]'s.
pub fn apply_std(
    cx: &mut Cx<'_>,
    op: StdOp,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    // A configuration's value for `Nat` or `Int`, as in `Nat = {0, 1}`, is an
    // override of the definition; the expression names the operator.
    if matches!(
        op,
        StdOp::NaturalsNat | StdOp::IntegersNat | StdOp::IntegersInt
    ) && args.is_empty()
        && let Some(value) = super::core::configured_std(cx, op)
    {
        return Ok(value.clone());
    }
    if op == StdOp::SequencesSelectSeq {
        return super::sequences::select_seq(cx, args, env, assigned);
    }
    if matches!(op, StdOp::NaturalsLeq | StdOp::IntegersLeq) {
        let [lhs, rhs] = args else {
            return Err(arity(op));
        };
        let (lhs, rhs) = (operand(lhs)?, operand(rhs)?);
        let ir = cx.ir;
        if let Expr::Apply {
            callee: OpRef::Std(StdOp::FiniteSetsCardinality),
            args: inner,
        } = &eval::node(ir, lhs)?.expr
        {
            let upper = eval::eval(cx, rhs, env, assigned)?;
            if let Some(bound) = ground_int(cx, &upper) {
                let Some(set) = inner.first() else {
                    return Err(arity(StdOp::FiniteSetsCardinality));
                };
                let set = operand(set)?;
                if let Some(n) = super::core::local_product(cx, set, env, assigned)?
                    .and_then(super::comprehension::ProductSize::exact)
                {
                    return Ok(Value::Bool(cx.manager.constant(n <= bound)));
                }
                if let Some(size) = set_shape::cardinality(cx, set, env, assigned)? {
                    return numeric(cx, op, &[size, upper]);
                }
                let members = count_operand(cx, set, env, assigned)?;
                let truth = cardinality_bound(cx, &members, bound)?;
                return Ok(Value::Bool(truth));
            }
        }
    }
    if op == StdOp::FiniteSetsCardinality
        && let [set] = args
    {
        let set = operand(set)?;
        if let Some(n) = super::core::local_product(cx, set, env, assigned)?
            .and_then(super::comprehension::ProductSize::exact)
        {
            return ops::atom(cx, &Key::Int(n));
        }
        if let Some(size) = set_shape::cardinality(cx, set, env, assigned)? {
            return Ok(size);
        }
        let members = count_operand(cx, set, env, assigned)?;
        return cardinality(cx, &members);
    }
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        let expr = operand(arg)?;
        values.push(eval::eval(cx, expr, env, assigned)?);
    }
    if let Some(converted) = empty_conversion(cx, op, &values) {
        return Ok(converted);
    }
    numeric(cx, op, &values)
}

/// The result of a two-term literal here goes only into a count. Do not
/// let another operation consume a set with incompatible alternatives.
fn count_operand(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    if cx.model.doc.profile == Profile::Default
        && cx.model.deferring == Some(Deferred::Invariants)
        && let Expr::SetEnum(items) = &eval::node(cx.ir, expr)?.expr
        && let [left, right] = items.as_ref()
    {
        return cx.nested(|cx| {
            let out = super::core::literal_items(cx, items, env, assigned)?;
            // Both terms have been evaluated, including their partial
            // operators. A record and a tuple with different domain sizes
            // are unequal without comparing field names with indices.
            let left = &eval::node(cx.ir, *left)?.expr;
            let right = &eval::node(cx.ir, *right)?.expr;
            if !matches!(
                (left, right),
                (Expr::Record(fields), Expr::Tuple(slots))
                | (Expr::Tuple(slots), Expr::Record(fields)) if fields.len() != slots.len()
            ) {
                ops::counted_members(cx, &out)?;
            }
            Ok(Members::new(out, Enumeration::Reducible).into())
        });
    }
    eval::eval(cx, expr, env, assigned)
}

/// The integer a scalar is under every state, if it is one alternative
/// that is an integer. A bound outside `i64` becomes the `i64` end of its
/// sign. No finite set's size reaches either end, so [`cardinality_bound`]
/// answers it as `engine.py` answers the exact bound.
fn ground_int(cx: &Cx<'_>, value: &Value) -> Option<i64> {
    let Value::Atom(atom) = value else {
        return None;
    };
    let mut entries = atom.0.iter();
    match (entries.next(), entries.next()) {
        (Some((Key::Int(bound), guard)), None) if cx.manager.is_true(guard) => Some(*bound),
        (Some((Key::BigInt(bound), guard)), None) if cx.manager.is_true(guard) => {
            Some(if bound.sign() == Sign::Minus {
                i64::MIN
            } else {
                i64::MAX
            })
        }
        _ => None,
    }
}

fn arity(op: StdOp) -> Error {
    Error::refusal(format!("standard operator arity: {}", python_name(op)))
}

/// How a binary operator combines one pair of integers.
#[derive(Clone, Copy)]
enum Binary {
    Arithmetic(Arithmetic),
    Compare(fn(Ordering) -> bool),
    Interval,
}

/// An arithmetic operator, on 64-bit operands in `i128`, which no result
/// overflows, or on wider ones as [`BigInt`].
#[derive(Clone, Copy)]
enum Arithmetic {
    Plus,
    Minus,
    Times,
    /// `^`, with a natural exponent other than in `0^0`.
    Power,
    /// Python's `%`, floor modulo; the divisor is positive here.
    Mod,
    /// `\div`, floor division (Python's `//`); the divisor is not zero here.
    Div,
    /// `Naturals.Divide` on TLC's 32-bit integers: Java's truncating
    /// division, decremented only when the quotient is negative and inexact,
    /// and wrapping on `-2^31 \div -1`. Core uses it in the TLC profile for a
    /// specification that loads `Naturals` but not `Integers`.
    DivNaturalsTlc,
}

impl Arithmetic {
    /// The result on 64-bit operands, or `None` where it may not fit in
    /// `i128` and [`Arithmetic::big`] computes it.
    fn small(self, x: i128, y: i128) -> Option<i128> {
        Some(match self {
            Self::Power => return None,
            Self::Plus => x + y,
            Self::Minus => x - y,
            Self::Times => x * y,
            Self::Mod => x.rem_euclid(y),
            Self::Div => {
                let quotient = x / y;
                if x % y != 0 && (x < 0) != (y < 0) {
                    quotient - 1
                } else {
                    quotient
                }
            }
            Self::DivNaturalsTlc => {
                // The operands are TLC profile keys, inside 32 bits.
                let mut quotient = x / y;
                if quotient < 0 && quotient * y != x {
                    quotient -= 1;
                }
                if quotient == 1 << 31 {
                    quotient = -(1 << 31);
                }
                quotient
            }
        })
    }

    fn big(self, x: &BigInt, y: &BigInt) -> BigInt {
        match self {
            Self::Plus => x + y,
            Self::Minus => x - y,
            Self::Times => x * y,
            Self::Power => power(x, y),
            // `%` truncates; with `y > 0` this is the floor remainder.
            Self::Mod => ((x % y) + y) % y,
            // `/` truncates; step down when the quotient is inexact and
            // negative. TLC profile operands are never big.
            Self::Div | Self::DivNaturalsTlc => {
                let quotient = x / y;
                if (x % y).sign() != Sign::NoSign
                    && (x.sign() == Sign::Minus) != (y.sign() == Sign::Minus)
                {
                    quotient - 1
                } else {
                    quotient
                }
            }
        }
    }
}

/// `x^y` for a natural `y`. A result of more than [`ops::ENGINE_BITS`] bits
/// is not computed: one past every profile's range stands for it, which
/// [`ops::integer`] refuses.
fn power(x: &BigInt, y: &BigInt) -> BigInt {
    if x.bits() <= 1 {
        // -1, 0 or 1.
        let even = !y.bit(0);
        return match x.sign() {
            Sign::Minus if even && y.sign() != Sign::NoSign => BigInt::from(1),
            _ if y.sign() == Sign::NoSign => BigInt::from(1),
            _ => x.clone(),
        };
    }
    let exponent = u32::try_from(y)
        .ok()
        .filter(|&y| (x.bits() - 1).saturating_mul(u64::from(y)) <= ops::ENGINE_BITS);
    match exponent {
        Some(y) => x.pow(y),
        None => BigInt::from(1) << (ops::ENGINE_BITS + 1),
    }
}

/// The integers of one pair of alternatives: both in 64 bits, or not.
enum Pair {
    Small(i128, i128),
    Big(BigInt, BigInt),
}

impl Pair {
    fn of(left: &Key, right: &Key) -> Option<Self> {
        match (left, right) {
            (Key::Int(x), Key::Int(y)) => Some(Self::Small(i128::from(*x), i128::from(*y))),
            _ => Some(Self::Big(left.as_integer()?, right.as_integer()?)),
        }
    }

    fn divisor_positive(&self) -> bool {
        match self {
            Self::Small(_, y) => *y > 0,
            Self::Big(_, y) => y.sign() == Sign::Plus,
        }
    }

    fn divisor_zero(&self) -> bool {
        match self {
            Self::Small(_, y) => *y == 0,
            Self::Big(_, y) => y.sign() == Sign::NoSign,
        }
    }

    /// Why TLC stops on `x^y` of this pair, if it does.
    fn power_error(&self) -> Option<&'static str> {
        let (base_zero, exponent) = match self {
            Self::Small(x, y) => (*x == 0, y.signum()),
            Self::Big(x, y) => (
                x.sign() == Sign::NoSign,
                match y.sign() {
                    Sign::Minus => -1,
                    Sign::NoSign => 0,
                    Sign::Plus => 1,
                },
            ),
        };
        match exponent {
            -1 => Some("negative exponent"),
            0 if base_zero => Some("0^0 is undefined"),
            _ => None,
        }
    }

    fn order(&self) -> Ordering {
        match self {
            Self::Small(x, y) => x.cmp(y),
            Self::Big(x, y) => x.cmp(y),
        }
    }

    fn apply(&self, op: Arithmetic) -> BigInt {
        match self {
            Self::Small(x, y) => match op.small(*x, *y) {
                Some(result) => BigInt::from(result),
                None => op.big(&BigInt::from(*x), &BigInt::from(*y)),
            },
            Self::Big(x, y) => op.big(x, y),
        }
    }
}

fn binary(op: StdOp, profile: Profile) -> Option<Binary> {
    use StdOp::{
        IntegersDiv, IntegersDotDot, IntegersExpt, IntegersGeq, IntegersGt, IntegersLeq,
        IntegersLt, IntegersMinus, IntegersMod, IntegersPlus, IntegersTimes, NaturalsDiv,
        NaturalsDotDot, NaturalsExpt, NaturalsGeq, NaturalsGt, NaturalsLeq, NaturalsLt,
        NaturalsMinus, NaturalsMod, NaturalsPlus, NaturalsTimes,
    };
    Some(match op {
        NaturalsDiv if profile == Profile::Tlc => Binary::Arithmetic(Arithmetic::DivNaturalsTlc),
        NaturalsDiv | IntegersDiv => Binary::Arithmetic(Arithmetic::Div),
        NaturalsPlus | IntegersPlus => Binary::Arithmetic(Arithmetic::Plus),
        NaturalsMinus | IntegersMinus => Binary::Arithmetic(Arithmetic::Minus),
        NaturalsTimes | IntegersTimes => Binary::Arithmetic(Arithmetic::Times),
        NaturalsMod | IntegersMod => Binary::Arithmetic(Arithmetic::Mod),
        NaturalsExpt | IntegersExpt => Binary::Arithmetic(Arithmetic::Power),
        NaturalsLeq | IntegersLeq => Binary::Compare(Ordering::is_le),
        NaturalsGeq | IntegersGeq => Binary::Compare(Ordering::is_ge),
        NaturalsLt | IntegersLt => Binary::Compare(Ordering::is_lt),
        NaturalsGt | IntegersGt => Binary::Compare(Ordering::is_gt),
        NaturalsDotDot | IntegersDotDot => Binary::Interval,
        _ => return None,
    })
}

/// The standard integer comparisons. As operators passed to a parameter
/// they still read two operands and return one Boolean.
pub(crate) fn comparison(op: StdOp) -> bool {
    matches!(
        op,
        StdOp::NaturalsLeq
            | StdOp::NaturalsGeq
            | StdOp::NaturalsLt
            | StdOp::NaturalsGt
            | StdOp::IntegersLeq
            | StdOp::IntegersGeq
            | StdOp::IntegersLt
            | StdOp::IntegersGt
    )
}

/// The empty set has one ordering, the empty tuple. Converting
/// it to a bag or taking its bag union gives the empty function.
/// Every operand was evaluated before testing for emptiness.
fn empty_conversion(cx: &Cx<'_>, op: StdOp, args: &[Value]) -> Option<Value> {
    let [Value::Members(set)] = args else {
        return None;
    };
    if !matches!(
        op,
        StdOp::SequencesExtSetToSeqs | StdOp::BagsSetToBag | StdOp::BagsBagUnion
    ) || !set.items.values().all(|when| cx.manager.is_false(when))
    {
        return None;
    }
    if op == StdOp::SequencesExtSetToSeqs {
        let empty = (Key::Tuple(Vec::new()), cx.manager.constant(true));
        Some(Members::new([empty], Enumeration::Unique).into())
    } else {
        Some(crate::value::Function::default().into())
    }
}

/// `Cardinality(S)`, `EmptyBag` and `SetToBag(S)`: a bag is the function from
/// its elements to how often each is in it. `None` for another operator, or
/// for a bag of a set that is not finite.
fn counted(cx: &mut Cx<'_>, op: StdOp, args: &[Value]) -> Result<Option<Value>, Error> {
    match (op, args) {
        (StdOp::FiniteSetsCardinality, [members]) => cardinality(cx, members).map(Some),
        (StdOp::FiniteSetsCardinality, _) => Err(arity(op)),
        (StdOp::BagsEmptyBag, []) => Ok(Some(crate::value::Function::default().into())),
        (StdOp::BagsSetToBag, [set]) => {
            let Value::Members(set) = eval::core::binder_domain(cx, set.clone())? else {
                return Ok(None);
            };
            eval::core::ones(cx, &set).map(Some)
        }
        _ => Ok(None),
    }
}

/// `op` on evaluated operands: the Python engine's `numeric`.
///
/// `Cardinality(S)` is the scalar of each possible member count with the
/// condition under which it is the count. A binary operator combines every
/// pair of alternatives whose conditions meet, skipping spare bit patterns:
/// arithmetic yields a scalar, a comparison the condition under which it
/// holds, and an interval the set of its integers: when the operands vary,
/// each integer is present under the pairs whose interval holds it.
///
/// # Errors
///
/// A refusal of `Cardinality` of a value that is not a finite set, of an
/// operator outside the fragment, of operands that are not integers, of a
/// modulus that is not positive, of a `\div` divisor that can be zero, of an
/// interval with 16384 or more members beyond its first or, with varying ends,
/// more than 16384 integers in all, of an interval end outside Core's
/// [`CORE_INTERVAL`], and of a result outside the profile's range
/// ([`ops::integer`]).
pub fn numeric(cx: &mut Cx<'_>, op: StdOp, args: &[Value]) -> Result<Value, Error> {
    if let Some(counted) = counted(cx, op, args)? {
        return Ok(counted);
    }
    let name = python_name(op);
    if let Some(bitwise) = Bitwise::of(op) {
        return bitwise.apply(cx, args, &format!("integer operands for {name}"));
    }
    if op == StdOp::IntegersNeg {
        let [value] = args else {
            return Err(arity(op));
        };
        return negation(cx, value, &name);
    }
    match op {
        StdOp::SequencesExtContains => return super::sequences::contains(cx, &name, args),
        StdOp::SequencesExtIsPrefix => return super::sequences::is_prefix(cx, &name, args),
        _ if super::sequences::handles(op) => return super::sequences::apply(cx, op, &name, args),
        _ => {}
    }
    let Some(kind) = binary(op, cx.model.doc.profile) else {
        return Err(Error::refusal(format!("IR standard operator {name}")));
    };
    let [a, b] = args else {
        return Err(arity(op));
    };
    let operands = format!("integer operands for {name}");
    let (Value::Atom(a), Value::Atom(b)) = (a, b) else {
        return Err(Error::Refusal(operands));
    };
    let mut result = Atom::default();
    let mut truth = cx.manager.constant(false);
    let mut spread: Option<BTreeMap<i128, Bdd>> = None;
    for (left, lg) in a.0.iter() {
        for (right, rg) in b.0.iter() {
            let guard = cx.manager.and(lg, rg)?;
            if cx.manager.is_false(&guard) {
                continue;
            }
            // Spare bit patterns cannot be produced from a ground Init or a
            // valid assignment. Their arithmetic value is immaterial.
            if left.is_padding() || right.is_padding() {
                continue;
            }
            let Some(pair) = Pair::of(left, right) else {
                return Err(Error::Refusal(operands));
            };
            if matches!(op, StdOp::NaturalsMod | StdOp::IntegersMod) && !pair.divisor_positive() {
                ops::partial(cx, &guard, "modulus must be a positive integer")?;
                continue;
            }
            if matches!(op, StdOp::NaturalsDiv | StdOp::IntegersDiv) && pair.divisor_zero() {
                // Core stops with an error where TLC evaluates it.
                ops::partial(cx, &guard, "division by zero")?;
                continue;
            }
            if matches!(kind, Binary::Arithmetic(Arithmetic::Power))
                && let Some(reason) = pair.power_error()
            {
                ops::partial(cx, &guard, reason)?;
                continue;
            }
            match kind {
                Binary::Interval => {
                    if let Some(whole) = interval_pair(cx, &pair, &guard, &mut spread)? {
                        return Ok(whole);
                    }
                }
                Binary::Compare(holds) => {
                    if holds(pair.order()) {
                        truth = cx.manager.or(&truth, &guard)?;
                    }
                }
                Binary::Arithmetic(arithmetic) => {
                    let key = ops::integer(&pair.apply(arithmetic), cx.model.doc.profile)?;
                    let before = match result.0.get(&key) {
                        Some(before) => before.clone(),
                        None => cx.manager.constant(false),
                    };
                    let after = cx.manager.or(&before, &guard)?;
                    result.0.insert(key, after);
                }
            }
        }
    }
    if let Some(spread) = spread {
        let mut items = Vec::with_capacity(spread.len());
        for (n, present) in spread {
            items.push((
                ops::integer(&BigInt::from(n), cx.model.doc.profile)?,
                present,
            ));
        }
        // An interval holds each integer once, whatever its ends are.
        return Ok(Members::new(items, Enumeration::Unique).into());
    }
    Ok(match kind {
        Binary::Compare(_) => Value::Bool(truth),
        Binary::Arithmetic(_) | Binary::Interval => result.into(),
    })
}

/// One pair of alternatives of `x..y`: the whole interval when the pair's
/// condition always holds, or `None` after adding its integers to `spread`
/// under that condition (ends that vary with the state, #1638).
fn interval_pair(
    cx: &mut Cx<'_>,
    pair: &Pair,
    guard: &Bdd,
    spread: &mut Option<BTreeMap<i128, Bdd>>,
) -> Result<Option<Value>, Error> {
    let narrow = match pair {
        Pair::Small(x, y) => y - x < INTERVAL_LIMIT,
        Pair::Big(x, y) => y - x < BigInt::from(INTERVAL_LIMIT),
    };
    require(narrow, "nonconstant or oversized integer interval")?;
    // Core holds interval ends inline, in 61 bits, and refuses others;
    // nothing independent would check such a set. An end outside 64 bits is
    // outside that range.
    let ends = match *pair {
        Pair::Small(x, y) if CORE_INTERVAL.contains(&x) && CORE_INTERVAL.contains(&y) => {
            Some((x, y))
        }
        _ => None,
    };
    let Some((x, y)) = ends else {
        return Err(Error::refusal(
            "integer interval bound outside the core's 61-bit range",
        ));
    };
    if cx.manager.is_true(guard) {
        return interval(cx, x, y).map(Some);
    }
    // Ends that vary with the state (#1638): each integer belongs under the
    // pairs whose interval holds it.
    let members = spread.get_or_insert_with(BTreeMap::new);
    let mut member = x;
    while member <= y {
        let before = members
            .remove(&member)
            .unwrap_or_else(|| cx.manager.constant(false));
        members.insert(member, cx.manager.or(&before, guard)?);
        member += 1;
    }
    require(
        members.len() <= INTERVAL_LIMIT_MEMBERS,
        "nonconstant or oversized integer interval",
    )?;
    Ok(None)
}

/// A Java method on 32-bit two's-complement integers: the ones of
/// `CommunityModules`' `Bitwise` and `Bits.And` of the pinned Hanoi class.
enum Bitwise {
    /// `And`, `Or` and `Xor` take four integers and read the first two, so
    /// TLC fails on any other argument.
    Pair(fn(i32, i32) -> i32),
    /// `shiftR(n, pos)`.
    Shift,
    /// `Not(x)`.
    Not,
}

impl Bitwise {
    fn of(op: StdOp) -> Option<Self> {
        Some(match op {
            StdOp::BitsAnd | StdOp::BitwiseAnd => Self::Pair(|x, y| x & y),
            StdOp::BitwiseOr => Self::Pair(|x, y| x | y),
            StdOp::BitwiseXor => Self::Pair(|x, y| x ^ y),
            StdOp::BitwiseShiftR => Self::Shift,
            StdOp::BitwiseNot => Self::Not,
            _ => return None,
        })
    }

    /// The method on `x` and `y`; `Not` reads only `x`.
    fn call(&self, x: i32, y: i32) -> i32 {
        match self {
            Self::Pair(method) => method(x, y),
            // `n >>> pos`, whose distance is the low five bits of `pos`.
            Self::Shift => (x.cast_unsigned() >> (y.cast_unsigned() & 31)).cast_signed(),
            // `~x & (Integer.MAX_VALUE >> Integer.numberOfLeadingZeros(x) - 1)`.
            Self::Not => !x & (i32::MAX >> (x.leading_zeros().wrapping_sub(1) & 31)),
        }
    }

    fn apply(&self, cx: &mut Cx<'_>, args: &[Value], operands: &str) -> Result<Value, Error> {
        let arity = match self {
            Self::Pair(_) => 4,
            Self::Shift => 2,
            Self::Not => 1,
        };
        require(args.len() == arity, operands)?;
        let mut ints = Vec::with_capacity(arity);
        for value in args {
            ints.push(java_ints(cx, value, operands)?);
        }
        let unread = vec![(0, cx.manager.constant(true))];
        let mut result = Atom::default();
        for (left, lg) in ints.first().into_iter().flatten() {
            for (right, rg) in ints.get(1).unwrap_or(&unread) {
                let guard = cx.manager.and(lg, rg)?;
                if cx.manager.is_false(&guard) {
                    continue;
                }
                let value = BigInt::from(self.call(*left, *right));
                let key = ops::integer(&value, cx.model.doc.profile)?;
                let before = match result.0.get(&key) {
                    Some(before) => before.clone(),
                    None => cx.manager.constant(false),
                };
                let after = cx.manager.or(&before, &guard)?;
                result.0.insert(key, after);
            }
        }
        Ok(result.into())
    }
}

/// The alternatives of a scalar as Java `int`s, each under its condition.
fn java_ints(cx: &Cx<'_>, value: &Value, operands: &str) -> Result<Vec<(i32, Bdd)>, Error> {
    let Value::Atom(atom) = value else {
        return Err(Error::refusal(operands));
    };
    let mut alternatives = Vec::with_capacity(atom.0.len());
    for (key, guard) in atom.0.iter() {
        if cx.manager.is_false(guard) || key.is_padding() {
            continue;
        }
        let Some(number) = key.as_integer() else {
            return Err(Error::refusal(operands));
        };
        let Some(number) = number.to_i32() else {
            return Err(Error::refusal(ops::OUTSIDE_TLC));
        };
        alternatives.push((number, guard.clone()));
    }
    Ok(alternatives)
}

/// `-x` of each alternative of a scalar, spare bit patterns left out.
fn negation(cx: &mut Cx<'_>, value: &Value, name: &str) -> Result<Value, Error> {
    let operands = format!("integer operands for {name}");
    let Value::Atom(atom) = value else {
        return Err(Error::Refusal(operands));
    };
    let mut result = Atom::default();
    for (key, guard) in atom.0.iter() {
        if cx.manager.is_false(guard) || key.is_padding() {
            continue;
        }
        let Some(x) = key.as_integer() else {
            return Err(Error::Refusal(operands));
        };
        let key = ops::integer(&-x, cx.model.doc.profile)?;
        let before = match result.0.get(&key) {
            Some(before) => before.clone(),
            None => cx.manager.constant(false),
        };
        let after = cx.manager.or(&before, guard)?;
        result.0.insert(key, after);
    }
    Ok(result.into())
}

/// `x..y` with constant ends: the reducible set of its integers.
fn interval(cx: &mut Cx<'_>, x: i128, y: i128) -> Result<Value, Error> {
    let truth = cx.manager.constant(true);
    let mut items = Vec::new();
    let mut n = x;
    while n <= y {
        items.push((
            ops::integer(&BigInt::from(n), cx.model.doc.profile)?,
            truth.clone(),
        ));
        n += 1;
    }
    Ok(Members::new(items, Enumeration::Reducible).into())
}

/// `Cardinality(S)`: each possible count with its condition, counts that
/// cannot occur left out.
fn cardinality(cx: &mut Cx<'_>, members: &Value) -> Result<Value, Error> {
    let members = eval::functions::told_apart(members).unwrap_or_else(|| members.clone());
    let Value::Members(members) = crate::eval::families::sets::set_operand(cx, members)? else {
        return Err(Error::refusal("Cardinality requires a finite set"));
    };
    let falsity = cx.manager.constant(false);
    // counts[n] is the condition under which exactly n of the processed
    // members are present.
    let mut counts = vec![cx.manager.constant(true)];
    for present in members.items.values() {
        let mut next = Vec::with_capacity(counts.len() + 1);
        for n in 0..=counts.len() {
            let more = match n.checked_sub(1) {
                Some(fewer) => counts.get(fewer).unwrap_or(&falsity),
                None => &falsity,
            };
            let same = counts.get(n).unwrap_or(&falsity);
            next.push(cx.manager.ite(present, more, same)?);
        }
        counts = next;
    }
    let mut atom = Atom::default();
    for (n, possible) in counts.into_iter().enumerate() {
        if !cx.manager.is_false(&possible) {
            atom.0.insert(
                ops::integer(&BigInt::from(n), cx.model.doc.profile)?,
                possible,
            );
        }
    }
    Ok(atom.into())
}

/// Whether at most `bound` members of `members` are present. Partial sums
/// above `bound` are never built.
///
/// # Errors
///
/// A refusal of a value that is not a finite set.
pub fn cardinality_bound(cx: &mut Cx<'_>, members: &Value, bound: i64) -> Result<Bdd, Error> {
    let members = eval::functions::told_apart(members).unwrap_or_else(|| members.clone());
    let Value::Members(members) = crate::eval::families::sets::set_operand(cx, members)? else {
        return Err(Error::refusal("Cardinality requires a finite set"));
    };
    let Ok(bound) = usize::try_from(bound) else {
        return Ok(cx.manager.constant(false));
    };
    if bound >= members.items.len() {
        return Ok(cx.manager.constant(true));
    }
    let truth = cx.manager.constant(true);
    // more[i] means at least i+1 of the processed members are present.
    let mut more = vec![cx.manager.constant(false); bound + 1];
    for present in members.items.values().rev() {
        let mut next = Vec::with_capacity(more.len());
        for (i, old) in more.iter().enumerate() {
            let fewer = match i.checked_sub(1) {
                Some(below) => more.get(below).unwrap_or(&truth),
                None => &truth,
            };
            next.push(cx.manager.ite(present, fewer, old)?);
        }
        more = next;
    }
    match more.last() {
        Some(at_least) => cx.manager.not(at_least),
        None => Err(Error::Bug("an empty cardinality bound".to_owned())),
    }
}
