//! Evaluation with hidden data: what an expression or an action yields for
//! every value of the parts of a state a `VIEW` drops.
//!
//! A state here is *masked*: each variable is an [`Abs`], a value whose
//! parts may be [`Abs::Hidden`]. [`Session`] evaluates expressions and
//! enumerates an action's successors over such a state. The result is exact
//! for every substitution of the hidden parts, or the evaluation fails with
//! [`Fail::Undecided`]:
//!
//! - a value computed from hidden data is itself hidden, as a [`Term`]:
//!   values computed alike are equal, so `h' = h + 1` holds on a step that
//!   set `h` to `h + 1` whatever `h` is;
//! - an `IF` whose test depends on hidden data has a hidden value;
//! - a decision that depends on hidden data (an action's `IF` or a `CASE`
//!   test, a quantifier's domain, a function argument, an equality whose
//!   known parts agree and whose terms differ) is undecided, and so is a
//!   junction or a quantifier unless another operand decides it;
//! - records, tuples, functions, `EXCEPT`, field selection, application at a
//!   known argument and the sequence operators keep known parts known.
//!
//! **Soundness.** The concrete evaluator never sees hidden data. A
//! subexpression is evaluated concretely only in a state whose masked
//! variables are absent and an environment whose masked slots are unset. A
//! read of either is recorded (`note_missing`), whatever the evaluator then
//! does with the error, and the subexpression is evaluated structurally
//! instead. So every value this module reports as known was computed from
//! known data alone, and every decision it takes reads known data alone.
//!
//! The `VIEW` certificate of temporal checking (issue #1695) is built on
//! this: a class representative whose dropped parts are hidden has, for
//! every value of those parts, the same successors and the same atoms.

#![allow(
    clippy::many_single_char_names,
    clippy::similar_names,
    reason = "short names follow the evaluator's, whose arms these mirror"
)]

use std::cell::Cell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use dive_ir::{
    Arg, Bound, BuiltinOp, DefScope, Expr, ExprId, JunctionKind, LocalRef, OpRef, Pass, QuantKind,
    StdOp, SubstBinding,
};
use dive_value::{Ctx, Value};

use crate::core::Core;
use crate::env::{Dyn, Env, Frame, OpVal, StateRef, Sv, control};
use crate::error::{ErrorClass, EvalError};
use crate::{Evaluator, Scope, St};

pub mod shift;

thread_local! {
    /// Whether a masked evaluation is running on this thread.
    static ACTIVE: Cell<bool> = const { Cell::new(false) };
    /// Whether it read an absent variable or an unset slot.
    static MISSING: Cell<bool> = const { Cell::new(false) };
}

/// Records a read of an absent variable or an unset slot, if a masked
/// evaluation is running. The evaluator calls this wherever it finds a
/// variable without a value or a slot without a binding.
pub(crate) fn note_missing() {
    if ACTIVE.with(Cell::get) {
        MISSING.with(|m| m.set(true));
    }
}

/// Runs `f` with read recording on, and reports whether it read missing data.
fn watched<T>(f: impl FnOnce() -> T) -> (T, bool) {
    let outer = ACTIVE.with(|a| a.replace(true));
    let before = MISSING.with(|m| m.replace(false));
    let r = f();
    let missing = MISSING.with(|m| m.replace(before));
    ACTIVE.with(|a| a.set(outer));
    (r, missing)
}

/// A value whose parts may be hidden.
#[derive(Clone, Debug)]
pub enum Abs {
    /// A value that does not depend on hidden data.
    Known(Value),
    /// Some value, which may depend on hidden data, computed as the term.
    Hidden(Term),
    /// A function (a record, a tuple or a sequence included) with a known
    /// domain, at least one of whose values is not known.
    Fcn(Arc<Partial>),
}

/// How a hidden value is computed. Two values with the same term are equal
/// for every value of the hidden data: a term is a part of one masked state
/// or a deterministic operator applied to values.
#[derive(Clone, Debug)]
pub struct Term(Arc<Node>);

#[derive(Debug)]
enum Node {
    /// The part at `path` of variable `var` in the masked state `mask`.
    Leaf {
        mask: u64,
        var: usize,
        path: Vec<Value>,
        /// The kind of the representative's value there, which every state
        /// of the class has there too (`dive_liveness::view` checks it).
        kind: Option<Kind>,
    },
    /// A deterministic operator applied to values.
    Op { op: TermOp, args: Vec<Abs> },
    /// A value about which nothing is known, the same only as itself.
    Fresh(u64),
    /// `p \o suffix`, with `p` the opaque prefix of the shifted state
    /// `mask` ([`shift`]).
    Shifted { mask: u64, suffix: Value },
    /// `c + k * Len(p)`, `k` not zero, with `p` the opaque prefix of the
    /// shifted state `mask` ([`shift`]).
    Lin {
        mask: u64,
        c: dive_value::Int,
        k: dive_value::Int,
    },
}

/// The operators of [`Node::Op`]: each is a function of its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TermOp {
    Builtin(BuiltinOp),
    Std(StdOp),
    /// `f[x]`.
    Apply,
    /// `IF c THEN a ELSE b`.
    Cond,
    /// `[f EXCEPT ![p] = v]`, the path `p` a tuple.
    Except,
    /// A set of the arguments.
    Set,
}

/// The kind of a value: an operator defined for operands of one kind fails
/// on another, and equality fails between scalars of different kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A Boolean.
    Bool,
    /// An integer.
    Int,
    /// A string.
    Str,
    /// A model value.
    Model,
    /// A set.
    Set,
    /// A function, tuple or record.
    Fcn,
}

impl Kind {
    /// The kind of `v`.
    #[must_use]
    pub const fn of(v: &Value) -> Self {
        match v {
            Value::Bool(_) => Self::Bool,
            Value::Int(_) | Value::BigInt(_) => Self::Int,
            Value::Str(_) => Self::Str,
            Value::Model(_) => Self::Model,
            Value::Set(_) => Self::Set,
            Value::Fcn(_) => Self::Fcn,
        }
    }
}

/// The part of `v` at `path`.
#[must_use]
pub fn value_at<'v>(v: &'v Value, path: &[Value]) -> Option<&'v Value> {
    let Some((first, rest)) = path.split_first() else {
        return Some(v);
    };
    match v {
        Value::Fcn(f) => value_at(f.apply(first)?, rest),
        _ => None,
    }
}

/// The next mask or fresh term number.
static NEXT_TERM: AtomicU64 = AtomicU64::new(0);

impl Term {
    fn fresh() -> Self {
        Self(Arc::new(Node::Fresh(
            NEXT_TERM.fetch_add(1, Ordering::Relaxed),
        )))
    }

    fn op(op: TermOp, args: Vec<Abs>) -> Abs {
        Abs::Hidden(Self(Arc::new(Node::Op { op, args })))
    }

    /// The kind every value the term stands for has, when it is known.
    fn kind(&self) -> Option<Kind> {
        use BuiltinOp as B;
        match &*self.0 {
            Node::Leaf { kind, .. } => *kind,
            Node::Fresh(_) => None,
            // A shifted sequence and a length of the dropped prefix.
            Node::Shifted { .. } => Some(Kind::Fcn),
            Node::Lin { .. } => Some(Kind::Int),
            Node::Op { op, args } => match op {
                TermOp::Std(s) if int_std(*s) => Some(Kind::Int),
                TermOp::Std(s) if comparison_std(*s) => Some(Kind::Bool),
                TermOp::Std(StdOp::IntegersDotDot | StdOp::NaturalsDotDot) | TermOp::Set => {
                    Some(Kind::Set)
                }
                TermOp::Builtin(
                    B::Eq
                    | B::Neq
                    | B::In
                    | B::NotIn
                    | B::Subseteq
                    | B::Not
                    | B::And
                    | B::Or
                    | B::Implies
                    | B::Equiv,
                ) => Some(Kind::Bool),
                TermOp::Cond => match args.as_slice() {
                    [_, a, b] if a.kind() == b.kind() => a.kind(),
                    _ => None,
                },
                _ => None,
            },
        }
    }
}

/// Integer arithmetic that is defined on all integers.
const fn int_std(op: StdOp) -> bool {
    use StdOp as S;
    matches!(
        op,
        S::IntegersPlus
            | S::IntegersMinus
            | S::IntegersTimes
            | S::IntegersNeg
            | S::NaturalsPlus
            | S::NaturalsMinus
            | S::NaturalsTimes
            | S::IntegersDiv
            | S::NaturalsDiv
            | S::IntegersMod
            | S::NaturalsMod
    )
}

/// Integer comparisons.
const fn comparison_std(op: StdOp) -> bool {
    use StdOp as S;
    matches!(
        op,
        S::IntegersLt
            | S::IntegersLeq
            | S::IntegersGt
            | S::IntegersGeq
            | S::NaturalsLt
            | S::NaturalsLeq
            | S::NaturalsGt
            | S::NaturalsGeq
    )
}

/// Whether a built-in operator is a function of its operands' values.
const fn pure_builtin(op: BuiltinOp) -> bool {
    use BuiltinOp as B;
    matches!(
        op,
        B::Eq
            | B::Neq
            | B::In
            | B::NotIn
            | B::Subseteq
            | B::Cup
            | B::Cap
            | B::SetMinus
            | B::PowerSet
            | B::BigUnion
            | B::Domain
            | B::Times
            | B::Not
            | B::And
            | B::Or
            | B::Implies
            | B::Equiv
    )
}

/// A built-in operator applied to values, hidden. It is computed only when
/// it is defined for every value of the hidden parts: equality of two values
/// of one kind (not model values, which TLC may refuse to compare),
/// membership of a value in an enumerated set whose elements all have its
/// kind, and the Boolean operators on Booleans. Anything else may fail in a
/// state the term stands for ([`partial`]). Under TLC's comparisons
/// (`tlc`), a kind says nothing of the elements of a set or the values of
/// a function, and TLC refuses to compare `{1}` with `{"a"}`, so equality
/// and membership of sets and functions are not computed either.
fn builtin_term(op: BuiltinOp, args: &[Abs], e: ExprId, tlc: bool) -> R<Abs> {
    use BuiltinOp as B;
    let comparable = |k: Option<Kind>| {
        k.is_some() && k != Some(Kind::Model) && !(tlc && matches!(k, Some(Kind::Set | Kind::Fcn)))
    };
    let total = match (op, args) {
        (B::Eq | B::Neq, [a, b]) => {
            let k = a.kind();
            comparable(k) && k == b.kind()
        }
        (B::In | B::NotIn, [x, Abs::Known(Value::Set(s))]) => {
            let k = x.kind();
            comparable(k)
                && s.stored_elements()
                    .is_some_and(|items| items.iter().all(|y| Some(Kind::of(y)) == k))
        }
        (B::Not | B::And | B::Or | B::Implies | B::Equiv, _) => {
            args.iter().all(|a| a.kind() == Some(Kind::Bool))
        }
        _ => false,
    };
    if !total {
        return Err(partial(e));
    }
    Ok(if pure_builtin(op) {
        Term::op(TermOp::Builtin(op), args.to_vec())
    } else {
        Abs::Hidden(Term::fresh())
    })
}

/// A standard-module operator applied to values, hidden. An operator that
/// may fail for some values of its operands, such as `\div` by zero or
/// `Head` of the empty sequence, is not computed: a state the term stands
/// for could raise the error ([`total_std`]).
fn std_term(op: StdOp, args: &[Abs], e: ExprId) -> R<Abs> {
    let ints = args.iter().all(|a| a.kind() == Some(Kind::Int));
    let total = ints
        && match op {
            StdOp::IntegersDiv | StdOp::NaturalsDiv | StdOp::IntegersMod | StdOp::NaturalsMod => {
                total_division(op, args.get(1).and_then(Abs::known))
            }
            _ => total_std(op),
        };
    if !total {
        return Err(partial(e));
    }
    Ok(
        if !op.impure() && op.support() == dive_ir::StdSupport::Core {
            Term::op(TermOp::Std(op), args.to_vec())
        } else {
            Abs::Hidden(Term::fresh())
        },
    )
}

/// Whether a standard-module operator on integer operands is defined for
/// all of them: arithmetic other than division, the comparisons and
/// intervals. Every other standard operator over data the VIEW drops is not
/// computed. TLC's 32-bit overflow is not counted (D-058).
const fn total_std(op: StdOp) -> bool {
    (int_std(op)
        && !matches!(
            op,
            StdOp::IntegersDiv | StdOp::NaturalsDiv | StdOp::IntegersMod | StdOp::NaturalsMod
        ))
        || comparison_std(op)
        || matches!(op, StdOp::IntegersDotDot | StdOp::NaturalsDotDot)
}

/// Whether `op` is `\div` or `%` with a positive divisor `d`, for which it
/// is defined (TLC's 32-bit `\div` overflows only for -1).
fn total_division(op: StdOp, d: Option<&Value>) -> bool {
    use StdOp as S;
    let positive = d
        .and_then(Value::as_int)
        .is_some_and(|d| d > dive_value::Int::from(0_i64));
    let division = matches!(
        op,
        S::IntegersDiv | S::NaturalsDiv | S::IntegersMod | S::NaturalsMod
    );
    division && positive
}

/// A partial operator reached by data the VIEW drops: undecided, as a
/// state the operands stand for may make it fail. A junction never sets
/// it aside ([`complete`]).
fn partial(e: ExprId) -> Fail {
    Fail::Undecided {
        expr: e,
        what: "a partial operator (one that can fail, such as division or function application)",
    }
}

/// The entries of a function with hidden values.
#[derive(Clone, Debug)]
pub struct Partial {
    /// The arguments, in the order of the function's domain, with their values.
    entries: Vec<(Value, Abs)>,
    /// What the function is built as once every value is known.
    shape: Shape,
}

/// How to rebuild a [`Partial`] whose values are all known.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    /// A record: string keys.
    Record,
    /// A tuple or a sequence: keys `1..n`.
    Tuple,
    /// Any other function.
    Function,
}

impl Abs {
    /// The value, if it is known.
    #[must_use]
    pub const fn known(&self) -> Option<&Value> {
        match self {
            Self::Known(v) => Some(v),
            _ => None,
        }
    }

    /// The kind every value this stands for has, when it is known.
    #[must_use]
    pub fn kind(&self) -> Option<Kind> {
        match self {
            Self::Known(v) => Some(Kind::of(v)),
            Self::Fcn(_) => Some(Kind::Fcn),
            Self::Hidden(t) => t.kind(),
        }
    }

    /// The part at `path`, when the value has one there.
    #[must_use]
    pub fn at(&self, path: &[Value]) -> Option<Self> {
        let Some((first, rest)) = path.split_first() else {
            return Some(self.clone());
        };
        match self {
            Self::Known(v) => value_at(v, path).map(|v| Self::Known(v.clone())),
            Self::Fcn(p) => p
                .entries
                .iter()
                .find(|(k, _)| k == first)
                .and_then(|(_, v)| v.at(rest)),
            Self::Hidden(_) => None,
        }
    }

    /// Whether some part of the value is hidden.
    #[must_use]
    pub const fn is_known(&self) -> bool {
        matches!(self, Self::Known(_))
    }

    /// `value` with the part at `path` hidden. A key of `path` that the
    /// value at that point does not have leaves the value unchanged.
    ///
    /// # Errors
    /// A value that cannot be rebuilt.
    pub fn hide(&self, path: &[Value], ctx: Ctx) -> Result<Self, EvalError> {
        self.hide_as(path, ctx, &Term::fresh())
    }

    /// `value` with the part at `path` hidden as `leaf`.
    fn hide_as(&self, path: &[Value], ctx: Ctx, leaf: &Term) -> Result<Self, EvalError> {
        let Some((first, rest)) = path.split_first() else {
            return Ok(Self::Hidden(leaf.clone()));
        };
        let Some(partial) = self.entries() else {
            return Ok(self.clone());
        };
        let mut partial = partial;
        for (key, value) in &mut partial.entries {
            if key == first {
                *value = value.hide_as(rest, ctx, leaf)?;
            }
        }
        close(partial.shape, partial.entries, ctx)
    }

    /// `value`, at `at` in variable `var`, with the parts at each of `paths`
    /// (relative to `at`) hidden as leaves of `mask`: the same value as
    /// hiding them one at a time with [`Self::hide_as`], in one pass.
    fn hide_all(
        &self,
        paths: &[&[Value]],
        ctx: Ctx,
        mask: u64,
        var: usize,
        at: &mut Vec<Value>,
    ) -> Result<Self, EvalError> {
        // Hiding a part hides everything below it, whatever else is hidden.
        if paths.iter().any(|p| p.is_empty()) {
            return Ok(Self::Hidden(Term(Arc::new(Node::Leaf {
                mask,
                var,
                path: at.clone(),
                kind: self.kind(),
            }))));
        }
        let Some(mut partial) = self.entries() else {
            return Ok(self.clone());
        };
        #[allow(
            clippy::mutable_key_type,
            reason = "a value's hash cache is its only interior mutability and never changes its hash"
        )]
        let mut below: std::collections::HashMap<&Value, Vec<&[Value]>> =
            std::collections::HashMap::new();
        for path in paths {
            if let Some((first, rest)) = path.split_first() {
                below.entry(first).or_default().push(rest);
            }
        }
        for (key, value) in &mut partial.entries {
            if let Some(rests) = below.get(&*key) {
                at.push(key.clone());
                *value = value.hide_all(rests, ctx, mask, var, at)?;
                at.pop();
            }
        }
        close(partial.shape, partial.entries, ctx)
    }

    /// The parts of a function as entries, for a known function or a partial
    /// one.
    fn entries(&self) -> Option<Partial> {
        match self {
            Self::Fcn(p) => Some((**p).clone()),
            Self::Known(Value::Fcn(f)) => {
                let shape = if f.is_record_literal() {
                    Shape::Record
                } else if f.as_tuple().is_some() {
                    Shape::Tuple
                } else {
                    Shape::Function
                };
                Some(Partial {
                    entries: f.iter().map(|(k, v)| (k, Self::Known(v.clone()))).collect(),
                    shape,
                })
            }
            _ => None,
        }
    }

    /// The masked parts this value holds as they are, each a variable index
    /// and a path, with repeats: the leaves of a state that
    /// [`Session::mask`] hid and that this value, or one of its parts, is.
    /// A leaf that only feeds an operator is not listed: the operator's
    /// result may not depend on it.
    #[must_use]
    pub fn copied_leaves(&self) -> Vec<(usize, Vec<Value>)> {
        let mut out = Vec::new();
        self.collect_copied(&mut out);
        out
    }

    fn collect_copied(&self, out: &mut Vec<(usize, Vec<Value>)>) {
        match self {
            Self::Known(_) => {}
            Self::Hidden(term) => {
                if let Node::Leaf { var, path, .. } = &*term.0 {
                    out.push((*var, path.clone()));
                }
            }
            Self::Fcn(p) => {
                for (_, v) in &p.entries {
                    v.collect_copied(out);
                }
            }
        }
    }

    /// The paths of the hidden parts, each a list of function arguments.
    #[must_use]
    pub fn hidden_paths(&self) -> Vec<Vec<Value>> {
        let mut out = Vec::new();
        self.collect_hidden(&mut Vec::new(), &mut out);
        out
    }

    fn collect_hidden(&self, at: &mut Vec<Value>, out: &mut Vec<Vec<Value>>) {
        match self {
            Self::Known(_) => {}
            Self::Hidden(_) => out.push(at.clone()),
            Self::Fcn(p) => {
                for (k, v) in &p.entries {
                    at.push(k.clone());
                    v.collect_hidden(at, out);
                    at.pop();
                }
            }
        }
    }

    /// Whether `concrete` agrees with this value outside its hidden parts.
    ///
    /// # Errors
    /// An evaluation error comparing two known parts.
    pub fn covers(&self, concrete: &Value, ev: &Evaluator) -> Result<bool, EvalError> {
        match self {
            Self::Hidden(_) => Ok(true),
            Self::Known(v) => ev.equal_values(v, concrete),
            Self::Fcn(p) => {
                let Value::Fcn(f) = concrete else {
                    return Ok(false);
                };
                if f.len() != p.entries.len() {
                    return Ok(false);
                }
                for (k, v) in &p.entries {
                    match f.apply(k) {
                        Some(c) if v.covers(c, ev)? => {}
                        _ => return Ok(false),
                    }
                }
                Ok(true)
            }
        }
    }
}

/// Rebuilds a function from its entries: known when every value is.
fn close(shape: Shape, entries: Vec<(Value, Abs)>, ctx: Ctx) -> Result<Abs, EvalError> {
    if entries.iter().any(|(_, v)| !v.is_known()) {
        return Ok(Abs::Fcn(Arc::new(Partial { entries, shape })));
    }
    let known = entries.into_iter().map(|(k, v)| {
        let Abs::Known(v) = v else {
            unreachable!("checked above")
        };
        (k, v)
    });
    Ok(Abs::Known(match shape {
        Shape::Tuple => Value::tuple(known.map(|(_, v)| v).collect()),
        Shape::Record => {
            let mut fields = Vec::new();
            for (k, v) in known {
                let Value::Str(a) = k else {
                    return Err(EvalError::bug("record with a non-string field"));
                };
                fields.push((a, v));
            }
            Value::record(fields, ctx)?
        }
        Shape::Function => Value::fcn(known.collect(), ctx)?,
    }))
}

/// Why a masked evaluation has no answer.
#[derive(Clone, Debug)]
pub enum Fail {
    /// A decision depends on hidden data.
    Undecided {
        /// The expression whose value was needed.
        expr: ExprId,
        /// What kind of decision it was.
        what: &'static str,
    },
    /// A construct this module does not evaluate over hidden data.
    Unsupported {
        /// The expression.
        expr: ExprId,
        /// What it is.
        what: &'static str,
    },
    /// The evaluation failed for every value of the hidden data.
    Eval(EvalError),
}

impl From<EvalError> for Fail {
    fn from(e: EvalError) -> Self {
        Self::Eval(e)
    }
}

impl std::fmt::Display for Fail {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Undecided { what, .. } => write!(f, "{what} depends on data the VIEW drops"),
            Self::Unsupported { what, .. } => write!(f, "{what} over data the VIEW drops"),
            Self::Eval(e) => write!(f, "{e}"),
        }
    }
}

type R<T> = Result<T, Fail>;

/// A masked state: each variable's value, `None` where unassigned.
pub type Masked = Arc<[Option<Abs>]>;

/// The states an expression is evaluated in.
#[derive(Clone)]
struct ASt {
    s0: Option<Masked>,
    s1: Option<Masked>,
    /// Inside a prime: `s0` is the successor.
    primed: bool,
    /// The concrete evaluator's control bits (`control::ENABLED`,
    /// `control::PRIMED`), which decide TLC's substitution cut-off.
    control: u8,
}

impl ASt {
    fn new(s0: Option<Masked>, s1: Option<Masked>, control: u8) -> Self {
        Self {
            s0,
            s1,
            primed: false,
            control,
        }
    }

    /// Whether `other` is the same pair of states with the same control.
    fn same(&self, other: &Self) -> bool {
        let same = |a: &Option<Masked>, b: &Option<Masked>| match (a, b) {
            (None, None) => true,
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            _ => false,
        };
        same(&self.s0, &other.s0)
            && same(&self.s1, &other.s1)
            && self.primed == other.primed
            && self.control == other.control
    }
}

/// What a slot holds.
#[derive(Clone)]
enum ASlot {
    Unset,
    /// A binding with no hidden data.
    Sv(Sv),
    /// A value with hidden data.
    Abs(Abs),
    /// A lazily evaluated definition.
    Thunk(Arc<AThunk>),
    /// An operator defined here, closing over an abstract frame.
    Op {
        def: dive_ir::DefId,
        parent: Option<Arc<AFrame>>,
        dynamic: ADyn,
    },
    /// A recursive function's name, inside its definition.
    Rec(Arc<ARec>),
}

struct AThunk {
    expr: ExprId,
    env: AEnv,
    st: ASt,
    value: OnceLock<R<Abs>>,
}

struct ARec {
    name: dive_ir::Slot,
    bounds: Vec<Bound>,
    body: ExprId,
    env: AEnv,
    st: ASt,
    /// Its domain, for a constant-time membership test on each application.
    #[allow(
        clippy::mutable_key_type,
        reason = "domain values are immutable; their cached hashes preserve semantic equality"
    )]
    domain: std::collections::HashSet<Value>,
    memo: std::sync::Mutex<HashMap<Value, Abs>>,
}

#[derive(Clone)]
struct AFrame {
    def: dive_ir::DefId,
    depth: u32,
    slots: Vec<ASlot>,
    parent: Option<Arc<AFrame>>,
}

/// Substitutions pushed while evaluating with hidden data, newest last, over
/// the concrete dynamic context of the scope evaluation started in.
#[derive(Clone, Default)]
struct ADyn {
    base: Dyn,
    subst: Vec<(dive_ir::DeclId, ASlot)>,
    at: Option<Abs>,
    /// `Context.branch`: how many of `subst` an `ENABLED` hides from a
    /// cut-off lookup (with all of `base`).
    cut: Option<usize>,
}

impl ADyn {
    /// `Context.branch`.
    fn branch(&mut self) {
        self.cut = Some(self.subst.len());
    }

    /// `Context.lookup(decl, cutoff)`.
    fn lookup(&self, decl: dive_ir::DeclId, cutoff: bool) -> Option<ASlot> {
        let floor = if cutoff { self.cut.unwrap_or(0) } else { 0 };
        if let Some((_, s)) = self
            .subst
            .get(floor..)
            .unwrap_or_default()
            .iter()
            .rev()
            .find(|(d, _)| *d == decl)
        {
            return Some(s.clone());
        }
        if cutoff && self.cut.is_some() {
            return None;
        }
        self.base
            .lookup_cut(decl, cutoff)
            .map(|sv| ASlot::Sv(sv.clone()))
    }
}

#[derive(Clone)]
struct AEnv {
    frame: Arc<AFrame>,
    dynamic: ADyn,
}

/// An abstract frame over a concrete one.
fn aframe(f: &Arc<Frame>) -> Arc<AFrame> {
    Arc::new(AFrame {
        def: f.def,
        depth: f.depth,
        slots: f.slots.iter().map(|s| ASlot::Sv(s.clone())).collect(),
        parent: f.parent.as_ref().map(aframe),
    })
}

impl AEnv {
    fn from_env(env: &Env) -> Self {
        Self {
            frame: aframe(&env.frame),
            dynamic: ADyn {
                base: env.dynamic.clone(),
                subst: Vec::new(),
                at: None,
                cut: None,
            },
        }
    }

    fn frame_up(&self, up: u32) -> Option<&Arc<AFrame>> {
        let mut f = &self.frame;
        for _ in 0..up {
            f = f.parent.as_ref()?;
        }
        Some(f)
    }

    fn frame_at_depth(&self, depth: u32) -> Option<&Arc<AFrame>> {
        let mut f = &self.frame;
        while f.depth > depth {
            f = f.parent.as_ref()?;
        }
        (f.depth == depth).then_some(f)
    }

    fn slot(&self, lr: LocalRef) -> Option<ASlot> {
        let enabled = self.dynamic.cut.is_some() || self.dynamic.base.cut.is_some();
        Some(match self.frame_up(lr.up)?.slots.get(lr.slot.index())? {
            ASlot::Sv(sv) => ASlot::Sv(sv.read_in(enabled).clone()),
            slot => slot.clone(),
        })
    }

    fn bind(&mut self, slot: usize, v: ASlot) {
        let f = Arc::make_mut(&mut self.frame);
        if f.slots.len() <= slot {
            f.slots.resize(slot + 1, ASlot::Unset);
        }
        f.slots[slot] = v;
    }
}

/// Evaluates expressions and actions over masked states.
pub struct Session {
    core: Arc<Core>,
    /// Expression evaluations so far; the host's stop is polled every
    /// `POLL` of them.
    work: std::cell::Cell<u64>,
    /// `work` when the current public call began; `WORK` bounds one call.
    began: std::cell::Cell<u64>,
    /// The prefix alphabet of a shifted session ([`shift`]), `None` for a
    /// masked one.
    shift: Option<Arc<[Value]>>,
}

impl Evaluator {
    /// A session for evaluating over masked states.
    #[must_use]
    pub fn hidden_session(&self) -> Session {
        Session {
            core: self.core.clone(),
            work: std::cell::Cell::new(0),
            began: std::cell::Cell::new(0),
            shift: None,
        }
    }
}

/// A branch of an action: the successor's variables, `None` while unassigned.
type Branch = Vec<Option<Abs>>;

impl Session {
    /// Whether the run compares values by TLC's rules (`--compat=tlc`).
    fn tlc_comparisons(&self) -> bool {
        self.core.opts.comparisons == crate::Comparisons::Tlc
    }

    /// How often the host's stop is polled, in expression evaluations.
    const POLL: u64 = 1 << 10;

    /// The evaluations one call of [`Session::eval`], [`Session::successors`]
    /// or [`Session::enabled`] may make: hidden data can make an otherwise
    /// cheap recursion branch on every call, and evaluation over it is never
    /// cached by value.
    pub const WORK: u64 = 20_000_000;

    /// Starts one public call's budget.
    fn begin(&self) {
        self.began.set(self.work.get());
    }

    /// Charges one evaluation: an interruption when the host's control asks
    /// to stop (time limit, cancellation), a resource limit when the budget
    /// is spent.
    fn charge(&self, e: ExprId) -> R<()> {
        let n = self.work.get() + 1;
        self.work.set(n);
        if n.is_multiple_of(Self::POLL) {
            self.core.host.check_control().map_err(Fail::Eval)?;
        }
        if n - self.began.get() > Self::WORK {
            return Err(Fail::Eval(
                EvalError::resource_limit(format!(
                    "hidden evaluation budget of {} evaluations exhausted",
                    Self::WORK
                ))
                .at(e),
            ));
        }
        Ok(())
    }

    /// A masked state from a concrete one, with the parts at `paths` hidden.
    /// Each path is a variable index and a list of function arguments.
    ///
    /// # Errors
    /// A value that cannot be rebuilt.
    pub fn mask(
        &self,
        state: &[Value],
        paths: &[(usize, Vec<Value>)],
    ) -> Result<Masked, EvalError> {
        let mask = NEXT_TERM.fetch_add(1, Ordering::Relaxed);
        // All of a variable's paths are hidden in one pass over its value,
        // so a mask of many parts of one function rebuilds it once.
        let mut by_var: Vec<Vec<&[Value]>> = vec![Vec::new(); state.len()];
        for (var, path) in paths {
            if let Some(group) = by_var.get_mut(*var) {
                group.push(path);
            }
        }
        let mut out: Vec<Option<Abs>> = Vec::with_capacity(state.len());
        for (var, (value, group)) in state.iter().zip(&by_var).enumerate() {
            let known = Abs::Known(value.clone());
            out.push(Some(if group.is_empty() {
                known
            } else {
                known.hide_all(group, self.core.ctx, mask, var, &mut Vec::new())?
            }));
        }
        Ok(out.into())
    }

    /// The value of `expr` in `scope` at the masked state `s0`, and at the
    /// successor `s1` for an action-level expression.
    ///
    /// # Errors
    /// [`Fail`].
    pub fn eval(&self, scope: &Scope, expr: ExprId, s0: &Masked, s1: Option<&Masked>) -> R<Abs> {
        self.begin();
        let _shift = self.shift_guard();
        let st = ASt::new(Some(s0.clone()), s1.cloned(), control::CLEAR);
        self.eval_in(&mut AEnv::from_env(&scope.env), &st, expr)
    }

    /// The successors of the action `expr` in `scope` from the masked state
    /// `s0`, in the order the action's disjuncts and domains give them.
    ///
    /// # Errors
    /// [`Fail`]; a successor with an unassigned variable is unsupported.
    pub fn successors(&self, scope: &Scope, expr: ExprId, s0: &Masked) -> R<Vec<Masked>> {
        self.begin();
        let _shift = self.shift_guard();
        let n = self.core.ir.vars().len();
        let mut env = AEnv::from_env(&scope.env);
        let branches = self.act(&mut env, s0, vec![None; n], expr)?;
        branches
            .into_iter()
            .map(|b| {
                if b.iter().any(Option::is_none) {
                    return Err(Fail::Unsupported {
                        expr,
                        what: "a successor with an unassigned variable",
                    });
                }
                Ok(b.into())
            })
            .collect()
    }

    /// Whether the action `expr` in `scope` is enabled at `s0`: with `sub`,
    /// whether it has a step that changes `sub` (`ENABLED <<A>>_sub`).
    ///
    /// # Errors
    /// [`Fail`].
    pub fn enabled(
        &self,
        scope: &Scope,
        expr: ExprId,
        sub: Option<ExprId>,
        s0: &Masked,
    ) -> R<bool> {
        self.begin();
        let _shift = self.shift_guard();
        // `Evaluator::enabled_scoped`: TLC's search in a branched context.
        let mut env = AEnv::from_env(&scope.env);
        self.admit_enabled(&env, expr)?;
        env.dynamic.branch();
        let acts = sub.and_then(|sub| econs(None, EKind::Changed, sub, &env));
        let n = self.core.ir.vars().len();
        self.en(expr, &acts, &env, s0, vec![None; n])
    }

    // ---------------------------------------------------------------------
    // Concrete evaluation of the known parts
    // ---------------------------------------------------------------------

    fn concrete_state(m: Option<&Masked>) -> StateRef {
        match m {
            None => StateRef::Null,
            Some(m) => StateRef::Vals(
                m.iter()
                    .map(|v| match v {
                        Some(Abs::Known(v)) => Some(v.clone()),
                        _ => None,
                    })
                    .collect(),
            ),
        }
    }

    /// Refuses an `ENABLED` that may reach an argument, a `LET` value or an
    /// operator bound around it in a specification with an instance that
    /// renames variables: this module does not tell whose variable a primed
    /// name in it is (`crate::enabled_scope`).
    fn admit_enabled(&self, env: &AEnv, e: ExprId) -> R<()> {
        if !self.core.isolates_enabled {
            return Ok(());
        }
        let ir = &self.core.ir;
        let varies = |expr: ExprId| ir.node(expr).level != dive_ir::Level::Constant;
        let mut frame = Some(&env.frame);
        while let Some(f) = frame {
            let captured = f.slots.iter().any(|slot| match slot {
                ASlot::Sv(Sv::Thunk(t)) => varies(t.expr),
                ASlot::Sv(Sv::Fcn(f)) => varies(f.body),
                ASlot::Thunk(t) => varies(t.expr),
                ASlot::Rec(r) => varies(r.body),
                ASlot::Sv(Sv::Op(_)) | ASlot::Op { .. } => true,
                ASlot::Sv(_) | ASlot::Abs(_) | ASlot::Unset => false,
            });
            if captured {
                return Err(Fail::Unsupported {
                    expr: e,
                    what: "ENABLED over an argument, with an INSTANCE that renames variables",
                });
            }
            frame = f.parent.as_ref();
        }
        Ok(())
    }

    fn concrete_st(st: &ASt) -> St {
        St {
            s0: Self::concrete_state(st.s0.as_ref()),
            s1: Self::concrete_state(st.s1.as_ref()),
            control: st.control,
            enabled: None,
        }
    }

    fn concrete_slot(s: &ASlot) -> Sv {
        match s {
            ASlot::Sv(sv) => sv.clone(),
            // Concretely a lazy value too, whose hidden reads are recorded.
            ASlot::Thunk(t) => Sv::Thunk(crate::env::Thunk::new(
                t.expr,
                Self::concrete_env(&t.env),
                false,
            )),
            // An operator closes over its frame, whose hidden slots are
            // unset in the concrete copy.
            ASlot::Op {
                def,
                parent,
                dynamic,
            } => Sv::op(OpVal::Def {
                def: *def,
                parent: parent.as_deref().map(Self::concrete_frame),
                dynamic: Some(Self::concrete_dyn(dynamic)),
            }),
            ASlot::Unset | ASlot::Abs(_) | ASlot::Rec(_) => Sv::Unset,
        }
    }

    fn concrete_frame(f: &AFrame) -> Arc<Frame> {
        let parent = f.parent.as_deref().map(Self::concrete_frame);
        let mut env = Env::new(f.def, f.depth, f.slots.len(), parent, Dyn::default());
        for (i, s) in f.slots.iter().enumerate() {
            env.bind(i, Self::concrete_slot(s));
        }
        env.frame
    }

    fn concrete_dyn(d: &ADyn) -> Dyn {
        let mut dynamic = d.base.clone();
        for (i, (decl, s)) in d.subst.iter().enumerate() {
            if d.cut == Some(i) {
                dynamic.branch();
            }
            dynamic.push(*decl, Self::concrete_slot(s));
        }
        if d.cut == Some(d.subst.len()) {
            dynamic.branch();
        }
        dynamic.at = match &d.at {
            Some(Abs::Known(v)) => Some(v.clone()),
            _ => None,
        };
        dynamic
    }

    fn concrete_env(env: &AEnv) -> Env {
        Env {
            frame: Self::concrete_frame(&env.frame),
            dynamic: Self::concrete_dyn(&env.dynamic),
        }
    }

    /// The concrete value of `e`, or `None` if computing it reads hidden data.
    fn delegate(&self, env: &AEnv, st: &ASt, e: ExprId) -> Option<R<Abs>> {
        let mut cenv = Self::concrete_env(env);
        let cst = Self::concrete_st(st);
        let (r, missing) = watched(|| {
            self.core
                .eval(&mut cenv, &cst, e)
                .and_then(|ev| self.core.embed(ev))
        });
        if missing {
            return None;
        }
        Some(r.map(Abs::Known).map_err(Fail::Eval))
    }

    // ---------------------------------------------------------------------
    // Expressions
    // ---------------------------------------------------------------------

    fn eval_in(&self, env: &mut AEnv, st: &ASt, e: ExprId) -> R<Abs> {
        self.charge(e)?;
        if let Some(r) = self.delegate(env, st, e) {
            return r;
        }
        self.structural(env, st, e)
    }

    /// The Boolean `e`; a Boolean term of hidden data is undecided as
    /// [`complete`], any other hidden value as [`partial`].
    fn decide(&self, env: &mut AEnv, st: &ASt, e: ExprId, what: &'static str) -> R<bool> {
        match self.eval_in(env, st, e)? {
            Abs::Known(Value::Bool(b)) => Ok(b),
            Abs::Known(_) => Err(Fail::Eval(EvalError::general(format!(
                "{what} is not a Boolean"
            )))),
            a if a.kind() == Some(Kind::Bool) => Err(Fail::Undecided {
                expr: e,
                what: COMPLETE,
            }),
            _ => Err(partial(e)),
        }
    }

    fn known(&self, env: &mut AEnv, st: &ASt, e: ExprId, what: &'static str) -> R<Value> {
        match self.eval_in(env, st, e)? {
            Abs::Known(v) => Ok(v),
            _ => Err(Fail::Undecided { expr: e, what }),
        }
    }

    fn elements(&self, set: &Value, e: ExprId) -> R<Arc<[Value]>> {
        match set {
            Value::Set(s) => Ok(s.elements(self.core.ctx).map_err(EvalError::from)?),
            _ => Err(Fail::Unsupported {
                expr: e,
                what: "a quantifier over a non-set",
            }),
        }
    }

    #[allow(clippy::too_many_lines, reason = "one arm per construct")]
    fn structural(&self, env: &mut AEnv, st: &ASt, e: ExprId) -> R<Abs> {
        let ir = self.core.ir.clone();
        let node = ir.node(e);
        let ctx = self.core.ctx;
        match &node.expr {
            Expr::Var { var, primed } => Self::read_var(st, var.index(), *primed, e),
            Expr::Local(lr) => {
                let slot = env.slot(*lr).unwrap_or(ASlot::Unset);
                self.force(env, st, &slot, e)
            }
            Expr::Def(d) => {
                let d = self.core.redirect(*d);
                self.call(env, st, d, None, &[], e)
            }
            Expr::Apply { callee, args } => self.apply(env, st, callee, args, e),
            Expr::Builtin { op, args } => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.eval_in(env, st, *a)?);
                }
                self.builtin(*op, &vals, e)
            }
            Expr::Junction { kind, items, .. } => {
                // An operand that depends on hidden data does not matter when
                // another decides the junction: in either evaluation order
                // the junction has that operand's value.
                let decides = *kind == JunctionKind::Or;
                let mut pending = Pending::default();
                for item in items {
                    let r = self.decide(env, st, *item, "a junction operand");
                    let may_fail = !complete(&r, *item);
                    if pending.decides(r, decides, may_fail)? {
                        return Ok(Abs::Known(Value::Bool(decides)));
                    }
                }
                pending.finish_at(Abs::Known(Value::Bool(!decides)), e)
            }
            Expr::Not(a) => Ok(Abs::Known(Value::Bool(!self.decide(
                env,
                st,
                *a,
                "a negation",
            )?))),
            Expr::Implies(a, b) => {
                if !self.decide(env, st, *a, "an implication")? {
                    return Ok(Abs::Known(Value::TRUE));
                }
                Ok(Abs::Known(Value::Bool(self.decide(
                    env,
                    st,
                    *b,
                    "an implication",
                )?)))
            }
            Expr::Equiv(a, b) => {
                let x = self.decide(env, st, *a, "an equivalence")?;
                let y = self.decide(env, st, *b, "an equivalence")?;
                Ok(Abs::Known(Value::Bool(x == y)))
            }
            Expr::If { cond, then, other } => match self.eval_in(env, st, *cond)? {
                Abs::Known(Value::Bool(true)) => self.eval_in(env, st, *then),
                Abs::Known(Value::Bool(false)) => self.eval_in(env, st, *other),
                Abs::Known(_) => Err(Fail::Eval(EvalError::general(
                    "an IF test is not a Boolean",
                ))),
                c if c.kind() != Some(Kind::Bool) => Err(partial(e)),
                c => {
                    // A value chosen by hidden data: both branches, each of
                    // which must evaluate for every value of that data.
                    // A stop or a spent budget is kept as it is.
                    let undecided = |f: Fail| {
                        if f.ends_evaluation() {
                            f
                        } else {
                            Fail::Undecided {
                                expr: e,
                                what: "an IF test",
                            }
                        }
                    };
                    let a = self.eval_in(env, st, *then).map_err(undecided)?;
                    let b = self.eval_in(env, st, *other).map_err(undecided)?;
                    if self.same(&a, &b)? {
                        return Ok(a);
                    }
                    Ok(Term::op(TermOp::Cond, vec![c, a, b]))
                }
            },
            Expr::Case { arms, other } => {
                for arm in arms {
                    if self.decide(env, st, arm.guard, "a CASE guard")? {
                        return self.eval_in(env, st, arm.value);
                    }
                }
                match other {
                    Some(o) => self.eval_in(env, st, *o),
                    None => Err(Fail::Eval(EvalError::general(
                        "Attempted to evaluate a CASE with no conditions true.",
                    ))),
                }
            }
            Expr::Quant { kind, bounds, body } => {
                let mut found = None;
                let mut result = *kind == QuantKind::Forall;
                let mut pending = Pending::default();
                self.for_each_binding(env, st, bounds, e, &mut |this, env| {
                    if *kind != QuantKind::Choose {
                        // As for a junction: a body that depends on hidden
                        // data does not matter once another decides.
                        let decides = *kind == QuantKind::Exists;
                        let r = this.decide(env, st, *body, "a quantifier body");
                        let may_fail = !complete(&r, *body);
                        if pending.decides(r, decides, may_fail)? {
                            result = decides;
                            return Ok(false);
                        }
                        return Ok(true);
                    }
                    if this.decide(env, st, *body, "a quantifier body")? {
                        found = Some(Self::bound_value(env, bounds)?);
                        return Ok(false);
                    }
                    Ok(true)
                })?;
                if *kind == QuantKind::Choose {
                    return found.map(Abs::Known).ok_or_else(|| {
                        Fail::Eval(EvalError::general(
                            "Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.",
                        ))
                    });
                }
                if result != (*kind == QuantKind::Forall) {
                    return Ok(Abs::Known(Value::Bool(result)));
                }
                pending.finish_at(Abs::Known(Value::Bool(result)), e)
            }
            Expr::SetFilter { bound, pred } => {
                let mut kept = Vec::new();
                let bounds = std::slice::from_ref(bound);
                self.for_each_binding(env, st, bounds, e, &mut |this, env| {
                    if this.decide(env, st, *pred, "a set filter")? {
                        kept.push(Self::bound_value(env, bounds)?);
                    }
                    Ok(true)
                })?;
                Ok(Abs::Known(Value::set(kept, ctx).map_err(EvalError::from)?))
            }
            Expr::SetMap { expr, bounds } => {
                let mut out = Vec::new();
                self.for_each_binding(env, st, bounds, e, &mut |this, env| {
                    out.push(this.eval_in(env, st, *expr)?);
                    Ok(true)
                })?;
                Ok(set_of(out, ctx)?)
            }
            Expr::FcnCons { bounds, body } => {
                let mut entries = Vec::new();
                self.for_each_binding(env, st, bounds, e, &mut |this, env| {
                    let key = Self::bound_value(env, bounds)?;
                    entries.push((key, this.eval_in(env, st, *body)?));
                    Ok(true)
                })?;
                let shape = tuple_shape(&entries);
                Ok(close(shape, entries, ctx)?)
            }
            Expr::RecFcn { name, bounds, body } => {
                let [b] = &bounds[..] else {
                    return Err(Fail::Unsupported {
                        expr: e,
                        what: "a recursive function of several arguments",
                    });
                };
                if b.tuple || b.vars.len() != 1 {
                    return Err(Fail::Unsupported {
                        expr: e,
                        what: "a recursive function of several arguments",
                    });
                }
                let domain = match b.domain {
                    Some(d) => self.known(env, st, d, "a function's domain")?,
                    None => {
                        return Err(Fail::Unsupported {
                            expr: e,
                            what: "an unbounded recursive function",
                        });
                    }
                };
                let domain = self.elements(&domain, e)?.to_vec();
                let rec = Arc::new(ARec {
                    name: *name,
                    bounds: bounds.to_vec(),
                    body: *body,
                    env: env.clone(),
                    st: st.clone(),
                    domain: domain.iter().cloned().collect(),
                    memo: std::sync::Mutex::new(HashMap::new()),
                });
                let mut entries = Vec::with_capacity(domain.len());
                for key in domain {
                    let value = self.rec_apply(&rec, &key)?;
                    entries.push((key, value));
                }
                let shape = tuple_shape(&entries);
                Ok(close(shape, entries, ctx)?)
            }
            Expr::SetEnum(items) => {
                let mut out = Vec::with_capacity(items.len());
                for i in items {
                    out.push(self.eval_in(env, st, *i)?);
                }
                Ok(set_of(out, ctx)?)
            }
            Expr::Tuple(items) => {
                let mut entries = Vec::with_capacity(items.len());
                for (i, item) in items.iter().enumerate() {
                    entries.push((index_key(i), self.eval_in(env, st, *item)?));
                }
                Ok(close(Shape::Tuple, entries, ctx)?)
            }
            Expr::Record(fields) => {
                let names = self.core.field_atoms(e)?.to_vec();
                let mut entries = Vec::with_capacity(fields.len());
                for (f, a) in fields.iter().zip(names) {
                    entries.push((Value::Str(a), self.eval_in(env, st, f.value)?));
                }
                Ok(close(Shape::Record, entries, ctx)?)
            }
            Expr::FcnApply { fcn, arg } => {
                if let Expr::Local(lr) = &ir.node(*fcn).expr
                    && let Some(ASlot::Rec(rec)) = env.slot(*lr)
                {
                    let key = self.known(env, st, *arg, "a function argument")?;
                    return self.rec_apply(&rec, &key);
                }
                let f = self.eval_in(env, st, *fcn)?;
                let a = self.eval_in(env, st, *arg)?;
                self.apply_value(&f, &a, e)
            }
            Expr::RecordSelect { record, .. } => {
                let r = self.eval_in(env, st, *record)?;
                let name = self.core.field_atoms(e)?[0].clone();
                self.apply_value(&r, &Abs::Known(Value::Str(name)), e)
            }
            Expr::Except { base, updates } => {
                let mut value = self.eval_in(env, st, *base)?;
                for u in updates {
                    let mut path = Vec::with_capacity(u.path.len());
                    for p in &*u.path {
                        match self.eval_in(env, st, *p)? {
                            Abs::Known(k) => path.push(k),
                            // The update runs, and may fail, in the
                            // states where the key is in the domain: not
                            // computed.
                            _ => return Err(partial(e)),
                        }
                    }
                    value = self.except(env, st, &value, &path, u)?;
                }
                Ok(value)
            }
            Expr::ExceptAt if !self.core.opts.tlc_except_at => {
                let slot = ir
                    .lexical_at(e)
                    .and_then(|reference| env.slot(reference))
                    .ok_or(Fail::Unsupported {
                        expr: e,
                        what: "unavailable lexical EXCEPT @ binding",
                    })?;
                self.force(env, st, &slot, e)
            }
            Expr::ExceptAt => env.dynamic.at.clone().ok_or(Fail::Unsupported {
                expr: e,
                what: "@ outside EXCEPT",
            }),
            Expr::Let { defs, body } => {
                for &d in defs {
                    let def = ir.def(d);
                    if let DefScope::LetValue { slot, pass, .. } = def.scope {
                        let s = match pass {
                            Pass::Strict => abs_slot(self.eval_in(env, st, def.body)?),
                            Pass::Lazy | Pass::Direct => ASlot::Thunk(Arc::new(AThunk {
                                expr: def.body,
                                env: env.clone(),
                                st: st.clone(),
                                value: OnceLock::new(),
                            })),
                        };
                        env.bind(slot.index(), s);
                    }
                }
                self.eval_in(env, st, *body)
            }
            Expr::Subst { bindings, body } => {
                let mut inner = Self::bind_subst(env, st, bindings, e)?;
                self.eval_in(&mut inner, st, *body)
            }
            Expr::SubstRef { decl, primed } => {
                // `Tool.evalAppl`'s lookup, with `cutoff = isPrimed(control)`
                // (`Core::eval_subst_ref`).
                let d = ir.decl(*decl);
                let cutoff = d.variable
                    && (st.control & control::PRIMED != 0
                        || (*primed && st.control & control::ENABLED != 0));
                let found = env.dynamic.lookup(*decl, cutoff);
                if found.is_none() && cutoff && d.var.is_none() {
                    // TLC reads the state by the variable's name.
                    let var = self.core.root_var_named(&d.name).ok_or(Fail::Unsupported {
                        expr: e,
                        what: "a variable of an instantiated module with no root variable of its name",
                    })?;
                    return Self::read_var(st, var, *primed, e);
                }
                if let Some(s) = found {
                    if *primed {
                        return self.force(env, &prime(st), &s, e);
                    }
                    return self.force(env, st, &s, e);
                }
                match d.var {
                    Some(var) => Self::read_var(st, var.index(), *primed, e),
                    None => Err(Fail::Unsupported {
                        expr: e,
                        what: "a substituted constant",
                    }),
                }
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.eval_in(env, st, *body),
            Expr::Prime(a) => {
                let st1 = prime(st);
                self.eval_in(env, &st1, *a)
            }
            Expr::Unchanged(a) => {
                let x = self.eval_in(env, st, *a)?;
                let y = self.eval_in(env, &prime(st), *a)?;
                match self.equal(&x, &y)? {
                    Some(b) => Ok(Abs::Known(Value::Bool(b))),
                    None => Err(Fail::Undecided {
                        expr: e,
                        what: "UNCHANGED",
                    }),
                }
            }
            Expr::Enabled(a) => {
                let Some(s0) = st.s0.clone() else {
                    return Err(Fail::Unsupported {
                        expr: e,
                        what: "ENABLED without a state",
                    });
                };
                self.admit_enabled(env, e)?;
                let mut env1 = env.clone();
                env1.dynamic.branch();
                let n = ir.vars().len();
                Ok(Abs::Known(Value::Bool(self.en(
                    *a,
                    &None,
                    &env1,
                    &s0,
                    vec![None; n],
                )?)))
            }
            Expr::StepAngle { action, sub } => {
                let s0 = st.s0.clone().ok_or(Fail::Unsupported {
                    expr: e,
                    what: "an action without a state",
                })?;
                let Some(s1) = st.s1.clone() else {
                    return Err(Fail::Unsupported {
                        expr: e,
                        what: "an action without a successor",
                    });
                };
                let _ = s0;
                if !self.decide(env, st, *action, "an action")? {
                    return Ok(Abs::Known(Value::FALSE));
                }
                let x = self.eval_in(env, st, *sub)?;
                let y = self.eval_in(env, &prime(st), *sub)?;
                let _ = s1;
                match self.equal_state(&x, &y)? {
                    Some(same) => Ok(Abs::Known(Value::Bool(!same))),
                    None => Err(Fail::Undecided {
                        expr: e,
                        what: "a step's subscript",
                    }),
                }
            }
            Expr::StepBox { action, sub } => {
                if self.decide(env, st, *action, "an action")? {
                    return Ok(Abs::Known(Value::TRUE));
                }
                let x = self.eval_in(env, st, *sub)?;
                let y = self.eval_in(env, &prime(st), *sub)?;
                match self.equal_state(&x, &y)? {
                    Some(same) => Ok(Abs::Known(Value::Bool(same))),
                    None => Err(Fail::Undecided {
                        expr: e,
                        what: "a step's subscript",
                    }),
                }
            }
            _ => Err(Fail::Unsupported {
                expr: e,
                what: "this construct",
            }),
        }
    }

    /// `env` with an `INSTANCE`'s substitutions, each a lazy value over `env`.
    fn bind_subst(env: &AEnv, st: &ASt, bindings: &[SubstBinding], e: ExprId) -> R<AEnv> {
        let mut inner = env.clone();
        for b in bindings {
            let s = match &b.value {
                Arg::Expr { expr, .. } => ASlot::Thunk(Arc::new(AThunk {
                    expr: *expr,
                    env: env.clone(),
                    st: st.clone(),
                    value: OnceLock::new(),
                })),
                Arg::Op {
                    op: OpRef::Def(d), ..
                } => ASlot::Op {
                    def: *d,
                    parent: None,
                    dynamic: env.dynamic.clone(),
                },
                Arg::Op { .. } => {
                    return Err(Fail::Unsupported {
                        expr: e,
                        what: "an operator substitution",
                    });
                }
            };
            inner.dynamic.subst.push((b.decl, s));
        }
        Ok(inner)
    }

    /// The value of variable `var`, primed or not, in `st`.
    fn read_var(st: &ASt, var: usize, primed: bool, e: ExprId) -> R<Abs> {
        let s = if primed || st.primed {
            if primed && st.primed {
                return Err(Fail::Unsupported {
                    expr: e,
                    what: "a doubly primed variable",
                });
            }
            if st.primed {
                st.s0.as_ref()
            } else {
                st.s1.as_ref()
            }
        } else {
            st.s0.as_ref()
        };
        match s.and_then(|s| s.get(var).cloned()).flatten() {
            Some(v) => Ok(v),
            None => Err(Fail::Unsupported {
                expr: e,
                what: "a variable without a value",
            }),
        }
    }

    /// The value a quantifier's bound variables currently hold, as one value
    /// (a tuple for several).
    fn bound_value(env: &AEnv, bounds: &[Bound]) -> R<Value> {
        let mut vals = Vec::new();
        for b in bounds {
            let mut group = Vec::new();
            for v in &*b.vars {
                match env.frame.slots.get(v.index()) {
                    Some(ASlot::Sv(Sv::Val(x))) => group.push(x.clone()),
                    _ => return Err(Fail::Eval(EvalError::bug("unbound quantifier variable"))),
                }
            }
            if b.tuple {
                vals.push(Value::tuple(group));
            } else {
                vals.extend(group);
            }
        }
        Ok(if vals.len() == 1 {
            vals.pop().unwrap_or(Value::FALSE)
        } else {
            Value::tuple(vals)
        })
    }

    /// Calls `body` with each binding of `bounds`, stopping when it returns
    /// `false`. Every domain must be known.
    fn for_each_binding(
        &self,
        env: &mut AEnv,
        st: &ASt,
        bounds: &[Bound],
        e: ExprId,
        body: &mut dyn FnMut(&Self, &mut AEnv) -> R<bool>,
    ) -> R<bool> {
        let Some((b, rest)) = bounds.split_first() else {
            return body(self, env);
        };
        let Some(d) = b.domain else {
            return Err(Fail::Unsupported {
                expr: e,
                what: "an unbounded quantifier",
            });
        };
        let domain = self.known(env, st, d, "a quantifier's domain")?;
        if !b.tuple && b.vars.len() > 1 {
            // `x, y \in S`: each variable ranges over S independently.
            return self.for_each_independent(env, st, b, rest, &domain, e, body);
        }
        for x in self.elements(&domain, e)?.iter() {
            if b.tuple {
                let Some(parts) = x.as_fcn().and_then(dive_value::Fcn::as_tuple) else {
                    return Err(Fail::Eval(EvalError::general(
                        "a tuple pattern over a non-tuple",
                    )));
                };
                if parts.len() != b.vars.len() {
                    return Err(Fail::Eval(EvalError::general(
                        "a tuple pattern of another length",
                    )));
                }
                for (v, p) in b.vars.iter().zip(parts) {
                    env.bind(v.index(), ASlot::Sv(Sv::Val(p.clone())));
                }
                if !self.for_each_binding(env, st, rest, e, body)? {
                    return Ok(false);
                }
            } else {
                for v in &*b.vars {
                    env.bind(v.index(), ASlot::Sv(Sv::Val(x.clone())));
                }
                if !self.for_each_binding(env, st, rest, e, body)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    #[allow(clippy::too_many_arguments, reason = "the recursion's state")]
    fn for_each_independent(
        &self,
        env: &mut AEnv,
        st: &ASt,
        b: &Bound,
        rest: &[Bound],
        domain: &Value,
        e: ExprId,
        body: &mut dyn FnMut(&Self, &mut AEnv) -> R<bool>,
    ) -> R<bool> {
        let elems = self.elements(domain, e)?;
        let k = b.vars.len();
        let mut idx = vec![0usize; k];
        if elems.is_empty() {
            return Ok(true);
        }
        loop {
            for (v, i) in b.vars.iter().zip(&idx) {
                env.bind(v.index(), ASlot::Sv(Sv::Val(elems[*i].clone())));
            }
            if !self.for_each_binding(env, st, rest, e, body)? {
                return Ok(false);
            }
            let mut j = k;
            loop {
                if j == 0 {
                    return Ok(true);
                }
                j -= 1;
                idx[j] += 1;
                if idx[j] < elems.len() {
                    break;
                }
                idx[j] = 0;
            }
        }
    }

    fn force(&self, env: &mut AEnv, st: &ASt, slot: &ASlot, e: ExprId) -> R<Abs> {
        match slot {
            ASlot::Sv(Sv::Val(v)) => Ok(Abs::Known(v.clone())),
            ASlot::Sv(sv) => {
                // A concrete binding (a thunk or an operator): evaluate it
                // concretely; it closes over known data only.
                let sv = sv.clone();
                let mut cenv = Self::concrete_env(env);
                let cst = Self::concrete_st(st);
                let (r, missing) = watched(|| {
                    self.core
                        .force(&mut cenv, &sv, &cst, e)
                        .and_then(|ev| self.core.embed(ev))
                });
                if missing {
                    if let Sv::Thunk(t) = &sv {
                        // A lazy value of the scope evaluation started in,
                        // which reads hidden data: its expression, in its
                        // own context.
                        return self.eval_in(&mut AEnv::from_env(&t.env), st, t.expr);
                    }
                    return Err(Fail::Unsupported {
                        expr: e,
                        what: "a definition evaluated outside this module",
                    });
                }
                Ok(Abs::Known(r?))
            }
            ASlot::Abs(a) => Ok(a.clone()),
            // A lazy value is evaluated in the states it is read in; the
            // cache holds its value in the states it was made in.
            ASlot::Thunk(t) if st.same(&t.st) => t
                .value
                .get_or_init(|| self.eval_in(&mut t.env.clone(), &t.st, t.expr))
                .clone(),
            ASlot::Thunk(t) => self.eval_in(&mut t.env.clone(), st, t.expr),
            ASlot::Op {
                def,
                parent,
                dynamic,
            } => {
                let mut callee = AEnv {
                    frame: Arc::new(AFrame {
                        def: *def,
                        depth: self.core.ir.def(*def).depth,
                        slots: vec![ASlot::Unset; self.core.ir.def(*def).frame.len()],
                        parent: parent.clone(),
                    }),
                    dynamic: dynamic.clone(),
                };
                self.eval_in(&mut callee, st, self.core.ir.def(*def).body)
            }
            ASlot::Rec(_) => Err(Fail::Unsupported {
                expr: e,
                what: "a recursive function used as a value",
            }),
            ASlot::Unset => Err(Fail::Unsupported {
                expr: e,
                what: "an unbound name",
            }),
        }
    }

    fn rec_apply(&self, rec: &Arc<ARec>, key: &Value) -> R<Abs> {
        self.charge(rec.body)?;
        if let Some(v) = rec.memo.lock().ok().and_then(|m| m.get(key).cloned()) {
            return Ok(v);
        }
        if !rec.domain.contains(key) {
            return Err(Fail::Eval(EvalError::general(
                "a recursive function applied outside its domain",
            )));
        }
        let mut env = rec.env.clone();
        env.bind(rec.name.index(), ASlot::Rec(rec.clone()));
        let Some(b) = rec.bounds.first() else {
            return Err(Fail::Eval(EvalError::bug(
                "a recursive function with no bound",
            )));
        };
        for v in &*b.vars {
            env.bind(v.index(), ASlot::Sv(Sv::Val(key.clone())));
        }
        let v = self.eval_in(&mut env, &rec.st, rec.body)?;
        if let Ok(mut m) = rec.memo.lock() {
            m.insert(key.clone(), v.clone());
        }
        Ok(v)
    }

    /// Calls the definition `d` with `args`.
    fn call(
        &self,
        caller: &mut AEnv,
        st: &ASt,
        d: dive_ir::DefId,
        parent: Option<Arc<AFrame>>,
        args: &[Arg],
        e: ExprId,
    ) -> R<Abs> {
        let def = self.core.ir.def(d);
        if def.std.is_some() {
            return Err(Fail::Unsupported {
                expr: e,
                what: "an overridden operator",
            });
        }
        let callee = self.callee_env(caller, st, d, parent, args, e)?;
        let mut callee = callee;
        // The concrete evaluator's nesting limit: recursion over hidden data
        // that never decides its base case is a resource limit, not a stack
        // overflow.
        let _depth = self.core.enter(e).map_err(Fail::Eval)?;
        self.eval_in(&mut callee, st, def.body)
    }

    fn callee_env(
        &self,
        caller: &mut AEnv,
        st: &ASt,
        d: dive_ir::DefId,
        parent: Option<Arc<AFrame>>,
        args: &[Arg],
        e: ExprId,
    ) -> R<AEnv> {
        let def = self.core.ir.def(d);
        if args.len() != def.params.len() {
            return Err(Fail::Eval(EvalError::bug("arity mismatch")));
        }
        let parent = match def.scope {
            DefScope::Local { .. } | DefScope::Inline { .. } => match parent {
                Some(p) => Some(p),
                None => Some(
                    caller
                        .frame_at_depth(def.depth.saturating_sub(1))
                        .cloned()
                        .ok_or(Fail::Unsupported {
                            expr: e,
                            what: "an operator without its frame",
                        })?,
                ),
            },
            _ => None,
        };
        let mut callee = AEnv {
            frame: Arc::new(AFrame {
                def: d,
                depth: def.depth,
                slots: vec![ASlot::Unset; def.frame.len()],
                parent,
            }),
            dynamic: caller.dynamic.clone(),
        };
        for (i, a) in args.iter().enumerate() {
            let s = self.arg_slot(caller, st, a, e)?;
            callee.bind(i, s);
        }
        Ok(callee)
    }

    fn arg_slot(&self, caller: &mut AEnv, st: &ASt, a: &Arg, e: ExprId) -> R<ASlot> {
        Ok(match a {
            Arg::Expr { expr, pass } => match pass {
                Pass::Lazy => ASlot::Thunk(Arc::new(AThunk {
                    expr: *expr,
                    env: caller.clone(),
                    st: st.clone(),
                    value: OnceLock::new(),
                })),
                Pass::Strict | Pass::Direct => abs_slot(self.eval_in(caller, st, *expr)?),
            },
            Arg::Op { op, .. } => self.op_slot(caller, op, e)?,
        })
    }

    fn op_slot(&self, caller: &AEnv, op: &OpRef, e: ExprId) -> R<ASlot> {
        match op {
            OpRef::Def(d) => {
                let def = self.core.ir.def(*d);
                let parent = match def.scope {
                    DefScope::Local { .. } | DefScope::Inline { .. } => {
                        caller.frame_at_depth(def.depth.saturating_sub(1)).cloned()
                    }
                    _ => None,
                };
                Ok(ASlot::Op {
                    def: *d,
                    parent,
                    dynamic: caller.dynamic.clone(),
                })
            }
            OpRef::Param(lr) => Ok(caller.slot(*lr).unwrap_or(ASlot::Unset)),
            OpRef::Std(s) => Ok(ASlot::Sv(Sv::op(OpVal::Std(*s)))),
            OpRef::Builtin(b) => Ok(ASlot::Sv(Sv::op(OpVal::Builtin(*b)))),
            _ => Err(Fail::Unsupported {
                expr: e,
                what: "an operator argument",
            }),
        }
    }

    fn apply(&self, env: &mut AEnv, st: &ASt, callee: &OpRef, args: &[Arg], e: ExprId) -> R<Abs> {
        match callee {
            OpRef::Def(d) => {
                let d = self.core.redirect(*d);
                let def = self.core.ir.def(d);
                if let Some(s) = def.std {
                    return self.std(env, st, s, args, e);
                }
                self.call(env, st, d, None, args, e)
            }
            OpRef::Param(lr) => {
                let slot = env.slot(*lr).unwrap_or(ASlot::Unset);
                self.apply_slot(env, st, &slot, args, e)
            }
            OpRef::Std(s) => self.std(env, st, *s, args, e),
            OpRef::Builtin(b) => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    let Arg::Expr { expr, .. } = a else {
                        return Err(Fail::Unsupported {
                            expr: e,
                            what: "an operator argument to a built-in",
                        });
                    };
                    vals.push(self.eval_in(env, st, *expr)?);
                }
                self.builtin(*b, &vals, e)
            }
            _ => Err(Fail::Unsupported {
                expr: e,
                what: "this operator",
            }),
        }
    }

    fn apply_slot(
        &self,
        env: &mut AEnv,
        st: &ASt,
        slot: &ASlot,
        args: &[Arg],
        e: ExprId,
    ) -> R<Abs> {
        match slot {
            ASlot::Op {
                def,
                parent,
                dynamic,
            } => {
                let mut caller = env.clone();
                let saved = std::mem::replace(&mut caller.dynamic, dynamic.clone());
                let r = self.call(&mut caller, st, *def, parent.clone(), args, e);
                caller.dynamic = saved;
                r
            }
            ASlot::Sv(Sv::Op(op)) => match &**op {
                OpVal::Std(s) => self.std(env, st, *s, args, e),
                OpVal::Builtin(b) => self.apply(env, st, &OpRef::Builtin(*b), args, e),
                OpVal::Def {
                    def,
                    parent,
                    dynamic,
                } => {
                    let slot = ASlot::Op {
                        def: *def,
                        parent: parent.as_ref().map(aframe),
                        dynamic: ADyn {
                            base: dynamic.clone().unwrap_or_else(|| env.dynamic.base.clone()),
                            subst: Vec::new(),
                            at: None,
                            cut: None,
                        },
                    };
                    self.apply_slot(env, st, &slot, args, e)
                }
                _ => Err(Fail::Unsupported {
                    expr: e,
                    what: "a concrete operator argument",
                }),
            },
            _ => Err(Fail::Unsupported {
                expr: e,
                what: "an operator parameter",
            }),
        }
    }

    /// Applies an operator argument to abstract values (a `SelectSeq`
    /// predicate).
    fn apply_op_abs(
        &self,
        env: &AEnv,
        st: &ASt,
        slot: &ASlot,
        vals: Vec<Abs>,
        e: ExprId,
    ) -> R<Abs> {
        let ASlot::Op {
            def,
            parent,
            dynamic,
        } = slot
        else {
            return Err(Fail::Unsupported {
                expr: e,
                what: "an operator argument",
            });
        };
        let d = self.core.ir.def(*def);
        let parent = match d.scope {
            DefScope::Local { .. } | DefScope::Inline { .. } => parent.clone(),
            _ => None,
        };
        let mut callee = AEnv {
            frame: Arc::new(AFrame {
                def: *def,
                depth: d.depth,
                slots: vec![ASlot::Unset; d.frame.len()],
                parent,
            }),
            dynamic: dynamic.clone(),
        };
        let _ = env;
        for (i, v) in vals.into_iter().enumerate() {
            callee.bind(i, abs_slot(v));
        }
        self.eval_in(&mut callee, st, d.body)
    }

    /// A Java-overridden operator: the sequence operators over hidden data.
    #[allow(clippy::too_many_lines, reason = "one arm per sequence operator")]
    fn std(&self, env: &mut AEnv, st: &ASt, s: StdOp, args: &[Arg], e: ExprId) -> R<Abs> {
        let ctx = self.core.ctx;
        let mut vals = Vec::with_capacity(args.len());
        let mut ops = Vec::new();
        for a in args {
            match a {
                Arg::Expr { expr, .. } => vals.push(self.eval_in(env, st, *expr)?),
                Arg::Op { op, .. } => ops.push(self.op_slot(env, op, e)?),
            }
        }
        self.shift_external(s, e)?;
        if ops.is_empty() && vals.iter().all(Abs::is_known) {
            let known: Vec<Value> = vals
                .into_iter()
                .filter_map(|v| v.known().cloned())
                .collect();
            let mut cenv = Self::concrete_env(env);
            let cst = Self::concrete_st(st);
            let (r, missing) = watched(|| {
                self.core
                    .apply_op_values(&mut cenv, &cst, &OpVal::Std(s), &known, e)
            });
            // An operator that reads data the VIEW drops may fail in a
            // state the class stands for: not computed.
            if missing {
                return Err(partial(e));
            }
            return Ok(Abs::Known(r?));
        }
        if ops.is_empty()
            && let Some(r) = self.shift_std(env, st, s, &vals, e)?
        {
            return Ok(r);
        }
        let opaque = || std_term(s, &vals, e);
        let seq = |v: &Abs| -> Option<Vec<Abs>> {
            let p = v.entries()?;
            if p.shape != Shape::Tuple && !p.entries.is_empty() {
                return None;
            }
            Some(p.entries.into_iter().map(|(_, v)| v).collect())
        };
        let rebuild = |items: Vec<Abs>| -> R<Abs> {
            let entries = items
                .into_iter()
                .enumerate()
                .map(|(i, v)| (index_key(i), v))
                .collect();
            Ok(close(Shape::Tuple, entries, ctx)?)
        };
        let int = |v: &Abs| v.known().and_then(Value::as_int).and_then(|i| i.to_i64());
        match (s, vals.as_slice()) {
            (StdOp::SequencesLen, [a]) => match seq(a) {
                Some(items) => Ok(Abs::Known(Value::Int(
                    i64::try_from(items.len()).map_err(|_| EvalError::bug("length"))?,
                ))),
                None => opaque(),
            },
            (StdOp::SequencesAppend, [a, x]) => match seq(a) {
                Some(mut items) => {
                    items.push(x.clone());
                    rebuild(items)
                }
                None => opaque(),
            },
            (StdOp::SequencesConcat, [a, b]) => match (seq(a), seq(b)) {
                (Some(mut x), Some(y)) => {
                    x.extend(y);
                    rebuild(x)
                }
                _ => opaque(),
            },
            (StdOp::SequencesHead, [a]) => match seq(a) {
                Some(items) if !items.is_empty() => Ok(items[0].clone()),
                Some(_) => Err(Fail::Eval(EvalError::general(
                    "Attempted to apply Head to the empty sequence.",
                ))),
                None => opaque(),
            },
            (StdOp::SequencesTail, [a]) => match seq(a) {
                Some(items) if !items.is_empty() => rebuild(items[1..].to_vec()),
                Some(_) => Err(Fail::Eval(EvalError::general(
                    "Attempted to apply Tail to the empty sequence.",
                ))),
                None => opaque(),
            },
            (StdOp::SequencesSubSeq, [a, m, n]) => match (seq(a), int(m), int(n)) {
                (Some(items), Some(m), Some(n)) => {
                    if m > n {
                        return rebuild(Vec::new());
                    }
                    let len = i64::try_from(items.len()).unwrap_or(i64::MAX);
                    if m < 1 || n > len {
                        return Err(Fail::Eval(EvalError::general(
                            "SubSeq indices out of range",
                        )));
                    }
                    let (m, n) = (
                        usize::try_from(m - 1).unwrap_or(0),
                        usize::try_from(n).unwrap_or(0),
                    );
                    rebuild(items[m..n].to_vec())
                }
                (Some(_), _, _) => Err(Fail::Undecided {
                    expr: e,
                    what: "SubSeq's bounds",
                }),
                _ => opaque(),
            },
            (StdOp::SequencesSelectSeq, [a]) => {
                // The test runs, and may fail, on each element of a
                // hidden sequence: not computed.
                let Some(items) = seq(a) else {
                    return Err(partial(e));
                };
                let Some(test) = ops.first() else {
                    return Err(Fail::Unsupported {
                        expr: e,
                        what: "SelectSeq without a test",
                    });
                };
                let mut kept = Vec::new();
                for item in items {
                    match self.apply_op_abs(env, st, test, vec![item.clone()], e)? {
                        Abs::Known(Value::Bool(true)) => kept.push(item),
                        Abs::Known(Value::Bool(false)) => {}
                        _ => {
                            return Err(Fail::Undecided {
                                expr: e,
                                what: "SelectSeq's test",
                            });
                        }
                    }
                }
                rebuild(kept)
            }
            _ if ops.is_empty() => opaque(),
            _ => Err(Fail::Unsupported {
                expr: e,
                what: "an overridden operator over data the VIEW drops",
            }),
        }
    }

    /// A built-in operator applied to abstract operands.
    fn builtin(&self, op: BuiltinOp, vals: &[Abs], e: ExprId) -> R<Abs> {
        match (op, vals) {
            (BuiltinOp::Eq | BuiltinOp::Neq, [a, b]) => match self.equal(a, b)? {
                Some(eq) => Ok(Abs::Known(Value::Bool(eq == (op == BuiltinOp::Eq)))),
                None => builtin_term(op, vals, e, self.tlc_comparisons()),
            },
            (BuiltinOp::In | BuiltinOp::NotIn, [Abs::Known(x), Abs::Known(set)]) => {
                let m = self.core.member(x, set)?;
                Ok(Abs::Known(Value::Bool(m == (op == BuiltinOp::In))))
            }
            (
                BuiltinOp::Cup | BuiltinOp::Cap | BuiltinOp::SetMinus,
                [Abs::Known(a), Abs::Known(b)],
            ) => Ok(Abs::Known(self.core.set_op(op, a.clone(), b.clone())?)),
            // A shifted session decides membership structurally
            // (`shift::member`) and never enumerates the set.
            (BuiltinOp::In | BuiltinOp::NotIn, [x, Abs::Known(set)]) if self.shift.is_some() => {
                match self.shift_member(x, set, e)? {
                    Some(m) => Ok(Abs::Known(Value::Bool(m == (op == BuiltinOp::In)))),
                    None => builtin_term(op, vals, e, self.tlc_comparisons()),
                }
            }
            (BuiltinOp::In | BuiltinOp::NotIn, [x, Abs::Known(Value::Set(s))]) => {
                // Only an enumerated set is compared element by element: a
                // lazy one (a function set, `SUBSET`, a record set) would be
                // enumerated first, which can be far larger than any answer
                // it could give for a value with hidden parts.
                if s.stored_elements().is_none() && !s.has_cached_elements() {
                    return builtin_term(op, vals, e, self.tlc_comparisons());
                }
                let mut any = false;
                for y in s.elements(self.core.ctx).map_err(EvalError::from)?.iter() {
                    match self.equal(x, &Abs::Known(y.clone()))? {
                        Some(true) => {
                            any = true;
                            break;
                        }
                        Some(false) => {}
                        None => return builtin_term(op, vals, e, self.tlc_comparisons()),
                    }
                }
                Ok(Abs::Known(Value::Bool(any == (op == BuiltinOp::In))))
            }
            (BuiltinOp::Domain, [f]) => match f.entries() {
                Some(p) => Ok(Abs::Known(
                    Value::set(
                        p.entries.into_iter().map(|(k, _)| k).collect(),
                        self.core.ctx,
                    )
                    .map_err(EvalError::from)?,
                )),
                None => builtin_term(op, vals, e, self.tlc_comparisons()),
            },
            _ if vals.iter().all(Abs::is_known) => {
                // A shifted session computes a set operator whose operands
                // it evaluated itself, as the concrete evaluator would.
                if self.shift.is_some() {
                    let known: Vec<Value> =
                        vals.iter().filter_map(|v| v.known().cloned()).collect();
                    if let Some(r) = self.core.builtin_on_values(op, &known, e) {
                        return Ok(Abs::Known(r?));
                    }
                }
                Err(Fail::Unsupported {
                    expr: e,
                    what: "a built-in operator over values computed from hidden data",
                })
            }
            _ => builtin_term(op, vals, e, self.tlc_comparisons()),
        }
    }

    /// [`Self::equal`] for a temporal subscript read in two states: two
    /// known values compare by stored identity ([`crate::Evaluator::same_state_values`]).
    ///
    /// # Errors
    /// An evaluation error comparing two known parts.
    pub fn equal_state(&self, a: &Abs, b: &Abs) -> R<Option<bool>> {
        if let (Abs::Known(x), Abs::Known(y)) = (a, b) {
            return Ok(Some(self.core.same_state(x, y)?));
        }
        self.equal(a, b)
    }

    /// Equality: `Some` when it holds or fails for every value of the hidden
    /// parts, `None` otherwise.
    ///
    /// # Errors
    /// An evaluation error comparing two known parts.
    pub fn equal(&self, a: &Abs, b: &Abs) -> R<Option<bool>> {
        if let (Abs::Hidden(s), Abs::Hidden(t)) = (a, b)
            && let Some(eq) = self.shift_equal(s, t)?
        {
            return Ok(Some(eq));
        }
        match (a, b) {
            (Abs::Known(x), Abs::Known(y)) => Ok(Some(self.core.equals(x, y)?)),
            _ if self.same(a, b)? => Ok(Some(true)),
            (Abs::Hidden(_), _) | (_, Abs::Hidden(_)) => Ok(None),
            _ => {
                let (Some(p), Some(q)) = (a.entries(), b.entries()) else {
                    return Ok(None);
                };
                // TLC's comparison refuses values of different shapes, and
                // Core's TLC-profile comparison refuses them in any component,
                // before lengths, keys or the other components decide. So
                // under TLC comparisons a component pair that may be of
                // different shapes in some state of the class keeps the whole
                // comparison undecided; only then may the walk below decide.
                if self.tlc_comparisons() && self.tlc_may_refuse(a, b)? {
                    return Ok(None);
                }
                if p.entries.len() != q.entries.len() {
                    return Ok(Some(false));
                }
                let mut unknown = false;
                for (k, v) in &p.entries {
                    let Some(w) = entry(&q, k) else {
                        // Under TLA+ comparisons a key written differently
                        // may still be one of `q`'s, as `"a"` may be `1`
                        // (ADR 0172): the domains differ only when the key
                        // is unequal to each of them.
                        if !self.tlc_comparisons()
                            && !q
                                .entries
                                .iter()
                                .all(|(j, _)| matches!(self.core.equals(k, j), Ok(false)))
                        {
                            return Ok(None);
                        }
                        return Ok(Some(false));
                    };
                    match self.equal(v, w)? {
                        Some(false) => return Ok(Some(false)),
                        Some(true) => {}
                        None => unknown = true,
                    }
                }
                Ok(if unknown { None } else { Some(true) })
            }
        }
    }

    /// Whether TLC's comparison of `v` with `w` may refuse in some state of
    /// the class, as Core's TLC-profile comparison does when any component
    /// pair differs in shape: unless they are computed alike, both known (an
    /// error comparing them is returned), Booleans, integers or strings of
    /// one kind, or functions of one shape whose pairs at the keys both have
    /// are, recursively. A hidden part whose kind differs across the class's
    /// states has no kind, so it may refuse.
    fn tlc_may_refuse(&self, v: &Abs, w: &Abs) -> R<bool> {
        if let (Abs::Known(x), Abs::Known(y)) = (v, w) {
            self.core.equals(x, y)?;
            return Ok(false);
        }
        if self.same(v, w)? {
            return Ok(false);
        }
        if let (Some(p), Some(q)) = (v.entries(), w.entries()) {
            if p.shape != q.shape {
                return Ok(true);
            }
            for (k, x) in &p.entries {
                if let Some(y) = entry(&q, k)
                    && self.tlc_may_refuse(x, y)?
                {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        let k = v.kind();
        Ok(!(k == w.kind() && matches!(k, Some(Kind::Bool | Kind::Int | Kind::Str))))
    }

    /// Whether `a` and `b` are computed alike: the same known values and the
    /// same terms, so equal for every value of the hidden data.
    fn same(&self, a: &Abs, b: &Abs) -> R<bool> {
        match (a, b) {
            (Abs::Known(x), Abs::Known(y)) => Ok(self.core.equals(x, y)?),
            (Abs::Hidden(s), Abs::Hidden(t)) => self.same_term(s, t),
            (Abs::Fcn(p), Abs::Fcn(q)) => {
                if p.entries.len() != q.entries.len() {
                    return Ok(false);
                }
                for ((j, v), (k, w)) in p.entries.iter().zip(&q.entries) {
                    if j != k || !self.same(v, w)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn same_term(&self, s: &Term, t: &Term) -> R<bool> {
        if Arc::ptr_eq(&s.0, &t.0) {
            return Ok(true);
        }
        match (&*s.0, &*t.0) {
            (
                Node::Leaf {
                    mask, var, path, ..
                },
                Node::Leaf {
                    mask: m,
                    var: v,
                    path: p,
                    ..
                },
            ) => Ok(mask == m && var == v && path == p),
            (Node::Op { op, args }, Node::Op { op: o, args: a }) => {
                if op != o || args.len() != a.len() {
                    return Ok(false);
                }
                for (x, y) in args.iter().zip(a) {
                    if !self.same(x, y)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Node::Fresh(i), Node::Fresh(j)) => Ok(i == j),
            (Node::Shifted { mask, suffix }, Node::Shifted { mask: m, suffix: x }) => {
                Ok(mask == m && self.core.equals(suffix, x)?)
            }
            (
                Node::Lin { mask, c, k },
                Node::Lin {
                    mask: m,
                    c: d,
                    k: l,
                },
            ) => Ok(mask == m && c == d && k == l),
            _ => Ok(false),
        }
    }

    /// `f[a]` for abstract `f` and `a`.
    fn apply_value(&self, f: &Abs, a: &Abs, e: ExprId) -> R<Abs> {
        if let Some(v) = self.shift_apply(f, a, e)? {
            return Ok(v);
        }
        // An argument or a function the VIEW drops may be outside the
        // domain in some state of the class.
        let Abs::Known(key) = a else {
            return Err(partial(e));
        };
        match f {
            Abs::Known(Value::Fcn(fcn)) => Ok(Abs::Known(self.core.apply_fcn(fcn, key)?)),
            Abs::Known(_) => Err(Fail::Unsupported {
                expr: e,
                what: "application of a non-function",
            }),
            Abs::Hidden(_) => Err(partial(e)),
            Abs::Fcn(p) => p
                .entries
                .iter()
                .find(|(k, _)| k == key)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| {
                    Fail::Eval(EvalError::general(
                        "Attempted to apply a function to an argument not in its domain.",
                    ))
                }),
        }
    }

    /// `[value EXCEPT !path = new]`, with `@` the value at `path`.
    fn except(
        &self,
        env: &mut AEnv,
        st: &ASt,
        value: &Abs,
        path: &[Value],
        update: &dive_ir::ExceptUpdate,
    ) -> R<Abs> {
        let Some((first, rest)) = path.split_first() else {
            return self.except_rhs(env, st, value.clone(), update);
        };
        let Some(mut p) = value.entries() else {
            // A hidden function: the update of its value at `path`.
            let at = path.iter().fold(value.clone(), |f, k| {
                Term::op(TermOp::Apply, vec![f, Abs::Known(k.clone())])
            });
            let v = self.except_rhs(env, st, at, update)?;
            return Ok(Term::op(
                TermOp::Except,
                vec![value.clone(), Abs::Known(Value::tuple(path.to_vec())), v],
            ));
        };
        let mut found = false;
        for (k, v) in &mut p.entries {
            if k == first {
                *v = self.except(env, st, v, rest, update)?;
                found = true;
            }
        }
        if !found {
            // TLC leaves a function unchanged at an argument outside its domain.
            return Ok(value.clone());
        }
        Ok(close(p.shape, p.entries, self.core.ctx)?)
    }

    fn except_rhs(&self, env: &AEnv, st: &ASt, at: Abs, update: &dive_ir::ExceptUpdate) -> R<Abs> {
        let mut inner = env.clone();
        if self.core.opts.tlc_except_at {
            inner.dynamic.at = Some(at);
        } else if let Some(slot) = update.at_slot {
            inner.bind(slot.index(), abs_slot(at));
        }
        self.eval_in(&mut inner, st, update.value)
    }

    // ---------------------------------------------------------------------
    // Actions
    // ---------------------------------------------------------------------

    /// The branches of the action `e` from `s0`, extending `s1`.
    #[allow(clippy::too_many_lines, reason = "one arm per action construct")]
    fn act(&self, env: &mut AEnv, s0: &Masked, s1: Branch, e: ExprId) -> R<Vec<Branch>> {
        self.charge(e)?;
        let ir = self.core.ir.clone();
        let st = ASt::new(Some(s0.clone()), Some(s1.clone().into()), control::CLEAR);
        match &ir.node(e).expr {
            Expr::Junction { kind, items, .. } => match kind {
                JunctionKind::And => {
                    let mut branches = vec![s1];
                    for item in items {
                        let mut next = Vec::new();
                        for b in branches {
                            next.extend(self.act(env, s0, b, *item)?);
                        }
                        branches = next;
                        if branches.is_empty() {
                            break;
                        }
                    }
                    Ok(branches)
                }
                JunctionKind::Or => {
                    let mut out = Vec::new();
                    for item in items {
                        out.extend(self.act(env, s0, s1.clone(), *item)?);
                    }
                    Ok(out)
                }
            },
            Expr::Builtin {
                op: BuiltinOp::Eq,
                args,
            } if args.len() == 2 => {
                if let Some(var) = self.unassigned_prime(env, &s1, args[0]) {
                    let v = self.eval_in(env, &st, args[1])?;
                    let mut b = s1;
                    b[var] = Some(v);
                    return Ok(vec![b]);
                }
                self.guard(env, &st, s1, e)
            }
            Expr::Builtin {
                op: BuiltinOp::In,
                args,
            } if args.len() == 2 => {
                if let Some(var) = self.unassigned_prime(env, &s1, args[0]) {
                    let set = self.known(env, &st, args[1], "the set a variable is drawn from")?;
                    let mut out = Vec::new();
                    for x in self.elements(&set, e)?.iter() {
                        let mut b = s1.clone();
                        b[var] = Some(Abs::Known(x.clone()));
                        out.push(b);
                    }
                    return Ok(out);
                }
                self.guard(env, &st, s1, e)
            }
            Expr::Unchanged(a) => self.unchanged(env, s0, s1, *a, e),
            Expr::Quant {
                kind: QuantKind::Exists,
                bounds,
                body,
            } => {
                let mut out = Vec::new();
                let body = *body;
                self.for_each_binding(env, &st, bounds, e, &mut |this, env| {
                    out.extend(this.act(env, s0, s1.clone(), body)?);
                    Ok(true)
                })?;
                Ok(out)
            }
            Expr::If { cond, then, other } => {
                if self.decide(env, &st, *cond, "an IF test")? {
                    self.act(env, s0, s1, *then)
                } else {
                    self.act(env, s0, s1, *other)
                }
            }
            Expr::Case { arms, other } => {
                for arm in arms {
                    if self.decide(env, &st, arm.guard, "a CASE guard")? {
                        return self.act(env, s0, s1, arm.value);
                    }
                }
                match other {
                    Some(o) => self.act(env, s0, s1, *o),
                    None => Ok(Vec::new()),
                }
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.act(env, s0, s1, *body),
            Expr::Let { defs, body } => {
                let mut inner = env.clone();
                for &d in defs {
                    let def = ir.def(d);
                    if let DefScope::LetValue { slot, .. } = def.scope {
                        inner.bind(
                            slot.index(),
                            ASlot::Thunk(Arc::new(AThunk {
                                expr: def.body,
                                env: env.clone(),
                                st: st.clone(),
                                value: OnceLock::new(),
                            })),
                        );
                    }
                }
                self.act(&mut inner, s0, s1, *body)
            }
            Expr::Def(d) => {
                let d = self.core.redirect(*d);
                let def = ir.def(d);
                if def.params.is_empty() && def.std.is_none() {
                    let mut callee = self.callee_env(env, &st, d, None, &[], e)?;
                    return self.act(&mut callee, s0, s1, def.body);
                }
                self.guard(env, &st, s1, e)
            }
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => {
                let d = self.core.redirect(*d);
                let def = ir.def(d);
                if def.std.is_none() {
                    let mut callee = self.callee_env(env, &st, d, None, args, e)?;
                    return self.act(&mut callee, s0, s1, def.body);
                }
                self.guard(env, &st, s1, e)
            }
            Expr::Subst { bindings, body } => {
                let mut inner = Self::bind_subst(env, &st, bindings, e)?;
                self.act(&mut inner, s0, s1, *body)
            }
            _ => self.guard(env, &st, s1, e),
        }
    }

    /// A conjunct that assigns nothing: keeps the branch if it holds.
    fn guard(&self, env: &mut AEnv, st: &ASt, s1: Branch, e: ExprId) -> R<Vec<Branch>> {
        Ok(if self.decide(env, st, e, "an action's guard")? {
            vec![s1]
        } else {
            Vec::new()
        })
    }

    /// The variable `e` primes, if `e` is `x'` and `x` is not yet assigned.
    fn unassigned_prime(&self, env: &AEnv, s1: &Branch, e: ExprId) -> Option<usize> {
        let ir = &self.core.ir;
        let var = match &ir.node(e).expr {
            Expr::Var { var, primed: true } => var.index(),
            Expr::Prime(a) => match &ir.node(*a).expr {
                Expr::Var { var, primed: false } => var.index(),
                Expr::SubstRef {
                    decl,
                    primed: false,
                } => {
                    if env.dynamic.subst.iter().any(|(d, _)| d == decl) {
                        return None;
                    }
                    ir.decl(*decl).var?.index()
                }
                _ => return None,
            },
            Expr::SubstRef { decl, primed: true } => {
                if env.dynamic.subst.iter().any(|(d, _)| d == decl)
                    || env.dynamic.base.lookup(*decl).is_some()
                {
                    return None;
                }
                ir.decl(*decl).var?.index()
            }
            _ => return None,
        };
        s1.get(var).is_some_and(Option::is_none).then_some(var)
    }

    /// `UNCHANGED a`: assigns each unassigned variable of `a` its value.
    fn unchanged(
        &self,
        env: &mut AEnv,
        s0: &Masked,
        s1: Branch,
        a: ExprId,
        e: ExprId,
    ) -> R<Vec<Branch>> {
        let ir = self.core.ir.clone();
        let mut vars = Vec::new();
        if !self.unchanged_vars(&ir, a, &mut vars) {
            let st = ASt::new(Some(s0.clone()), Some(s1.clone().into()), control::CLEAR);
            return self.guard(env, &st, s1, e);
        }
        let mut b = s1;
        for var in vars {
            match &b[var] {
                None => b[var].clone_from(&s0[var]),
                Some(v) => {
                    let old = s0[var].clone().ok_or(Fail::Unsupported {
                        expr: e,
                        what: "a variable without a value",
                    })?;
                    match self.equal(v, &old)? {
                        Some(true) => {}
                        Some(false) => return Ok(Vec::new()),
                        None => {
                            return Err(Fail::Undecided {
                                expr: e,
                                what: "UNCHANGED",
                            });
                        }
                    }
                }
            }
        }
        Ok(vec![b])
    }

    fn unchanged_vars(&self, ir: &dive_ir::Ir, a: ExprId, out: &mut Vec<usize>) -> bool {
        match &ir.node(a).expr {
            Expr::Var { var, primed: false } => {
                out.push(var.index());
                true
            }
            Expr::Tuple(items) => items.iter().all(|i| self.unchanged_vars(ir, *i, out)),
            Expr::Def(d) => {
                let d = self.core.redirect(*d);
                let def = ir.def(d);
                def.params.is_empty() && def.std.is_none() && self.unchanged_vars(ir, def.body, out)
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.unchanged_vars(ir, *body, out),
            _ => false,
        }
    }
}

// -------------------------------------------------------------------------
// ENABLED
// -------------------------------------------------------------------------

/// What an item of TLC's `ActionItemList` checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EKind {
    /// A conjunct still to be satisfied.
    Pred,
    /// `UNCHANGED e`.
    Unchanged,
    /// The subscript of `<<A>>_e` changes.
    Changed,
}

/// TLC's `ActionItemList`: what an `ENABLED` search must still satisfy.
struct EItem {
    kind: EKind,
    expr: ExprId,
    env: AEnv,
    next: EActs,
}

type EActs = Option<Arc<EItem>>;

#[allow(
    clippy::unnecessary_wraps,
    reason = "a cons cell is a non-empty list, used where lists are expected"
)]
fn econs(acts: EActs, kind: EKind, expr: ExprId, env: &AEnv) -> EActs {
    Some(Arc::new(EItem {
        kind,
        expr,
        env: env.clone(),
        next: acts,
    }))
}

/// What an operator in an `ENABLED` action leads to (`OpTarget`).
enum ETarget {
    /// A definition's body, with its parameters bound.
    Body(AEnv, ExprId),
    /// A value.
    Value(Abs),
}

/// `ENABLED` over a masked state: the abstraction of the evaluator's
/// `Enab`, TLC's `enabled` search (`Tool.enabled`), step for step. The
/// successor is built by variable, as TLC's is by name: a variable of an
/// instantiated module that an `ENABLED` cuts off its substitution is the
/// root variable of its name. The search order is TLC's; a branch that
/// depends on hidden data does not matter once another finds a successor.
impl Session {
    fn en_st(s0: &Masked, s1: &Branch) -> ASt {
        ASt::new(Some(s0.clone()), Some(s1.clone().into()), control::ENABLED)
    }

    /// The root variable TLC's successor stores `decl` under.
    fn en_slot(&self, decl: dive_ir::DeclId, e: ExprId) -> R<usize> {
        let d = self.core.ir.decl(decl);
        match d.var {
            Some(v) => Ok(v.index()),
            None => self.core.root_var_named(&d.name).ok_or(Fail::Unsupported {
                expr: e,
                what: "a variable of an instantiated module with no root variable of its name",
            }),
        }
    }

    /// `enabled(acts, s0, s1)`.
    fn econt(&self, acts: &EActs, s0: &Masked, s1: Branch) -> R<bool> {
        let Some(item) = acts else {
            return Ok(true);
        };
        match item.kind {
            EKind::Pred => self.en(item.expr, &item.next, &item.env, s0, s1),
            EKind::Unchanged => self.en_unchanged(item.expr, &item.next, &item.env, s0, s1),
            EKind::Changed => {
                let st0 = ASt::new(Some(s0.clone()), None, control::ENABLED);
                let st1 = ASt::new(Some(s1.clone().into()), None, control::PRIMED);
                let v1 = self.eval_in(&mut item.env.clone(), &st0, item.expr)?;
                let v2 = self.eval_in(&mut item.env.clone(), &st1, item.expr)?;
                match self.equal_state(&v1, &v2)? {
                    Some(true) => Ok(false),
                    Some(false) => self.econt(&item.next, s0, s1),
                    None => Err(Fail::Undecided {
                        expr: item.expr,
                        what: "a step's subscript",
                    }),
                }
            }
        }
    }

    fn en_bool(&self, v: &Abs, acts: &EActs, s0: &Masked, s1: Branch, e: ExprId) -> R<bool> {
        match v {
            Abs::Known(Value::Bool(true)) => self.econt(acts, s0, s1),
            Abs::Known(Value::Bool(false)) => Ok(false),
            Abs::Known(_) => Err(Fail::Eval(EvalError::coded(
                crate::error::Ec::ExpectedExpressionInComputing,
                format!(
                    "In computing ENABLED, TLC expected a boolean expression.\n{}",
                    self.core.loc(e)
                ),
            ))),
            _ => Err(Fail::Undecided {
                expr: e,
                what: "a conjunct of an ENABLED action",
            }),
        }
    }

    fn en_decide(&self, env: &AEnv, st: &ASt, e: ExprId, what: &'static str) -> R<bool> {
        self.decide(&mut env.clone(), st, e, what)
    }

    /// `enabled(pred, acts, c, s0, s1)`.
    #[allow(clippy::too_many_lines, reason = "one arm per construct, as TLC's")]
    fn en(&self, e: ExprId, acts: &EActs, env: &AEnv, s0: &Masked, s1: Branch) -> R<bool> {
        self.charge(e)?;
        let ir = self.core.ir.clone();
        let st = Self::en_st(s0, &s1);
        match &ir.node(e).expr {
            Expr::Let { defs, body } => {
                let env1 = self.bind_let(env, &st, defs);
                self.en(*body, acts, &env1, s0, s1)
            }
            Expr::Subst { bindings, body } => {
                let env1 = Self::bind_subst(env, &st, bindings, e)?;
                self.en(*body, acts, &env1, s0, s1)
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.en(*body, acts, env, s0, s1),
            Expr::Def(_)
            | Expr::Apply { .. }
            | Expr::Local(_)
            | Expr::Const(_)
            | Expr::SubstRef { primed: false, .. } => match self.en_target(env, &st, e)? {
                ETarget::Body(env1, body) => self.en(body, acts, &env1, s0, s1),
                ETarget::Value(v) => self.en_bool(&v, acts, s0, s1, e),
            },
            Expr::StepAngle { action, sub } => {
                let acts1 = econs(acts.clone(), EKind::Changed, *sub, env);
                self.en(*action, &acts1, env, s0, s1)
            }
            Expr::Quant {
                kind: QuantKind::Exists,
                bounds,
                body,
            } if bounds.iter().all(|b| b.domain.is_some()) => {
                let mut pending = Pending::default();
                let mut found = false;
                self.for_each_binding(&mut env.clone(), &st, bounds, e, &mut |this, env1| {
                    // The rest of the action runs too: an undecided result
                    // may hide a failure there.
                    let r = this.en(*body, acts, env1, s0, s1.clone());
                    if pending.decides(r, true, true)? {
                        found = true;
                        return Ok(false);
                    }
                    Ok(true)
                })?;
                if found {
                    return Ok(true);
                }
                pending.finish(Abs::Known(Value::FALSE)).map(|_| false)
            }
            Expr::Quant {
                kind: QuantKind::Forall,
                bounds,
                body,
            } if bounds.iter().all(|b| b.domain.is_some()) => {
                let mut envs: Vec<AEnv> = Vec::new();
                self.for_each_binding(&mut env.clone(), &st, bounds, e, &mut |_, env1| {
                    envs.push(env1.clone());
                    Ok(true)
                })?;
                let Some((first, rest)) = envs.split_first() else {
                    return self.econt(acts, s0, s1);
                };
                let mut acts1 = acts.clone();
                for c2 in rest {
                    acts1 = econs(acts1, EKind::Pred, *body, c2);
                }
                self.en(*body, &acts1, first, s0, s1)
            }
            Expr::Quant { .. } => Err(Fail::Unsupported {
                expr: e,
                what: "an unbounded quantifier in ENABLED",
            }),
            Expr::Case { arms, other } => {
                for arm in arms {
                    if self.en_decide(env, &st, arm.guard, "a CASE guard")? {
                        return self.en(arm.value, acts, env, s0, s1);
                    }
                }
                match other {
                    Some(o) => self.en(*o, acts, env, s0, s1),
                    None => Err(Fail::Eval(EvalError::general(format!(
                        "In computing ENABLED, TLC encountered a CASE with no conditions true.\n{}",
                        self.core.loc(e)
                    )))),
                }
            }
            Expr::Junction { kind, items, .. } => match kind {
                JunctionKind::And => {
                    let mut acts1 = acts.clone();
                    for &i in items.iter().skip(1).rev() {
                        acts1 = econs(acts1, EKind::Pred, i, env);
                    }
                    match items.first() {
                        Some(&f) => self.en(f, &acts1, env, s0, s1),
                        None => self.econt(acts, s0, s1),
                    }
                }
                JunctionKind::Or => {
                    let mut pending = Pending::default();
                    for &i in items {
                        let r = self.en(i, acts, env, s0, s1.clone());
                        if pending.decides(r, true, true)? {
                            return Ok(true);
                        }
                    }
                    pending.finish(Abs::Known(Value::FALSE)).map(|_| false)
                }
            },
            Expr::FcnApply { fcn, arg } => {
                let f = self.eval_in(&mut env.clone(), &st, *fcn)?;
                let a = self.eval_in(&mut env.clone(), &st, *arg)?;
                let v = self.apply_value(&f, &a, e)?;
                self.en_bool(&v, acts, s0, s1, e)
            }
            Expr::If { cond, then, other } => {
                let b = self.en_decide(env, &st, *cond, "an IF test")?;
                self.en(if b { *then } else { *other }, acts, env, s0, s1)
            }
            Expr::StepBox { action, sub } => match self.en(*action, acts, env, s0, s1.clone()) {
                Ok(true) => Ok(true),
                Ok(false) => self.en_unchanged(*sub, acts, env, s0, s1),
                // The action, with the rest of the conjunction, is evaluated
                // first: undecided, it may hide a failure, so it is never
                // dropped for the unchanged subscript.
                Err(f @ Fail::Undecided { .. }) => {
                    match self.en_unchanged(*sub, acts, env, s0, s1) {
                        Err(g) if g.ends_evaluation() => Err(g),
                        _ => Err(f),
                    }
                }
                Err(f) => Err(f),
            },
            Expr::Unchanged(a) => self.en_unchanged(*a, acts, env, s0, s1),
            Expr::Implies(a, b) => {
                if self.en_decide(env, &st, *a, "an implication")? {
                    self.en(*b, acts, env, s0, s1)
                } else {
                    self.econt(acts, s0, s1)
                }
            }
            Expr::Builtin {
                op: op @ (BuiltinOp::Eq | BuiltinOp::In | BuiltinOp::Subseteq),
                args,
            } if args.len() == 2 => self.en_assign(*op, args[0], args[1], e, acts, env, s0, s1),
            Expr::TemporalQuant { .. }
            | Expr::Sf { .. }
            | Expr::Wf { .. }
            | Expr::Always(_)
            | Expr::Eventually(_)
            | Expr::LeadsTo(..)
            | Expr::WhilePlus(..)
            | Expr::Cdot(..) => Err(Fail::Unsupported {
                expr: e,
                what: "a temporal formula or a composition in ENABLED",
            }),
            _ => {
                let v = self.eval_in(&mut env.clone(), &st, e)?;
                self.en_bool(&v, acts, s0, s1, e)
            }
        }
    }

    /// `LET`'s zero-arity definitions as lazy values, each over the
    /// context that includes the previous ones.
    fn bind_let(&self, env: &AEnv, st: &ASt, defs: &[dive_ir::DefId]) -> AEnv {
        let mut env1 = env.clone();
        for &d in defs {
            if let DefScope::LetValue { slot, .. } = self.core.ir.def(d).scope {
                let t = ASlot::Thunk(Arc::new(AThunk {
                    expr: self.core.ir.def(d).body,
                    env: env1.clone(),
                    st: st.clone(),
                    value: OnceLock::new(),
                }));
                env1.bind(slot.index(), t);
            }
        }
        env1
    }

    /// `x' = e`, `x' \in S` and `x' \subseteq S` in an `ENABLED` action.
    #[allow(clippy::too_many_arguments, reason = "TLC's assignment step")]
    fn en_assign(
        &self,
        op: BuiltinOp,
        lhs: ExprId,
        rhs: ExprId,
        e: ExprId,
        acts: &EActs,
        env: &AEnv,
        s0: &Masked,
        s1: Branch,
    ) -> R<bool> {
        let st = Self::en_st(s0, &s1);
        let Some(decl) = self.en_var(env, lhs, true, 0)? else {
            let v = self.eval_in(&mut env.clone(), &st, e)?;
            return self.en_bool(&v, acts, s0, s1, e);
        };
        let var = self.en_slot(decl, e)?;
        let lval = s1.get(var).cloned().flatten();
        let rval = self.eval_in(&mut env.clone(), &st, rhs)?;
        let set = |v: &Abs| -> R<Value> {
            match v {
                Abs::Known(set @ Value::Set(_)) => Ok(set.clone()),
                Abs::Known(_) => Err(Fail::Unsupported {
                    expr: e,
                    what: "an assignment from a non-set",
                }),
                _ => Err(Fail::Undecided {
                    expr: rhs,
                    what: "the set a variable is drawn from",
                }),
            }
        };
        let candidates = match op {
            BuiltinOp::Eq => match lval {
                None => {
                    let mut s2 = s1;
                    s2[var] = Some(rval);
                    return self.econt(acts, s0, s2);
                }
                Some(l) => {
                    return match self.equal(&l, &rval)? {
                        Some(true) => self.econt(acts, s0, s1),
                        Some(false) => Ok(false),
                        None => Err(Fail::Undecided {
                            expr: e,
                            what: "an assigned variable's equality",
                        }),
                    };
                }
            },
            BuiltinOp::In => set(&rval)?,
            _ => Value::subset(set(&rval)?, self.core.ctx),
        };
        if let Some(l) = lval {
            let member = self.builtin(BuiltinOp::In, &[l, Abs::Known(candidates)], e)?;
            return self.en_bool(&member, acts, s0, s1, e);
        }
        let mut pending = Pending::default();
        for x in self.elements(&candidates, e)?.iter() {
            let mut s2 = s1.clone();
            s2[var] = Some(Abs::Known(x.clone()));
            let r = self.econt(acts, s0, s2);
            if pending.decides(r, true, true)? {
                return Ok(true);
            }
        }
        pending.finish(Abs::Known(Value::FALSE)).map(|_| false)
    }

    /// `enabledUnchanged`.
    fn en_unchanged(
        &self,
        e: ExprId,
        acts: &EActs,
        env: &AEnv,
        s0: &Masked,
        s1: Branch,
    ) -> R<bool> {
        let st = Self::en_st(s0, &s1);
        if let Some(decl) = self.en_var(env, e, false, 0)? {
            let var = self.en_slot(decl, e)?;
            let v0 = self.eval_in(&mut env.clone(), &st, e)?;
            return match s1.get(var).cloned().flatten() {
                None => {
                    let mut s2 = s1;
                    s2[var] = Some(v0);
                    self.econt(acts, s0, s2)
                }
                Some(v1) => match self.equal(&v1, &v0)? {
                    Some(true) => self.econt(acts, s0, s1),
                    Some(false) => Ok(false),
                    None => Err(Fail::Undecided {
                        expr: e,
                        what: "UNCHANGED",
                    }),
                },
            };
        }
        match &self.core.ir.node(e).expr {
            Expr::Tuple(items) => {
                let Some((&first, rest)) = items.split_first() else {
                    return self.econt(acts, s0, s1);
                };
                let mut acts1 = acts.clone();
                for &i in rest {
                    acts1 = econs(acts1, EKind::Unchanged, i, env);
                }
                self.en_unchanged(first, &acts1, env, s0, s1)
            }
            // Followed as in a step (D-089).
            Expr::Subst { bindings, body } => {
                let st = ASt::new(None, None, control::CLEAR);
                let env1 = Self::bind_subst(env, &st, bindings, e)?;
                self.en_unchanged(*body, acts, &env1, s0, s1)
            }
            Expr::Def(_)
            | Expr::Local(_)
            | Expr::Const(_)
            | Expr::SubstRef { primed: false, .. } => match self.zero_target(env, e) {
                Some((env1, body)) => self.en_unchanged(body, acts, &env1, s0, s1),
                // Any other value of a zero-arity name is unchanged.
                None => self.econt(acts, s0, s1),
            },
            _ => {
                let st0 = ASt::new(Some(s0.clone()), None, control::ENABLED);
                let st1 = ASt::new(Some(s1.clone().into()), None, control::PRIMED);
                let v0 = self.eval_in(&mut env.clone(), &st0, e)?;
                let v1 = self.eval_in(&mut env.clone(), &st1, e)?;
                match self.equal(&v0, &v1)? {
                    Some(true) => self.econt(acts, s0, s1),
                    Some(false) => Ok(false),
                    None => Err(Fail::Undecided {
                        expr: e,
                        what: "UNCHANGED",
                    }),
                }
            }
        }
    }

    /// `getVar` in `ENABLED` (`Core::var_lookup` with `VariableLookup::Enabled`):
    /// the declaration `e` denotes, primed if `primed`.
    fn en_var(
        &self,
        env: &AEnv,
        e: ExprId,
        primed: bool,
        depth: u32,
    ) -> R<Option<dive_ir::DeclId>> {
        if depth > 256 {
            return Err(Fail::Unsupported {
                expr: e,
                what: "definitions more than 256 levels deep",
            });
        }
        let ir = self.core.ir.clone();
        match &ir.node(e).expr {
            Expr::Subst { bindings, body } => {
                let st = ASt::new(None, None, control::CLEAR);
                let env1 = Self::bind_subst(env, &st, bindings, e)?;
                self.en_var(&env1, *body, primed, depth + 1)
            }
            Expr::Let { defs, body } => {
                let st = ASt::new(None, None, control::CLEAR);
                let env1 = self.bind_let(env, &st, defs);
                self.en_var(&env1, *body, primed, depth + 1)
            }
            Expr::Label { body, .. } => self.en_var(env, *body, primed, depth + 1),
            Expr::Var { var, primed: p } => Ok((*p == primed).then(|| ir.vars()[var.index()])),
            Expr::Prime(a) if primed => self.en_var(env, *a, false, depth + 1),
            Expr::SubstRef { decl, primed: p } => {
                if *p && !primed {
                    return Ok(None);
                }
                let as_primed = primed && !*p;
                let d = ir.decl(*decl);
                match env.dynamic.lookup(*decl, d.variable) {
                    Some(ASlot::Thunk(t)) => self.en_var(&t.env, t.expr, as_primed, depth + 1),
                    Some(ASlot::Sv(Sv::Thunk(t))) => {
                        self.en_var(&AEnv::from_env(&t.env), t.expr, as_primed, depth + 1)
                    }
                    Some(_) => Ok(None),
                    None if d.variable && !as_primed => Ok(Some(*decl)),
                    None => match d.constant.and_then(|c| self.const_def(c)) {
                        Some(t) => match self.def_follow(env, t) {
                            Some((env1, body)) => self.en_var(&env1, body, as_primed, depth + 1),
                            None => Ok(None),
                        },
                        None => Ok(None),
                    },
                }
            }
            Expr::Def(d) => match self.def_follow(env, *d) {
                Some((env1, body)) => self.en_var(&env1, body, primed, depth + 1),
                None => Ok(None),
            },
            Expr::Local(lr) => match env.slot(*lr) {
                Some(ASlot::Thunk(t)) => self.en_var(&t.env, t.expr, primed, depth + 1),
                Some(ASlot::Sv(Sv::Thunk(t))) => {
                    self.en_var(&AEnv::from_env(&t.env), t.expr, primed, depth + 1)
                }
                _ => Ok(None),
            },
            Expr::Const(c) => match self.const_def(*c) {
                Some(t) => match self.def_follow(env, t) {
                    Some((env1, body)) => self.en_var(&env1, body, primed, depth + 1),
                    None => Ok(None),
                },
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// The definition a constant is bound to by the configuration.
    fn const_def(&self, c: dive_ir::ConstId) -> Option<dive_ir::DefId> {
        match self.core.consts.get(c.index()).and_then(Option::as_ref) {
            Some(crate::ConstBinding::Def(d)) => Some(*d),
            _ => None,
        }
    }

    /// A zero-arity definition TLC's lookup finds as a definition: its body
    /// in a fresh frame (`Core::def_follow`).
    fn def_follow(&self, env: &AEnv, d: dive_ir::DefId) -> Option<(AEnv, ExprId)> {
        let d = self.core.redirect(d);
        let def = self.core.ir.def(d);
        if self.core.def_values.contains_key(&d)
            || def.std.is_some()
            || (self.core.cacheable(d) && self.core.def_cache[d.index()].get().is_some())
            || !def.params.is_empty()
        {
            return None;
        }
        let parent = match def.scope {
            DefScope::Local { .. } | DefScope::Inline { .. } => {
                Some(env.frame_at_depth(def.depth.saturating_sub(1))?.clone())
            }
            _ => None,
        };
        Some((
            AEnv {
                frame: Arc::new(AFrame {
                    def: d,
                    depth: def.depth,
                    slots: vec![ASlot::Unset; def.frame.len()],
                    parent,
                }),
                dynamic: env.dynamic.clone(),
            },
            def.body,
        ))
    }

    /// What a zero-arity name in `UNCHANGED` leads to (`Core::zero_arity_target`):
    /// an expression to follow, or `None` for a value.
    fn zero_target(&self, env: &AEnv, e: ExprId) -> Option<(AEnv, ExprId)> {
        match &self.core.ir.node(e).expr {
            Expr::Def(d) => self.def_follow(env, *d),
            Expr::Local(lr) => match env.slot(*lr) {
                Some(ASlot::Thunk(t)) => Some((t.env.clone(), t.expr)),
                Some(ASlot::Sv(Sv::Thunk(t))) => Some((AEnv::from_env(&t.env), t.expr)),
                _ => None,
            },
            Expr::Const(c) => self.const_def(*c).and_then(|d| self.def_follow(env, d)),
            Expr::SubstRef {
                decl,
                primed: false,
            } => match env.dynamic.lookup(*decl, false) {
                Some(ASlot::Thunk(t)) => Some((t.env.clone(), t.expr)),
                Some(ASlot::Sv(Sv::Thunk(t))) => Some((AEnv::from_env(&t.env), t.expr)),
                _ => None,
            },
            _ => None,
        }
    }

    /// `Core::op_target`: a definition is followed, a lazy value is
    /// consulted, anything else is evaluated.
    fn en_target(&self, env: &AEnv, st: &ASt, e: ExprId) -> R<ETarget> {
        let ir = self.core.ir.clone();
        let value = |this: &Self| -> R<ETarget> {
            Ok(ETarget::Value(this.eval_in(&mut env.clone(), st, e)?))
        };
        match &ir.node(e).expr {
            Expr::Def(d) => self.def_target(env, st, *d, &[], e),
            Expr::Apply { callee, args } => match callee {
                OpRef::Def(d) => self.def_target(env, st, *d, args, e),
                OpRef::Param(lr) => match env.slot(*lr) {
                    Some(ASlot::Op {
                        def,
                        parent,
                        dynamic,
                    }) => self.op_body(env, st, def, parent, &dynamic, args, e),
                    Some(ASlot::Sv(Sv::Op(op))) => match &*op {
                        OpVal::Def {
                            def,
                            parent,
                            dynamic,
                        } => {
                            let dynamic = ADyn {
                                base: dynamic.clone().unwrap_or_else(|| env.dynamic.base.clone()),
                                ..ADyn::default()
                            };
                            self.op_body(
                                env,
                                st,
                                *def,
                                parent.as_ref().map(aframe),
                                &dynamic,
                                args,
                                e,
                            )
                        }
                        _ => value(self),
                    },
                    _ => value(self),
                },
                _ => value(self),
            },
            Expr::Local(lr) => match env.slot(*lr) {
                Some(ASlot::Thunk(t)) => Ok(ETarget::Body(t.env.clone(), t.expr)),
                Some(ASlot::Sv(Sv::Thunk(t))) => Ok(ETarget::Body(AEnv::from_env(&t.env), t.expr)),
                Some(ASlot::Op {
                    def,
                    parent,
                    dynamic,
                }) => self.op_body(env, st, def, parent, &dynamic, &[], e),
                Some(ASlot::Unset) | None => Err(Fail::Unsupported {
                    expr: e,
                    what: "an unbound name",
                }),
                Some(_) => value(self),
            },
            Expr::Const(c) => match self.const_def(*c) {
                Some(d) => self.def_target(env, st, d, &[], e),
                None => value(self),
            },
            Expr::SubstRef {
                decl,
                primed: false,
            } => match env.dynamic.lookup(*decl, false) {
                Some(ASlot::Thunk(t)) => Ok(ETarget::Body(t.env.clone(), t.expr)),
                Some(ASlot::Sv(Sv::Thunk(t))) => Ok(ETarget::Body(AEnv::from_env(&t.env), t.expr)),
                Some(ASlot::Op {
                    def,
                    parent,
                    dynamic,
                }) => self.op_body(env, st, def, parent, &dynamic, &[], e),
                Some(_) => value(self),
                None => match ir.decl(*decl).constant.and_then(|c| self.const_def(c)) {
                    Some(d) => self.def_target(env, st, d, &[], e),
                    None => value(self),
                },
            },
            _ => Err(Fail::Eval(EvalError::bug("op_target on a non-operator"))),
        }
    }

    /// An operator argument's body with its parameters bound, in the
    /// dynamic context it was passed with.
    #[allow(clippy::too_many_arguments, reason = "an operator value's parts")]
    fn op_body(
        &self,
        env: &AEnv,
        st: &ASt,
        def: dive_ir::DefId,
        parent: Option<Arc<AFrame>>,
        dynamic: &ADyn,
        args: &[Arg],
        e: ExprId,
    ) -> R<ETarget> {
        if self.core.ir.def(def).std.is_some() {
            return Ok(ETarget::Value(self.eval_in(&mut env.clone(), st, e)?));
        }
        let mut caller = env.clone();
        caller.dynamic = dynamic.clone();
        let env1 = self.callee_env(&mut caller, st, def, parent, args, e)?;
        Ok(ETarget::Body(env1, self.core.ir.def(def).body))
    }

    /// `Core::def_target`.
    fn def_target(
        &self,
        env: &AEnv,
        st: &ASt,
        d: dive_ir::DefId,
        args: &[Arg],
        e: ExprId,
    ) -> R<ETarget> {
        let d = self.core.redirect(d);
        if let Some(v) = self.core.def_values.get(&d) {
            return Ok(ETarget::Value(Abs::Known(v.clone())));
        }
        let def = self.core.ir.def(d);
        if def.std.is_some() {
            return Ok(ETarget::Value(self.eval_in(&mut env.clone(), st, e)?));
        }
        if args.is_empty() && self.core.cacheable(d) {
            if let Some(v) = self.core.def_cache[d.index()].get() {
                return Ok(ETarget::Value(Abs::Known(v.clone())));
            }
            // TLC precomputed it at start-up; a constant-level body needs no
            // state.
            let mut fresh = Env::new(d, def.depth, def.frame.len(), None, Dyn::default());
            match self.core.eval(&mut fresh, &St::constant(), def.body) {
                Ok(crate::env::Ev::V(v)) => {
                    if !crate::eq3::reading_active() {
                        let _ = self.core.def_cache[d.index()].set(v.clone());
                    }
                    return Ok(ETarget::Value(Abs::Known(v)));
                }
                Ok(_) => {
                    return Err(Fail::Unsupported {
                        expr: e,
                        what: "a lazily evaluated constant definition",
                    });
                }
                Err(err) if err.class() == crate::ErrorClass::Eval => {}
                Err(err) => return Err(Fail::Eval(err)),
            }
        }
        let mut caller = env.clone();
        let env1 = self.callee_env(&mut caller, st, d, None, args, e)?;
        Ok(ETarget::Body(env1, def.body))
    }
}

/// What a fully evaluated Boolean of hidden data is undecided as.
const COMPLETE: &str = "a Boolean of data the VIEW drops";

/// Whether `r`, the result of deciding the operand `e`, is a Boolean term
/// evaluated to the end: no part of `e` was left unevaluated, and every
/// operator in it is defined for every value of the hidden data, so it is
/// the same Boolean in every state of the class without raising an error.
fn complete(r: &R<bool>, e: ExprId) -> bool {
    matches!(r, Err(Fail::Undecided { expr, what }) if *expr == e && *what == COMPLETE)
}

/// The first operand of a junction or a quantifier that depends on hidden
/// data, while no other operand has decided it, and whether any undecided
/// operand so far may fail: evaluated before the deciding operand, it
/// would raise its error in some state, so it is never dropped.
#[derive(Default)]
struct Pending(Option<Fail>, bool);

impl Fail {
    /// A host interruption (time limit, cancellation) or a resource limit
    /// (the work budget, the nesting limit): the evaluation as a whole ends.
    fn ends_evaluation(&self) -> bool {
        matches!(
            self,
            Fail::Eval(e)
                if matches!(e.class(), ErrorClass::Interrupted | ErrorClass::ResourceLimit)
        )
    }
}

impl Pending {
    /// Whether the operand `r` decides the junction, whose deciding value is
    /// `decides`. An undecided operand is kept, with `may_fail` telling
    /// whether it was left unevaluated or may raise an error in some state
    /// (it is not [`complete`]); any other
    /// failure fails the junction, as undecided if an operand before it was.
    /// An operand that decides after one that may fail is no decision.
    fn decides(&mut self, r: R<bool>, decides: bool, may_fail: bool) -> R<bool> {
        match r {
            Ok(b) if b == decides && self.1 => Err(self.0.take().map_or_else(
                || Fail::Eval(EvalError::bug("a pending operand without its failure")),
                may_fail_as,
            )),
            Ok(b) => Ok(b == decides),
            Err(f @ Fail::Undecided { .. }) => {
                // The failure kept is one that may fail, when there is one.
                if may_fail && !self.1 {
                    self.0 = Some(f);
                } else {
                    self.0.get_or_insert(f);
                }
                self.1 |= may_fail;
                Ok(false)
            }
            // A spent budget or a stopped run is never hidden behind an
            // earlier undecided operand: the junction must not go on.
            Err(f) if f.ends_evaluation() => Err(f),
            // An error after an undecided operand: in a state where that
            // operand decides, the junction ends before the error, and in
            // another it raises it, so the junction may fail.
            Err(f) => Err(self.0.take().map_or(f, may_fail_as)),
        }
    }

    /// The value of the junction or quantifier `e` when no operand decided
    /// it: undecided as a complete Boolean when every undecided operand was
    /// one ([`complete`]).
    fn finish_at(self, value: Abs, e: ExprId) -> R<Abs> {
        match self.0 {
            Some(_) if !self.1 => Err(Fail::Undecided {
                expr: e,
                what: COMPLETE,
            }),
            Some(f) => Err(may_fail_as(f)),
            None => Ok(value),
        }
    }

    /// The junction's value when no operand decided it.
    fn finish(self, value: Abs) -> R<Abs> {
        match self.0 {
            Some(f) if self.1 => Err(may_fail_as(f)),
            Some(f) => Err(f),
            None => Ok(value),
        }
    }
}

/// The failure of a junction whose undecided operands include one that may
/// fail: an undecided one is [`partial`], never a [`complete`] Boolean that
/// an enclosing junction reaching the same expression again (an operator
/// called twice, a `LET` or a `RECURSIVE` operator) would set aside.
fn may_fail_as(f: Fail) -> Fail {
    match f {
        Fail::Undecided { expr, .. } => partial(expr),
        other => other,
    }
}

/// The value of `p` at the key `k`, when it has one.
fn entry<'p>(p: &'p Partial, k: &Value) -> Option<&'p Abs> {
    p.entries.iter().find(|(j, _)| j == k).map(|(_, v)| v)
}

/// The key of the `i`-th element of a tuple.
fn index_key(i: usize) -> Value {
    Value::Int(i64::try_from(i).map_or(i64::MAX, |i| i + 1))
}

/// A tuple when the keys are `1..n`.
fn tuple_shape(entries: &[(Value, Abs)]) -> Shape {
    if entries
        .iter()
        .enumerate()
        .all(|(i, (k, _))| *k == index_key(i))
    {
        Shape::Tuple
    } else {
        Shape::Function
    }
}

/// The set of `items`: known when every item is.
fn set_of(items: Vec<Abs>, ctx: Ctx) -> Result<Abs, EvalError> {
    if items.iter().all(Abs::is_known) {
        let known = items.into_iter().filter_map(|v| match v {
            Abs::Known(v) => Some(v),
            _ => None,
        });
        return Ok(Abs::Known(Value::set(known.collect(), ctx)?));
    }
    Ok(Term::op(TermOp::Set, items))
}

fn abs_slot(a: Abs) -> ASlot {
    match a {
        Abs::Known(v) => ASlot::Sv(Sv::Val(v)),
        other => ASlot::Abs(other),
    }
}

fn prime(st: &ASt) -> ASt {
    ASt {
        s0: st.s1.clone(),
        s1: None,
        primed: true,
        control: St::primed_if_enabled(st.control),
    }
}
