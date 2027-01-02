//! The validator's three-valued comparison kernel (ADR 0172).
//!
//! This is the independent `dive-eval` implementation of the specification
//! `dive-core`'s `eq3` module also implements; both are tested against the
//! case table `conformance/semantics/eq3-cases.json`. `a = b` is TRUE or
//! FALSE where every model of TLA+ agrees (with foundation: `{1} = 1` is
//! FALSE), or a formula over *silly atoms*, the primitive equalities TLA+
//! leaves open (`TRUE = 1`, `1 = "a"`, `{2} = 1`). [`Kernel::resolve`]
//! settles a formula by enumerating the consistent identifications of its
//! atoms: TRUE or FALSE when they agree, the `unspecified-value` error when
//! two consistent identifications disagree, and
//! `unsupported: undecided-unspecified-dependence` when the bounded
//! enumeration cannot tell.

use std::collections::HashMap;
use std::sync::Arc;

use dive_value::{Ctx, SetKind, Value, tlc};

use crate::error::{EvalError, Result};

/// The most distinct silly atoms the enumeration examines; the same bound
/// as Core's kernel.
pub(crate) const ATOM_BOUND: usize = 10;

/// The most values inside the compared sets whose class the foundation check
/// looks for. Past it a reading that cannot hold may count as one that can,
/// and a determined claim is then reported as unspecified. Both kernels use
/// the same bound.
const INNER_BOUND: usize = 16;

/// The most comparison steps one query may take.
const STEP_BOUND: usize = 1 << 26;

/// A Boolean formula over silly atoms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Form {
    T,
    F,
    Atom(usize),
    And(Vec<Form>),
    Or(Vec<Form>),
    Not(Box<Form>),
}

impl Form {
    /// The constant for `b`.
    pub(crate) const fn of(b: bool) -> Self {
        if b { Self::T } else { Self::F }
    }

    /// Strong-Kleene conjunction.
    pub(crate) fn and(parts: Vec<Self>) -> Self {
        let mut out = Vec::new();
        for part in parts {
            match part {
                Self::F => return Self::F,
                Self::T => {}
                Self::And(inner) => out.extend(inner),
                other => out.push(other),
            }
        }
        match out.len() {
            0 => Self::T,
            1 => out.pop().unwrap_or(Self::T),
            _ => Self::And(out),
        }
    }

    /// Strong-Kleene disjunction.
    pub(crate) fn or(parts: Vec<Self>) -> Self {
        let mut out = Vec::new();
        for part in parts {
            match part {
                Self::T => return Self::T,
                Self::F => {}
                Self::Or(inner) => out.extend(inner),
                other => out.push(other),
            }
        }
        match out.len() {
            0 => Self::F,
            1 => out.pop().unwrap_or(Self::F),
            _ => Self::Or(out),
        }
    }

    /// Negation.
    pub(crate) fn negate(self) -> Self {
        match self {
            Self::T => Self::F,
            Self::F => Self::T,
            Self::Not(inner) => *inner,
            other => Self::Not(Box::new(other)),
        }
    }

    pub(crate) const fn constant(&self) -> Option<bool> {
        match self {
            Self::T => Some(true),
            Self::F => Some(false),
            _ => None,
        }
    }

    fn holds(&self, assign: u64) -> bool {
        match self {
            Self::T => true,
            Self::F => false,
            Self::Atom(i) => (assign >> i) & 1 == 1,
            Self::And(parts) => parts.iter().all(|p| p.holds(assign)),
            Self::Or(parts) => parts.iter().any(|p| p.holds(assign)),
            Self::Not(inner) => !inner.holds(assign),
        }
    }

    /// The value under an assignment of the atoms in the mask `known`, or
    /// `None` when it depends on another atom.
    fn holds_known(&self, assign: u64, known: u64) -> Option<bool> {
        match self {
            Self::T => Some(true),
            Self::F => Some(false),
            Self::Atom(i) => ((known >> i) & 1 == 1).then_some((assign >> i) & 1 == 1),
            Self::And(parts) => {
                let mut all = Some(true);
                for p in parts {
                    match p.holds_known(assign, known) {
                        Some(false) => return Some(false),
                        Some(true) => {}
                        None => all = None,
                    }
                }
                all
            }
            Self::Or(parts) => {
                let mut any = Some(false);
                for p in parts {
                    match p.holds_known(assign, known) {
                        Some(true) => return Some(true),
                        Some(false) => {}
                        None => any = None,
                    }
                }
                any
            }
            Self::Not(inner) => inner.holds_known(assign, known).map(|b| !b),
        }
    }
}

/// A settled formula.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Resolved {
    Bool(bool),
    /// Consistent identifications that make it true and false.
    Unspecified {
        yes: u64,
        no: u64,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Consistency {
    Consistent,
    Inconsistent,
    /// It depends on equalities that are not among the atoms, which the
    /// kernel notes ([`Kernel::unmet`]): `{2} = <<1>>` and `{2} = <<TRUE>>`
    /// hold together only if `TRUE = 1` does.
    Depends,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class {
    Bool,
    Int,
    Str,
    Model,
    Set,
    Fcn,
}

fn class(v: &Value) -> Class {
    match v {
        Value::Bool(_) => Class::Bool,
        Value::Int(_) | Value::BigInt(_) => Class::Int,
        Value::Str(_) => Class::Str,
        Value::Model(_) => Class::Model,
        Value::Set(_) => Class::Set,
        Value::Fcn(_) => Class::Fcn,
    }
}

/// Whether one of `a` and `b` is a typed model value and the other a value
/// TLC does not compare it with: neither an untyped model value nor one of
/// its type.
fn outside_type(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Model(a), Value::Model(b)) => {
            matches!((a.mv_type(), b.mv_type()), (Some(a), Some(b)) if a != b)
        }
        (Value::Model(m), _) | (_, Value::Model(m)) => m.mv_type().is_some(),
        _ => false,
    }
}

/// Whether `error` is that of a typed model value beside a value it cannot be
/// compared with. It does not count where something else decides the answer
/// (D-062).
pub(crate) fn is_typed(error: &EvalError) -> bool {
    error.is_eval() && error.message().contains("typed model value")
}

/// Whether `a` and `b` are one value as written, where `""` and `<<>>` are two
/// forms of one: an equality with either decides the same equality with the
/// other.
fn same(a: &Value, b: &Value) -> bool {
    let empty = |v: &Value| match v {
        Value::Str(text) => text.as_str().is_empty(),
        Value::Fcn(f) => f.is_empty(),
        _ => false,
    };
    a == b || (empty(a) && empty(b))
}

const fn scalar(c: Class) -> bool {
    matches!(c, Class::Bool | Class::Int | Class::Str)
}

/// The refusal for an identity the kernel cannot settle.
pub(crate) fn undecided(what: &str) -> EvalError {
    EvalError::unsupported(format!(
        "{UNDECIDED}{what} depends on an equality TLA+ leaves unspecified, and dive cannot decide whether the answer does"
    ))
}

/// Whether `error` is the kernel's `unspecified-value` error or its
/// undecided refusal: an answer TLA+ leaves open, which a determined
/// operand of a Kleene connective may still decide. Not one that stands for
/// a later conjunct's failure ([`EvalError::failing`]).
pub(crate) fn is_open(error: &EvalError) -> bool {
    !error.is_failing()
        && (error.message().starts_with("unspecified-value: ")
            || error
                .message()
                .starts_with("undecided-unspecified-dependence: "))
}

thread_local! {
    static OPEN_BRANCHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Runs `work` on a part that TLC reaches only under some readings: an effect
/// in it is refused ([`surely_reached`]).
pub(crate) fn in_open_branch<T>(work: impl FnOnce() -> T) -> T {
    OPEN_BRANCHES.with(|n| n.set(n.get() + 1));
    let result = work();
    OPEN_BRANCHES.with(|n| n.set(n.get() - 1));
    result
}

const EFFECT_IN_OPEN_BRANCH: &str = "effect-in-unspecified-branch: ";

/// Whether `error` is the refusal of an effect [in such a part](in_open_branch).
pub(crate) fn is_effect_in_open_branch(error: &EvalError) -> bool {
    error.message().starts_with(EFFECT_IN_OPEN_BRANCH)
}

/// The refusal of `op` when it has an effect and TLC may not reach it, as an
/// operand before it is open, or may have reached it already, as the run is one
/// under a reading. Core refuses the same.
pub(crate) fn surely_reached(op: dive_ir::StdOp) -> Result<()> {
    if op.impure() && OPEN_BRANCHES.with(std::cell::Cell::get) > 0 {
        return Err(EvalError::unsupported(format!(
            "{EFFECT_IN_OPEN_BRANCH}{} in a branch of an IF whose condition TLA+ leaves unspecified",
            op.qualified_name()
        )));
    }
    if op.acts() && (dive_value::readings::PassedOver::active() || reading_active()) {
        return Err(undecided(&format!("whether {} is reached", op.qualified_name())).failing());
    }
    Ok(())
}

/// Whether an [open](is_open) `error` is the refusal of an answer dive cannot
/// settle, and not of one that TLA+ leaves unspecified.
pub(crate) fn is_undecided(error: &EvalError) -> bool {
    error.message().starts_with(UNDECIDED)
}

/// The open operands of a strong-Kleene connective or quantifier: the
/// first one's error, and whether there were several. One open operand
/// beside determined ones decides the result as it does, so its proof of
/// dependence carries over; with several there is no such proof, and the
/// result is the undecided refusal, which the evaluator settles by running
/// the judgment under each reading.
#[derive(Default)]
pub(crate) struct Open {
    /// Held from the first open operand on, with its error.
    first: Option<(EvalError, dive_value::readings::PassedOver)>,
    several: bool,
    /// Whether an operand may give no Boolean under some reading.
    unproven: bool,
}

impl Open {
    /// Records an open operand's error.
    pub(crate) fn note(&mut self, e: EvalError) {
        self.unproven |= !e.is_boolean();
        if self.first.is_some() {
            self.several = true;
        } else {
            self.first = Some((e, dive_value::readings::PassedOver::new()));
        }
    }

    /// The first open operand's error, when `e` is the failure of a later
    /// one: an evaluation error, which a run where the open operand is false
    /// would not have met.
    pub(crate) fn before_failure(&mut self, e: &EvalError) -> Option<EvalError> {
        if (e.is_eval() || e.is_failing()) && !is_open(e) {
            let (first, _) = self.first.take()?;
            Some(first.first_opened().of_part())
        } else {
            None
        }
    }

    /// The error of an undecided result, if any operand was open.
    pub(crate) fn error(self) -> Option<EvalError> {
        let (first, _) = self.first?;
        let boolean = !self.unproven;
        if !self.several {
            return Some(first.boolean(boolean));
        }
        let several = undecided("a result that combines several comparisons");
        Some(several.opened_by(first).boolean(boolean))
    }
}

/// The refusal for a successor or initial state whose value is open
/// (`e`): which state it is depends on an equality TLA+ leaves unspecified.
pub(crate) fn state_identity(e: &EvalError) -> EvalError {
    EvalError::unsupported(format!(
        "state identity depends on an unspecified value: {}",
        e.message()
    ))
}

/// Whether `e` is an `unspecified-value` error.
pub(crate) fn is_unspecified(e: &EvalError) -> bool {
    e.message().starts_with("unspecified-value: ")
}

/// The refusal for a result the readings do not settle: `error` itself
/// when it is already the undecided refusal, else the undecided refusal
/// naming it.
pub(crate) fn undecided_after(error: &EvalError) -> EvalError {
    if error.message().starts_with(UNDECIDED) {
        return error.clone();
    }
    let inner = error
        .message()
        .strip_prefix("unspecified-value: ")
        .unwrap_or(error.message());
    undecided(&format!("an expression over an open value ({inner})"))
}

/// The least and greatest sizes of a set with the distinct, sorted elements
/// `xs`: exact for a built set; for an unbuilt literal (`unbuilt`), the size
/// of a greedy family of pairwise certainly distinct elements, and the
/// number of written ones.
///
/// Integers in ascending order are distinct, and there may be millions: they
/// are compared only with the other elements.
///
/// # Errors
/// The error of `poll`, which is called for each element and pair.
pub(crate) fn size_bounds(xs: &[Value], unbuilt: bool, poll: Poll<'_>) -> Result<(usize, usize)> {
    if !unbuilt {
        return Ok((xs.len(), xs.len()));
    }
    let meets = |x: &Value, set: &[&Value]| -> Result<bool> {
        poll()?;
        for y in set {
            poll()?;
            if !Kernel::quick_unequal(x, y) {
                return Ok(true);
            }
        }
        Ok(false)
    };
    let ascending = xs
        .iter()
        .filter(|x| matches!(x, Value::Int(_)))
        .is_sorted_by(|a, b| integers_ascend(a, b));
    let (integers, others): (Vec<&Value>, Vec<&Value>) = xs
        .iter()
        .partition(|x| ascending && matches!(x, Value::Int(_)));
    let mut apart: Vec<&Value> = Vec::new();
    for x in others {
        if !meets(x, &apart)? {
            apart.push(x);
        }
    }
    // The larger family of two: one keeps every integer, the other all of
    // `apart`.
    let mut with_integers = integers.len();
    for x in &apart {
        if !meets(x, &integers)? {
            with_integers += 1;
        }
    }
    let mut with_others = apart.len();
    for x in &integers {
        if !meets(x, &apart)? {
            with_others += 1;
        }
    }
    Ok((with_integers.max(with_others), xs.len()))
}

/// Whether `a` and `b` are inline integers with `a < b`.
fn integers_ascend(a: &Value, b: &Value) -> bool {
    matches!((a, b), (Value::Int(a), Value::Int(b)) if a < b)
}

/// The first of `elems` after `i` that `elems[i]` has to be compared with:
/// ascending integers differ from each other. `run` is the end of the
/// integers seen last.
fn after_integers<T: std::borrow::Borrow<Value>>(elems: &[T], i: usize, run: &mut usize) -> usize {
    if *run <= i {
        let pairs = elems[i..].windows(2);
        let more = pairs.take_while(|p| integers_ascend(p[0].borrow(), p[1].borrow()));
        *run = i + 1 + more.count();
    }
    *run
}

/// The `unspecified-value` error.
pub(crate) fn unspecified(text: &str) -> EvalError {
    EvalError::general(format!("unspecified-value: {text}"))
}

/// A cooperative stop check, polled every 64 kernel steps.
pub(crate) type Poll<'a> = &'a dyn Fn() -> Result<()>;

/// One kernel query.
pub(crate) struct Kernel<'a> {
    ctx: Ctx,
    atoms: Vec<(Value, Value)>,
    steps: usize,
    poll: Option<Poll<'a>>,
    /// The equalities the last [`Consistency::Depends`] names.
    unmet: Vec<(Value, Value)>,
    /// Whether a typed model value outside its type is an atom, not TLC's
    /// error ([`Self::for_set`]).
    typed_atoms: bool,
    /// Whether two parts are equal where that is certain: two values built
    /// from shared parts have 2^n paths to a pair of them.
    known: dive_value::walk::Known,
}

impl<'a> Kernel<'a> {
    pub(crate) fn new(ctx: Ctx) -> Self {
        Self {
            ctx,
            atoms: Vec::new(),
            steps: 0,
            poll: None,
            unmet: Vec::new(),
            typed_atoms: false,
            known: dive_value::walk::Known::new(),
        }
    }

    /// A query that polls `poll` as it works.
    pub(crate) fn with_poll(ctx: Ctx, poll: Poll<'a>) -> Self {
        Self {
            ctx,
            atoms: Vec::new(),
            steps: 0,
            poll: Some(poll),
            unmet: Vec::new(),
            typed_atoms: false,
            known: dive_value::walk::Known::new(),
        }
    }

    /// A query about whether two values are one element of a set or one point
    /// of a domain. The spec compares nothing there, so a typed model value
    /// against a value outside its type is open, at any depth, instead of
    /// TLC's error.
    fn for_set(ctx: Ctx) -> Self {
        let mut kernel = Self::new(ctx);
        kernel.typed_atoms = true;
        kernel
    }

    /// A query about an identification of this one's atoms, as
    /// [`Self::for_set`].
    fn within(&self) -> Self {
        Self {
            ctx: self.ctx,
            atoms: Vec::new(),
            steps: 0,
            poll: self.poll,
            unmet: Vec::new(),
            typed_atoms: true,
            known: dive_value::walk::Known::new(),
        }
    }

    fn step(&mut self) -> Result<()> {
        self.steps += 1;
        if self.steps > STEP_BOUND {
            return Err(undecided("a comparison this large"));
        }
        if self.steps.is_multiple_of(64)
            && let Some(poll) = self.poll
        {
            poll()?;
        }
        Ok(())
    }

    /// Polls for the `i`-th of many elements.
    fn poll_at(&self, i: usize) -> Result<()> {
        match self.poll {
            Some(poll) if i % 1024 == 1023 => poll(),
            _ => Ok(()),
        }
    }

    fn atom(&mut self, a: &Value, b: &Value) -> Form {
        // A query of more than 63 atoms is left undecided, so that a repeated
        // one need not be found.
        let known = if self.atoms.len() > 63 {
            &[]
        } else {
            self.atoms.as_slice()
        };
        let found = known
            .iter()
            .position(|(x, y)| (same(x, a) && same(y, b)) || (same(x, b) && same(y, a)));
        let i = found.unwrap_or_else(|| {
            self.atoms.push((a.clone(), b.clone()));
            self.atoms.len() - 1
        });
        Form::Atom(i)
    }

    /// The elements of an explicit finite set.
    fn elements(&self, v: &Value) -> Result<Vec<Value>> {
        let Value::Set(s) = v else {
            return Err(EvalError::bug("elements of a non-set"));
        };
        if let Some(elems) = crate::tla_cmp::unbuilt_raw(s) {
            return Ok(elems.to_vec());
        }
        match s.kind() {
            SetKind::Enum | SetKind::Raw => Ok(s.elements(self.ctx)?.to_vec()),
            SetKind::Interval if s.size(self.ctx)? <= 1 << 16 => Ok(s.elements(self.ctx)?.to_vec()),
            _ => Err(undecided("a comparison with a symbolic set")),
        }
    }

    /// Whether `x` is `s` or a member of `s` through a chain of set
    /// memberships (not through functions).
    fn reaches(&mut self, s: &Value, x: &Value, depth: u8) -> Result<bool> {
        self.step()?;
        let Value::Set(set) = s else {
            return Ok(false);
        };
        if depth == 64 {
            return Ok(false);
        }
        if let Some(elems) = crate::tla_cmp::unbuilt_raw(set) {
            for e in elems {
                if same(e, x) || self.reaches(e, x, depth + 1)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        match set.kind() {
            SetKind::Enum | SetKind::Raw => {
                for e in set.elements(self.ctx)?.iter() {
                    if same(e, x) || self.reaches(e, x, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            SetKind::Interval => {
                let (Some((lo, hi)), Some(i)) = (set.as_interval(), x.as_int()) else {
                    return Ok(false);
                };
                Ok(lo <= &i && &i <= hi)
            }
            _ => Ok(false),
        }
    }

    /// `a = b`.
    ///
    /// # Errors
    /// TLC's error for a typed model value outside its type, a refusal for
    /// a symbolic operand or the step bound.
    pub(crate) fn eq(&mut self, a: &Value, b: &Value) -> Result<Form> {
        self.step()?;
        if let Some(same) = self.known.get(a, b) {
            return Ok(Form::of(same));
        }
        let form = self.eq_parts(a, b)?;
        if let Some(same) = form.constant() {
            self.known.keep(a, b, same);
        }
        Ok(form)
    }

    fn eq_parts(&mut self, a: &Value, b: &Value) -> Result<Form> {
        if a == b {
            return Ok(Form::T);
        }
        if self.typed_atoms && outside_type(a, b) {
            return Ok(self.atom(a, b));
        }
        if reading_joins(a, b) {
            return Ok(Form::T);
        }
        if matches!(a, Value::Model(_)) || matches!(b, Value::Model(_)) {
            // An untyped one differs from every other value, also from a set
            // whose size is open.
            return Ok(
                if !Self::quick_unequal(a, b) && tlc::equals(a, b, self.ctx)? {
                    Form::T
                } else {
                    Form::F
                },
            );
        }
        let (ca, cb) = (class(a), class(b));
        match (ca, cb) {
            _ if ca == cb && scalar(ca) => Ok(Form::F),
            (Class::Set, Class::Set) => self.set_eq(a, b),
            (Class::Fcn, Class::Fcn) => self.fcn_eq(a, b),
            (Class::Str, Class::Fcn) => Ok(self.str_fcn(a, b)),
            (Class::Fcn, Class::Str) => Ok(self.str_fcn(b, a)),
            _ => {
                if self.reaches(a, b, 0)? || self.reaches(b, a, 0)? {
                    return Ok(Form::F);
                }
                Ok(self.atom(a, b))
            }
        }
    }

    fn str_fcn(&mut self, s: &Value, f: &Value) -> Form {
        let (Value::Str(text), Value::Fcn(g)) = (s, f) else {
            return Form::F;
        };
        let len = text.as_str().chars().count();
        match (len == g.len(), len) {
            (false, _) => Form::F,
            (true, 0) => Form::T,
            (true, _) => self.atom(s, f),
        }
    }

    /// A cheap proof that `x` and `y` differ.
    #[allow(
        clippy::many_single_char_names,
        reason = "operand names as in the semantics"
    )]
    pub(crate) fn quick_unequal(x: &Value, y: &Value) -> bool {
        if x == y {
            return false;
        }
        let (cx, cy) = (class(x), class(y));
        if cx == cy && scalar(cx) {
            return true;
        }
        if (cx == Class::Model || cy == Class::Model) && !outside_type(x, y) {
            return true;
        }
        match (x, y) {
            (Value::Fcn(f), Value::Fcn(g)) => {
                if f.len() != g.len() {
                    return true;
                }
                match (f.as_tuple(), g.as_tuple()) {
                    (Some(_), Some(_)) => false,
                    _ => match (f.as_record(), g.as_record()) {
                        (Some(r), Some(q)) => {
                            r.len() != q.len() || r.iter().zip(q).any(|((a, _), (b, _))| a != b)
                        }
                        _ => false,
                    },
                }
            }
            (Value::Set(s), Value::Set(t)) => {
                let explicit = |k: SetKind| matches!(k, SetKind::Enum);
                explicit(s.kind())
                    && explicit(t.kind())
                    && s.stored_elements().map(<[Value]>::len)
                        != t.stored_elements().map(<[Value]>::len)
            }
            _ => false,
        }
    }

    /// `x \in elems`, each element compared through the kernel.
    pub(crate) fn member(&mut self, x: &Value, elems: &[Value]) -> Result<Form> {
        crate::tla_cmp::note_read(elems.len());
        let mut parts = Vec::new();
        for (i, e) in elems.iter().enumerate() {
            self.poll_at(i)?;
            if Self::quick_unequal(x, e) {
                continue;
            }
            let f = self.eq(x, e)?;
            if f == Form::T {
                return Ok(Form::T);
            }
            parts.push(f);
        }
        Ok(Form::or(parts))
    }

    /// [`Self::member`] for the sorted elements `elems` of a set, none of
    /// which is `x` itself. The order keeps the values of a scalar kind
    /// together. Those of `x`'s own kind differ from it. Each
    /// scalar of another kind is one open equality, so more of them than a
    /// query may have ([`ATOM_BOUND`], or 63 under a reading) leave it
    /// undecided whatever the rest of them are.
    pub(crate) fn member_sorted(&mut self, x: &Value, elems: &[Value]) -> Result<Form> {
        const DECIDING: usize = 64;
        let kind = class(x);
        if !scalar(kind) {
            return self.member(x, elems);
        }
        let mut parts = Vec::new();
        let mut rest = elems;
        while let Some(first) = rest.first() {
            let of = class(first);
            let run = if scalar(of) {
                rest.partition_point(|e| class(e) == of)
            } else {
                rest.iter().take_while(|e| !scalar(class(e))).count()
            };
            let (values, after) = rest.split_at(run.max(1));
            rest = after;
            let read = if of == kind {
                0
            } else if scalar(of) {
                values.len().min(DECIDING)
            } else {
                values.len()
            };
            match self.member(x, &values[..read])? {
                Form::T => return Ok(Form::T),
                form => parts.push(form),
            }
        }
        Ok(Form::or(parts))
    }

    fn set_eq(&mut self, a: &Value, b: &Value) -> Result<Form> {
        let (xs, ys) = (self.elements(a)?, self.elements(b)?);
        let unbuilt =
            |v: &Value| matches!(v, Value::Set(s) if crate::tla_cmp::unbuilt_raw(s).is_some());
        let (ua, ub) = (unbuilt(a), unbuilt(b));
        if !ua && !ub && xs.len() != ys.len() {
            return Ok(Form::F);
        }
        // An unbuilt literal's size lies between its certainly distinct
        // elements and its written ones.
        let at = std::cell::Cell::new(0);
        let poll = || {
            at.set(at.get() + 1);
            self.poll_at(at.get())
        };
        let (la, ha) = size_bounds(&xs, ua, &poll)?;
        let (lb, hb) = size_bounds(&ys, ub, &poll)?;
        if ha < lb || hb < la {
            return Ok(Form::F);
        }
        // A literal that holds an unbuilt one stays unbuilt itself, though its
        // own elements may all differ. Then its size is the written one, as in
        // Core, which builds it.
        if (ua || ub) && xs.len() != ys.len() && !reading_active() {
            let exact = |v: &[Value], unbuilt: bool| {
                if !unbuilt {
                    return Ok(true);
                }
                match check_identity(v, self.ctx, &poll) {
                    Err(error) if error.interruption().is_some() => Err(error),
                    answer => Ok(matches!(answer, Ok(None))),
                }
            };
            if exact(&xs, ua)? && exact(&ys, ub)? {
                return Ok(Form::F);
            }
        }
        let order = self.ctx.order;
        let mut parts = Vec::new();
        for (from, into) in [(&xs, &ys), (&ys, &xs)] {
            for (i, x) in from.iter().enumerate() {
                self.poll_at(i)?;
                if into.binary_search_by(|e| e.cmp_with(x, order)).is_ok() {
                    continue;
                }
                let f = self.member(x, into)?;
                if f == Form::F {
                    return Ok(Form::F);
                }
                parts.push(f);
            }
        }
        Ok(Form::and(parts))
    }

    #[allow(
        clippy::many_single_char_names,
        reason = "operand names as in the semantics"
    )]
    fn fcn_eq(&mut self, a: &Value, b: &Value) -> Result<Form> {
        let (Value::Fcn(f), Value::Fcn(g)) = (a, b) else {
            return Ok(Form::F);
        };
        if f.len() != g.len() {
            return Ok(Form::F);
        }
        // Keys of one domain are all distinct, so when each key of `a` is a
        // key of `b`, the domains are equal and the points correspond.
        if let (Some(x), Some(y)) = (f.as_tuple(), g.as_tuple()) {
            let mut parts = Vec::new();
            for (v, w) in x.iter().zip(y) {
                let form = self.eq(v, w)?;
                if form == Form::F {
                    return Ok(Form::F);
                }
                parts.push(form);
            }
            return Ok(Form::and(parts));
        }
        if f.iter().all(|(k, _)| g.apply(&k).is_some()) {
            let mut parts = Vec::new();
            for (k, v) in f.iter() {
                let Some(w) = g.apply(&k) else {
                    return Err(EvalError::bug("a key vanished from a function"));
                };
                let form = self.eq(v, w)?;
                if form == Form::F {
                    return Ok(Form::F);
                }
                parts.push(form);
            }
            return Ok(Form::and(parts));
        }
        let fa: Vec<(Value, Value)> = f.iter().map(|(k, v)| (k, v.clone())).collect();
        let fb: Vec<(Value, Value)> = g.iter().map(|(k, v)| (k, v.clone())).collect();
        let mut keys = vec![vec![Form::F; fb.len()]; fa.len()];
        for (i, (x, _)) in fa.iter().enumerate() {
            for (j, (y, _)) in fb.iter().enumerate() {
                if !Self::quick_unequal(x, y) {
                    keys[i][j] = self.eq(x, y)?;
                }
            }
        }
        let mut parts = Vec::new();
        for row in &keys {
            let form = Form::or(row.clone());
            if form == Form::F {
                return Ok(Form::F);
            }
            parts.push(form);
        }
        for j in 0..fb.len() {
            let form = Form::or(keys.iter().map(|row| row[j].clone()).collect());
            if form == Form::F {
                return Ok(Form::F);
            }
            parts.push(form);
        }
        for (i, (_, v)) in fa.iter().enumerate() {
            for (j, (_, w)) in fb.iter().enumerate() {
                let k = std::mem::replace(&mut keys[i][j], Form::F);
                if k == Form::F {
                    continue;
                }
                let point = self.eq(v, w)?;
                let form = Form::or(vec![k.negate(), point]);
                if form == Form::F {
                    return Ok(Form::F);
                }
                parts.push(form);
            }
        }
        Ok(Form::and(parts))
    }

    /// Settles a formula over this query's atoms.
    ///
    /// # Errors
    /// `undecided-unspecified-dependence` past [`ATOM_BOUND`] atoms or when
    /// only identifications of unknown consistency change the answer.
    pub(crate) fn resolve(&mut self, f: &Form, what: &str) -> Result<Resolved> {
        if let Some(b) = f.constant() {
            return Ok(Resolved::Bool(b));
        }
        if reading_active() {
            // The reading decides every atom the formula meets.
            if self.atoms.len() > 63 {
                return Err(undecided(what));
            }
            let mut assign = 0u64;
            for (i, (a, b)) in self.atoms.clone().iter().enumerate() {
                if decide(self.ctx, a, b)? {
                    assign |= 1 << i;
                }
            }
            return Ok(Resolved::Bool(f.holds(assign)));
        }
        loop {
            let n = self.atoms.len();
            if n > ATOM_BOUND {
                return Err(undecided(what));
            }
            let (mut yes, mut no) = (None, None);
            let (mut maybe_yes, mut maybe_no) = (false, false);
            let mut unmet = Vec::new();
            for assign in 0..1u64 << n {
                let value = f.holds(assign);
                match self.consistency(assign)? {
                    Consistency::Inconsistent => continue,
                    Consistency::Consistent => {
                        let seen = if value { &mut yes } else { &mut no };
                        seen.get_or_insert(assign);
                        continue;
                    }
                    Consistency::Depends => unmet.append(&mut self.unmet),
                    Consistency::Unknown => {}
                }
                if value {
                    maybe_yes = true;
                } else {
                    maybe_no = true;
                }
            }
            match (yes, no) {
                (Some(yes), Some(no)) => return Ok(Resolved::Unspecified { yes, no }),
                (Some(_), None) if !maybe_no => return Ok(Resolved::Bool(true)),
                (None, Some(_)) if !maybe_yes => return Ok(Resolved::Bool(false)),
                _ if unmet.is_empty() => return Err(undecided(what)),
                // Decide those equalities too.
                _ => {
                    for (a, b) in unmet {
                        self.atom(&a, &b);
                    }
                }
            }
        }
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one check per axiom a model must satisfy"
    )]
    fn consistency(&mut self, assign: u64) -> Result<Consistency> {
        self.unmet.clear();
        let mut nodes: Vec<Value> = Vec::new();
        let index = |v: &Value, nodes: &mut Vec<Value>| {
            nodes.iter().position(|n| same(n, v)).unwrap_or_else(|| {
                nodes.push(v.clone());
                nodes.len() - 1
            })
        };
        let ends: Vec<(usize, usize)> = self
            .atoms
            .clone()
            .iter()
            .map(|(a, b)| (index(a, &mut nodes), index(b, &mut nodes)))
            .collect();
        let mut parent: Vec<usize> = (0..nodes.len()).collect();
        for (i, &(a, b)) in ends.iter().enumerate() {
            if (assign >> i) & 1 == 1 {
                let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
                parent[ra] = rb;
            }
        }
        let mut unknown = self.extensionality(&nodes, &ends, assign, &mut parent)?;
        for (i, &(a, b)) in ends.iter().enumerate() {
            if (assign >> i) & 1 == 0 && find(&mut parent, a) == find(&mut parent, b) {
                return Ok(Consistency::Inconsistent);
            }
        }
        // The checks below see the members of explicit sets only; a model
        // for an identification with any other set is not shown.
        let explicit = |v: &Value| match v {
            Value::Set(s) => {
                crate::tla_cmp::unbuilt_raw(s).is_some()
                    || matches!(s.kind(), SetKind::Enum | SetKind::Raw | SetKind::Interval)
            }
            _ => true,
        };
        if !nodes.iter().all(explicit) {
            unknown = true;
        }
        for i in 0..nodes.len() {
            for j in i + 1..nodes.len() {
                if find(&mut parent, i) != find(&mut parent, j)
                    || ends.iter().any(|&p| p == (i, j) || p == (j, i))
                {
                    continue;
                }
                let mut sub = self.within();
                let f = sub.eq(&nodes[i], &nodes[j])?;
                if sub.atoms.len() > 63 {
                    unknown = true;
                    continue;
                }
                match Self::under(&f, &sub.atoms, &nodes, &ends, assign, &mut parent) {
                    Ok(true) => {}
                    Ok(false) => return Ok(Consistency::Inconsistent),
                    Err(unmet) => self.unmet.extend(unmet),
                }
            }
        }
        let mut edges = vec![Vec::new(); nodes.len()];
        for i in 0..nodes.len() {
            if class(&nodes[i]) != Class::Set {
                continue;
            }
            for j in 0..nodes.len() {
                let (n, m) = (nodes[i].clone(), nodes[j].clone());
                if self.reaches(&n, &m, 0)? {
                    let (ri, rj) = (find(&mut parent, i), find(&mut parent, j));
                    edges[ri].push(rj);
                }
            }
        }
        // A member that is no end point is in the class of an end point that
        // the identification makes equal to it. Only a class that joins a set
        // to another value closes a cycle that the values as written do not
        // have.
        let mut joined = vec![false; nodes.len()];
        for i in 0..nodes.len() {
            let root = find(&mut parent, i);
            joined[root] |= root != i;
        }
        let inner = if joined.contains(&true) {
            self.inner(&nodes)?
        } else {
            Vec::new()
        };
        for e in inner {
            for j in 0..nodes.len() {
                if !joined[find(&mut parent, j)] || Self::quick_unequal(&e, &nodes[j]) {
                    continue;
                }
                let mut sub = self.within();
                let f = sub.eq(&e, &nodes[j])?;
                if sub.atoms.len() > 63
                    || Self::under(&f, &sub.atoms, &nodes, &ends, assign, &mut parent) != Ok(true)
                {
                    continue;
                }
                let rj = find(&mut parent, j);
                for i in 0..nodes.len() {
                    if self.reaches(&nodes[i], &e, 0)? {
                        edges[find(&mut parent, i)].push(rj);
                    }
                }
                break;
            }
        }
        let mut state = vec![0u8; nodes.len()];
        for i in 0..nodes.len() {
            if state[i] == 0 && cyclic(&edges, &mut state, i) {
                return Ok(Consistency::Inconsistent);
            }
        }
        Ok(if !self.unmet.is_empty() {
            Consistency::Depends
        } else if unknown {
            Consistency::Unknown
        } else {
            Consistency::Consistent
        })
    }

    /// The atoms' end points that the identification `assign`, closed
    /// under extensionality, puts in a class of more than one member.
    fn identified(&mut self, assign: u64) -> Result<Vec<Vec<Value>>> {
        let mut nodes: Vec<Value> = Vec::new();
        for (a, b) in &self.atoms {
            for v in [a, b] {
                if !nodes.iter().any(|n| same(n, v)) {
                    nodes.push(v.clone());
                }
            }
        }
        let mut parent: Vec<usize> = (0..nodes.len()).collect();
        let at = |v: &Value| nodes.iter().position(|n| same(n, v)).unwrap_or(0);
        let ends: Vec<(usize, usize)> = self.atoms.iter().map(|(a, b)| (at(a), at(b))).collect();
        for (i, &(a, b)) in ends.iter().enumerate() {
            if (assign >> i) & 1 == 1 {
                let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
                parent[ra] = rb;
            }
        }
        self.extensionality(&nodes, &ends, assign, &mut parent)?;
        let roots: Vec<usize> = (0..nodes.len()).map(|i| find(&mut parent, i)).collect();
        let mut groups: Vec<(usize, Vec<Value>)> = Vec::new();
        for (i, n) in nodes.into_iter().enumerate() {
            match groups.iter_mut().find(|(r, _)| *r == roots[i]) {
                Some((_, members)) => members.push(n),
                None => groups.push((roots[i], vec![n])),
            }
        }
        Ok(groups
            .into_iter()
            .filter(|(_, members)| members.len() > 1)
            .map(|(_, members)| members)
            .collect())
    }

    /// The sets and functions inside the sets `nodes` that are not among
    /// `nodes`, through set memberships: [`INNER_BOUND`] of them at most.
    fn inner(&mut self, nodes: &[Value]) -> Result<Vec<Value>> {
        let mut found: Vec<Value> = Vec::new();
        let mut open: Vec<Value> = nodes.to_vec();
        while let Some(s) = open.pop() {
            let Value::Set(set) = &s else {
                continue;
            };
            if crate::tla_cmp::unbuilt_raw(set).is_none()
                && !matches!(set.kind(), SetKind::Enum | SetKind::Raw)
            {
                continue;
            }
            for e in self.elements(&s)? {
                self.step()?;
                if !matches!(class(&e), Class::Set | Class::Fcn)
                    || nodes.iter().chain(&found).any(|n| same(n, &e))
                {
                    continue;
                }
                if found.len() == INNER_BOUND {
                    return Ok(found);
                }
                found.push(e.clone());
                open.push(e);
            }
        }
        Ok(found)
    }

    /// Whether `x = y` under the identification `assign` with the classes in
    /// `parent`: known when both are in one class, or when their classes hold
    /// two values that a decided atom or the kinds keep apart.
    fn known(
        x: &Value,
        y: &Value,
        nodes: &[Value],
        ends: &[(usize, usize)],
        assign: u64,
        parent: &mut [usize],
    ) -> Option<bool> {
        let class_of = |v: &Value, parent: &mut [usize]| {
            let at = nodes.iter().position(|n| same(n, v))?;
            let root = find(parent, at);
            Some(
                (0..nodes.len())
                    .filter(|&i| find(parent, i) == root)
                    .collect::<Vec<_>>(),
            )
        };
        let (xs, ys) = (class_of(x, parent), class_of(y, parent));
        if let (Some(xs), Some(ys)) = (&xs, &ys) {
            if xs.first() == ys.first() {
                return Some(true);
            }
            let apart = ends.iter().enumerate().any(|(i, (a, b))| {
                (assign >> i) & 1 == 0
                    && ((xs.contains(a) && ys.contains(b)) || (xs.contains(b) && ys.contains(a)))
            });
            if apart {
                return Some(false);
            }
        }
        let members = |class: Option<Vec<usize>>, v: &Value| {
            class.map_or_else(
                || vec![v.clone()],
                |c| c.into_iter().map(|i| nodes[i].clone()).collect(),
            )
        };
        let (xs, ys) = (members(xs, x), members(ys, y));
        xs.iter()
            .any(|m| ys.iter().any(|n| Self::quick_unequal(m, n)))
            .then_some(false)
    }

    /// The value of `f`, a comparison of two values whose atoms are `atoms`,
    /// under the identification `assign`: `Err` with the atoms it depends on
    /// that the identification does not decide.
    #[allow(clippy::type_complexity, reason = "a value, or the atoms it takes")]
    fn under(
        f: &Form,
        atoms: &[(Value, Value)],
        nodes: &[Value],
        ends: &[(usize, usize)],
        assign: u64,
        parent: &mut [usize],
    ) -> std::result::Result<bool, Vec<(Value, Value)>> {
        let (mut value, mut known) = (0u64, 0u64);
        let mut unmet = Vec::new();
        for (s, (x, y)) in atoms.iter().enumerate() {
            match Self::known(x, y, nodes, ends, assign, parent) {
                Some(same) if s < 64 => {
                    known |= 1 << s;
                    value |= u64::from(same) << s;
                }
                Some(_) => {}
                None => unmet.push((x.clone(), y.clone())),
            }
        }
        f.holds_known(value, known).ok_or(unmet)
    }

    /// Extensionality: merges the classes of two sets, or two functions,
    /// that the identification in `parent` makes equal, until none is left
    /// (`{TRUE} = {1}` once `TRUE = 1`). Returns whether some comparison
    /// reached a compound outside the atoms, which leaves consistency
    /// unknown.
    fn extensionality(
        &mut self,
        nodes: &[Value],
        ends: &[(usize, usize)],
        assign: u64,
        parent: &mut [usize],
    ) -> Result<bool> {
        let compound = |v: &Value| matches!(v, Value::Set(_) | Value::Fcn(_));
        let outside = |v: &Value| compound(v) && !nodes.iter().any(|n| same(n, v));
        let mut unknown = false;
        loop {
            let mut merged = false;
            for i in 0..nodes.len() {
                for j in i + 1..nodes.len() {
                    if find(parent, i) == find(parent, j) {
                        continue;
                    }
                    let (ci, cj) = (class(&nodes[i]), class(&nodes[j]));
                    if ci != cj || !matches!(ci, Class::Set | Class::Fcn) {
                        continue;
                    }
                    self.step()?;
                    let mut sub = self.within();
                    let f = sub.eq(&nodes[i], &nodes[j])?;
                    if sub.atoms.len() > 63 {
                        unknown = true;
                        continue;
                    }
                    let holds = match Self::under(&f, &sub.atoms, nodes, ends, assign, parent) {
                        Ok(holds) => holds,
                        // A compound outside the atoms may equal one of them
                        // through its parts.
                        Err(unmet) if unmet.iter().any(|(x, y)| outside(x) || outside(y)) => {
                            unknown = true;
                            false
                        }
                        Err(unmet) => {
                            // An equality nothing asks for is taken as FALSE.
                            // A pair that this makes equal depends on it.
                            let mut same = 0u64;
                            for (s, (x, y)) in sub.atoms.iter().enumerate() {
                                if Self::known(x, y, nodes, ends, assign, parent) == Some(true) {
                                    same |= 1 << s;
                                }
                            }
                            if f.holds(same) {
                                self.unmet.extend(unmet);
                            }
                            false
                        }
                    };
                    if holds {
                        let (ri, rj) = (find(parent, i), find(parent, j));
                        parent[ri] = rj;
                        merged = true;
                    }
                }
            }
            if !merged {
                return Ok(unknown);
            }
        }
    }

    /// The identification `assign` in words.
    pub(crate) fn describe(&self, assign: u64) -> String {
        let show = |v: &Value| dive_value::print::to_tlc_string(v, self.ctx).unwrap_or_default();
        let equal: Vec<String> = self
            .atoms
            .iter()
            .enumerate()
            .filter(|&(i, _)| (assign >> i) & 1 == 1)
            .map(|(_, (a, b))| format!("{} = {}", show(a), show(b)))
            .collect();
        if equal.is_empty() {
            self.atoms
                .iter()
                .map(|(a, b)| format!("{} # {}", show(a), show(b)))
                .collect::<Vec<_>>()
                .join(" and ")
        } else {
            equal.join(" and ")
        }
    }
}

fn find(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

fn cyclic(edges: &[Vec<usize>], state: &mut [u8], i: usize) -> bool {
    state[i] = 1;
    for &j in &edges[i] {
        if state[j] == 1 || (state[j] == 0 && cyclic(edges, state, j)) {
            return true;
        }
    }
    state[i] = 2;
    false
}

/// A value as TLC prints it, for messages.
pub(crate) fn show(v: &Value, ctx: Ctx) -> String {
    dive_value::print::message_text(v, ctx).unwrap_or_else(|_| v.kind_name().to_owned())
}

/// Settles `form` about `what` into a Boolean or the `unspecified-value`
/// error.
///
/// # Errors
/// `unspecified-value`, or a refusal when the kernel cannot decide.
pub(crate) fn settle(kernel: &mut Kernel, form: &Form, what: &dyn Fn() -> String) -> Result<bool> {
    if let Some(b) = form.constant() {
        return Ok(b);
    }
    let text = what();
    match kernel.resolve(form, &text)? {
        Resolved::Bool(b) => Ok(b),
        Resolved::Unspecified { yes, no } => Err(unspecified(&format!(
            "{text} is TRUE if {} and FALSE if {}; TLA+ does not say which",
            kernel.describe(yes),
            kernel.describe(no)
        ))),
    }
}

/// The prefix of the undecided refusal's message.
const UNDECIDED: &str = "undecided-unspecified-dependence: ";

/// A reading in progress: the open equalities one run of a judgment has
/// met, in order, and how it decided them (see [`dive_value::readings`]).
struct Reading {
    /// Names the run among all of this process.
    run: u64,
    prefix: Vec<bool>,
    atoms: Vec<(Value, Value)>,
    decisions: Vec<(bool, bool)>,
    unknown: bool,
    dead: bool,
    /// The values in a class of more than one member under the decisions.
    identified: Vec<Value>,
    /// Those classes.
    classes: Vec<Vec<Value>>,
    /// What the run assumed beyond its decisions ([`assume_beyond`]).
    assumed: Vec<String>,
    /// The values the run assumed are no integer ([`assume_no_integer`]):
    /// a later decision that identifies one with an integer is
    /// inconsistent with the run.
    no_integers: Vec<Value>,
    /// The values the run assumed are of no kind ([`assume_apart`]), as
    /// `no_integers` for functions (and strings) or sets.
    apart: Vec<(Value, Apart)>,
}

/// A kind of value a run may assume a value is not ([`assume_apart`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Apart {
    /// No function, and so no string.
    Function,
    /// No set.
    Set,
}

thread_local! {
    /// The reading the current run assumes.
    static READING: std::cell::RefCell<Option<Reading>> =
        const { std::cell::RefCell::new(None) };
}

/// Whether a judgment is being evaluated under an assumed reading.
pub(crate) fn reading_active() -> bool {
    READING.with(|r| r.borrow().is_some())
}

/// The run under an assumed reading that this thread is in, or zero.
pub(crate) fn reading_run() -> u64 {
    READING.with(|r| r.borrow().as_ref().map_or(0, |st| st.run))
}

/// Runs `work` with no reading assumed, for an answer that must not depend on
/// the reading being run.
pub(crate) fn without_reading<T>(work: impl FnOnce() -> T) -> T {
    let outside = READING.with(|r| r.borrow_mut().take());
    let result = work();
    READING.with(|r| *r.borrow_mut() = outside);
    result
}

/// Starts a run under the reading that `prefix` begins.
pub(crate) fn begin_reading(prefix: &[bool]) {
    static RUNS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let run = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    READING.with(|r| {
        *r.borrow_mut() = Some(Reading {
            run,
            prefix: prefix.to_vec(),
            atoms: Vec::new(),
            decisions: Vec::new(),
            unknown: false,
            dead: false,
            identified: Vec::new(),
            classes: Vec::new(),
            assumed: Vec::new(),
            no_integers: Vec::new(),
            apart: Vec::new(),
        });
    });
}

/// What a finished run decided: its decisions, whether they were all
/// shown consistent, whether the reading is inconsistent, whether the run
/// assumed more than its decisions, and the reading in words.
pub(crate) fn end_reading(
    ctx: Ctx,
) -> (
    Vec<(bool, bool)>,
    dive_value::readings::Realizable,
    bool,
    bool,
    String,
) {
    use dive_value::readings::Realizable;
    let Some(st) = READING.with(|r| r.borrow_mut().take()) else {
        return (Vec::new(), Realizable::Unknown, true, false, String::new());
    };
    let parts: Vec<String> = st
        .atoms
        .iter()
        .zip(&st.decisions)
        .map(|((a, b), &(same, _))| {
            format!(
                "{} {} {}",
                show(a, ctx),
                if same { "=" } else { "#" },
                show(b, ctx)
            )
        })
        .chain(st.assumed.iter().cloned())
        .collect();
    let realizable = if st.unknown {
        Realizable::Unknown
    } else {
        Realizable::Shown
    };
    let partial = !st.assumed.is_empty();
    (
        st.decisions,
        realizable,
        st.dead,
        partial,
        parts.join(" and "),
    )
}

/// The number of decisions the current run has taken.
pub(crate) fn decision_count() -> usize {
    READING.with(|r| r.borrow().as_ref().map_or(0, |st| st.decisions.len()))
}

/// Whether some decision the current run took after its first `before` was
/// free, its other value consistent too; `false` when every one was forced
/// or none was taken.
pub(crate) fn free_since(before: usize) -> bool {
    READING.with(|r| {
        r.borrow().as_ref().is_some_and(|st| {
            st.decisions
                .get(before..)
                .is_some_and(|d| d.iter().any(|&(_, branch)| branch))
        })
    })
}

/// Whether the current run already assumed `what` ([`assume_beyond`]).
pub(crate) fn assumed(what: &str) -> bool {
    READING.with(|r| {
        r.borrow()
            .as_ref()
            .is_some_and(|st| st.assumed.iter().any(|a| a == what))
    })
}

/// Records that the current run assumes `what` (in words) beyond its
/// decisions, standing for readings it does not explore; such a run can
/// witness an unspecified value but never an agreement
/// ([`dive_value::readings::Leaf::partial`]).
pub(crate) fn assume_beyond(what: String) {
    READING.with(|r| {
        if let Some(st) = r.borrow_mut().as_mut() {
            st.assumed.push(what);
        }
    });
}

/// Records that the current run assumes `x` is no integer, in words
/// `what` ([`assume_beyond`]), so that later decisions keep to it.
pub(crate) fn assume_no_integer(x: &Value, what: String) {
    READING.with(|r| {
        if let Some(st) = r.borrow_mut().as_mut() {
            st.no_integers.push(x.clone());
        }
    });
    assume_beyond(what);
}

/// Records that the current run assumes `x` is no value of the kind
/// `kind`, in words `what` ([`assume_beyond`]), so that later decisions
/// keep to it. Core keeps the same.
pub(crate) fn assume_apart(x: &Value, kind: Apart, what: String) {
    READING.with(|r| {
        if let Some(st) = r.borrow_mut().as_mut() {
            st.apart.push((x.clone(), kind));
        }
    });
    assume_beyond(what);
}

/// Whether the identification `assign` keeps every value the run assumed
/// is no integer apart from the integers, and every value it assumed is
/// of no kind ([`assume_apart`]) apart from the values of that kind.
fn keeps_no_integers(kernel: &mut Kernel<'_>, st: &Reading, assign: u64) -> Consistency {
    if st.no_integers.is_empty() && st.apart.is_empty() {
        return Consistency::Consistent;
    }
    let Ok(classes) = kernel.identified(assign) else {
        return Consistency::Unknown;
    };
    let of_kind = |m: &Value, kind: Apart| {
        matches!(
            (m, kind),
            (Value::Fcn(_) | Value::Str(_), Apart::Function) | (Value::Set(_), Apart::Set)
        )
    };
    let broken = classes.iter().any(|c| {
        (c.iter()
            .any(|m| matches!(m, Value::Int(_) | Value::BigInt(_)))
            && c.iter().any(|m| st.no_integers.contains(m)))
            || st
                .apart
                .iter()
                .any(|(x, kind)| c.iter().any(|m| m == x) && c.iter().any(|m| of_kind(m, *kind)))
    });
    if broken {
        Consistency::Inconsistent
    } else {
        Consistency::Consistent
    }
}

/// The current reading's decision on the atom `a = b`.
fn decide(ctx: Ctx, a: &Value, b: &Value) -> Result<bool> {
    let Some(mut st) = READING.with(|r| r.borrow_mut().take()) else {
        return Err(EvalError::bug("a reading decision outside a reading"));
    };
    let r = decide_in(ctx, &mut st, a, b);
    READING.with(|r| *r.borrow_mut() = Some(st));
    r
}

fn decide_in(ctx: Ctx, st: &mut Reading, a: &Value, b: &Value) -> Result<bool> {
    if st.dead {
        return Err(undecided("an inconsistent reading"));
    }
    if let Some(i) = st
        .atoms
        .iter()
        .position(|(x, y)| (same(x, a) && same(y, b)) || (same(x, b) && same(y, a)))
    {
        return Ok(st.decisions[i].0);
    }
    if st.atoms.len() == dive_value::readings::ATOM_BOUND {
        st.unknown = true;
        return Err(undecided(
            "a judgment over this many unspecified equalities",
        ));
    }
    st.atoms.push((a.clone(), b.clone()));
    let i = st.atoms.len() - 1;
    let mut base = 0u64;
    for (j, &(same, _)) in st.decisions.iter().enumerate() {
        if same {
            base |= 1 << j;
        }
    }
    let mut kernel = Kernel {
        ctx,
        atoms: st.atoms.clone(),
        steps: 0,
        poll: None,
        unmet: Vec::new(),
        typed_atoms: false,
        known: dive_value::walk::Known::new(),
    };
    let checked = kernel.consistency(base).and_then(|off| {
        let unmet = std::mem::take(&mut kernel.unmet);
        let on = kernel.consistency(base | 1 << i)?;
        Ok((off, on, unmet))
    });
    let on_unmet = std::mem::take(&mut kernel.unmet);
    // A check that fails proves nothing: both decisions stay possible and
    // the run is never shown realizable, so it cannot witness a difference
    // and, differing from another, keeps the readings undecided. Only a
    // proven inconsistency drops a reading (ADR 0172).
    let (off, on, off_unmet) =
        checked.unwrap_or((Consistency::Unknown, Consistency::Unknown, Vec::new()));
    let mut assumed_open = false;
    // A value the run assumed is no integer stays apart from the integers.
    let on = match (on, keeps_no_integers(&mut kernel, st, base | 1 << i)) {
        (Consistency::Inconsistent, _) | (_, Consistency::Inconsistent) => {
            Consistency::Inconsistent
        }
        (on, Consistency::Unknown) => {
            assumed_open = true;
            on
        }
        (on, _) => on,
    };
    let possible = |c: Consistency| c != Consistency::Inconsistent;
    let same = match st.prefix.get(i) {
        Some(&v) => v,
        None => !possible(off) && possible(on),
    };
    let c = if same { on } else { off };
    st.decisions.push((same, possible(off) && possible(on)));
    match c {
        Consistency::Inconsistent => {
            st.dead = true;
            return Err(undecided("an inconsistent reading"));
        }
        Consistency::Unknown => st.unknown = true,
        Consistency::Consistent | Consistency::Depends => {}
    }
    st.unknown |= same && assumed_open;
    let assign = if same { base | 1 << i } else { base };
    let Ok(nodes) = kernel.identified(assign) else {
        st.unknown = true;
        return Err(undecided("a reading whose classes dive cannot compute"));
    };
    st.identified = nodes.iter().flatten().cloned().collect();
    st.classes = nodes;
    if c == Consistency::Depends {
        // The decision holds only with equalities the run has not met.
        for (a, b) in if same { on_unmet } else { off_unmet } {
            decide_in(ctx, st, &a, &b)?;
        }
    }
    Ok(same)
}

/// Whether `v` holds, at some depth, a value that the current reading
/// identifies with a differently represented one; an operation that would
/// observe which representative stands for it is not congruent with the
/// reading.
pub(crate) fn identified_inside(v: &Value) -> bool {
    // Comparing a lazy set lists it, which may decide an equality of the
    // reading, so the reading is not borrowed meanwhile.
    let identified = READING.with(|r| {
        r.borrow()
            .as_ref()
            .map_or_else(Vec::new, |st| st.identified.clone())
    });
    !identified.is_empty() && holds_any(v, &identified, 0)
}

/// The most ways [`representatives`] lists; Core's bound too.
const CHOICE_BOUND: usize = 16;

/// The other values that the current reading makes equal to `v`.
pub(crate) fn reading_equals(v: &Value) -> Vec<Value> {
    // Not borrowed while comparing, as in [`identified_inside`].
    let classes = READING.with(|r| {
        r.borrow()
            .as_ref()
            .map_or_else(Vec::new, |st| st.classes.clone())
    });
    classes
        .into_iter()
        .filter(|class| class.iter().any(|x| same(x, v)))
        .flatten()
        .filter(|x| !same(x, v))
        .collect()
}

/// Whether the current reading makes `a` and `b` equal, where one is a typed
/// model value that TLC cannot compare with the other. A set built under the
/// reading keeps only one of the two: `{T_a, "a"}` holds `"a"` also as `T_a`.
pub(crate) fn reading_joins(a: &Value, b: &Value) -> bool {
    outside_type(a, b) && reading_equals(a).iter().any(|x| same(x, b))
}

/// `v`, or the Boolean that the current reading makes equal to it, as it does
/// with `"a"` where `"a" = TRUE` holds.
pub(crate) fn as_boolean(v: Value) -> Value {
    if matches!(v, Value::Bool(_)) || !reading_active() {
        return v;
    }
    let equal = reading_equals(&v);
    let boolean = equal.into_iter().find(|x| matches!(x, Value::Bool(_)));
    boolean.unwrap_or(v)
}

/// Under the current reading, every way of choosing one member of each
/// class of more than one member: for each way, every member paired with
/// the one chosen for its class. `None` past [`CHOICE_BOUND`] ways.
pub(crate) fn representatives() -> Option<Vec<Vec<(Value, Value)>>> {
    READING.with(|r| {
        let r = r.borrow();
        let classes = r.as_ref().map_or(&[][..], |st| &st.classes[..]);
        let mut ways = 1usize;
        for c in classes {
            ways = ways.checked_mul(c.len()).filter(|&w| w <= CHOICE_BOUND)?;
        }
        Some(
            (0..ways)
                .map(|mut way| {
                    let mut map = Vec::new();
                    for c in classes {
                        let rep = c[way % c.len()].clone();
                        way /= c.len();
                        map.extend(c.iter().map(|m| (m.clone(), rep.clone())));
                    }
                    map
                })
                .collect(),
        )
    })
}

/// `v` with every value that `map` pairs replaced, at every depth, by its
/// partner, and the sets and functions holding them rebuilt: under a
/// reading that identifies each value with its partner, the same value,
/// with each class written by one member. `None` for a value it cannot
/// rebuild (an infinite set holding a paired value, or a function two of
/// whose points become one with different values). Core's
/// `eq3::substitute` is the same.
pub(crate) fn substitute(v: &Value, map: &[(Value, Value)], ctx: Ctx, depth: u8) -> Option<Value> {
    if depth == 32 {
        return None;
    }
    if let Some((_, rep)) = map.iter().find(|(m, _)| same(m, v))
        && !same(rep, v)
    {
        return substitute(rep, map, ctx, depth + 1);
    }
    let members: Vec<Value> = map.iter().map(|(m, _)| m.clone()).collect();
    if !holds_any(v, &members, depth) {
        return Some(v.clone());
    }
    match v {
        Value::Set(s) => {
            if s.is_infinite() {
                return None;
            }
            let elems = s.elements(ctx).ok()?;
            let mut out = Vec::with_capacity(elems.len());
            for e in elems.iter() {
                out.push(substitute(e, map, ctx, depth + 1)?);
            }
            Value::set_canonical(out, ctx).ok()
        }
        Value::Fcn(f) => {
            let mut pairs: Vec<(Value, Value)> = Vec::with_capacity(f.len());
            let mut moved = false;
            for (k, x) in f.iter() {
                let k2 = substitute(&k, map, ctx, depth + 1)?;
                let x = substitute(x, map, ctx, depth + 1)?;
                moved |= k2 != k;
                if let Some((_, y)) = pairs.iter().find(|(j, _)| *j == k2) {
                    // Two points that become one must agree.
                    if *y != x {
                        return None;
                    }
                    continue;
                }
                pairs.push((k2, x));
            }
            if !moved && f.is_tuple_literal() {
                return Some(Value::tuple(pairs.into_iter().map(|(_, x)| x).collect()));
            }
            if !moved && f.is_record_literal() {
                let fields = pairs
                    .into_iter()
                    .map(|(k, x)| match k {
                        Value::Str(a) => Some((a, x)),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                return Value::record(fields, ctx).ok();
            }
            Value::fcn(pairs, ctx).ok()
        }
        _ => Some(v.clone()),
    }
}

/// Whether `v` is one of `nodes` or holds one at some depth; true past the
/// depth bound and for a set whose elements are not at hand.
fn holds_any(v: &Value, nodes: &[Value], depth: u8) -> bool {
    if nodes.iter().any(|n| same(n, v)) {
        return true;
    }
    if depth == 32 {
        return true;
    }
    match v {
        Value::Fcn(f) => f
            .iter()
            .any(|(k, x)| holds_any(&k, nodes, depth + 1) || holds_any(x, nodes, depth + 1)),
        Value::Set(s) => {
            if let Some(elems) = crate::tla_cmp::unbuilt_raw(s)
                .or_else(|| s.stored_elements())
                .or_else(|| s.raw_elements())
            {
                return elems.iter().any(|e| holds_any(e, nodes, depth + 1));
            }
            if let Some((lo, hi)) = s.as_interval() {
                return nodes.iter().any(|n| match n {
                    Value::Int(i) => {
                        let x = dive_value::Int::from(*i);
                        lo <= &x && &x <= hi
                    }
                    Value::BigInt(_) => true,
                    _ => false,
                });
            }
            match s.kind() {
                SetKind::FcnSet | SetKind::RcdSet | SetKind::Product | SetKind::Subset => s
                    .components()
                    .iter()
                    .any(|(_, c)| holds_any(c, nodes, depth + 1)),
                _ => true,
            }
        }
        _ => false,
    }
}

/// A determined comparison shape (ADR 0172 rule 8): two distinct values of
/// one shape are unequal in every model of TLA+, because every position
/// they share holds scalars of one kind, and positions they do not share
/// make their domains differ in size or in determined keys. Parts that a
/// value shares, its shape shares.
#[derive(Clone)]
pub(crate) enum Shape {
    /// No constraint: an untyped model value, or an element of `{}`.
    Hole,
    Bool,
    Int,
    Str,
    /// An explicit finite set, with its elements' shape.
    Set(Arc<Shape>),
    /// `<<>>`, which differs from every nonempty function by domain size.
    Empty,
    /// A nonempty tuple, by index.
    Tuple(Arc<Vec<Shape>>),
    /// A nonempty record, by field.
    Record(Arc<Vec<(dive_value::Atom, Shape)>>),
}

/// The address of a part that has another owner. A part with one owner is met
/// once for each time its owner is, so nothing is kept for it.
fn owned<T>(part: &Arc<T>) -> Option<usize> {
    (Arc::strong_count(part) > 1).then_some(Arc::as_ptr(part) as usize)
}

impl Shape {
    /// The address of a shape that another shape, or the walk, has too.
    fn shared(&self) -> Option<usize> {
        match self {
            Self::Set(part) => owned(part),
            Self::Tuple(items) => owned(items),
            Self::Record(fields) => owned(fields),
            _ => None,
        }
    }

    /// Whether `x` fits this shape of other values: then it equals one of
    /// them only if the two are the same value.
    pub(crate) fn fits(&self, x: &Value, poll: Poll<'_>) -> Result<bool> {
        let mut shapes = Shapes::new(poll);
        let Some(x) = shapes.shape(x)? else {
            return Ok(false);
        };
        Ok(shapes.unify(self.clone(), x)?.is_some())
    }
}

/// The shapes that one walk found: each shared part of a value, and each pair
/// of shared parts of two shapes, is read once. The values must outlive it.
struct Shapes<'p> {
    poll: Poll<'p>,
    read: u32,
    known: HashMap<usize, Option<Shape>>,
    /// By the addresses of both operands, which it holds, so that no address
    /// is used again.
    unified: HashMap<(usize, usize), (Shape, Shape, Option<Shape>)>,
}

impl<'p> Shapes<'p> {
    /// The parts read between two polls.
    const PART: u32 = 1 << 10;

    fn new(poll: Poll<'p>) -> Self {
        Self {
            poll,
            read: 0,
            known: HashMap::new(),
            unified: HashMap::new(),
        }
    }

    fn step(&mut self) -> Result<()> {
        self.read += 1;
        if self.read == Self::PART {
            self.read = 0;
            (self.poll)()?;
        }
        Ok(())
    }

    /// The shape of `v`, or `None` where this check does not model it.
    fn shape(&mut self, v: &Value) -> Result<Option<Shape>> {
        self.step()?;
        let address = dive_value::walk::shared(v);
        if let Some(address) = address
            && let Some(known) = self.known.get(&address)
        {
            return Ok(known.clone());
        }
        let shape = self.read_shape(v)?;
        if let Some(address) = address {
            self.known.insert(address, shape.clone());
        }
        Ok(shape)
    }

    fn read_shape(&mut self, v: &Value) -> Result<Option<Shape>> {
        Ok(Some(match v {
            Value::Bool(_) => Shape::Bool,
            Value::Int(_) | Value::BigInt(_) => Shape::Int,
            Value::Str(_) => Shape::Str,
            Value::Model(m) if m.mv_type().is_none() => Shape::Hole,
            Value::Model(_) => return Ok(None),
            Value::Set(s) => {
                if s.as_interval().is_some() {
                    return Ok(Some(Shape::Set(Arc::new(Shape::Int))));
                }
                let Some(elements) = s.stored_elements() else {
                    return Ok(None);
                };
                let Some(all) = self.common(elements)? else {
                    return Ok(None);
                };
                Shape::Set(Arc::new(all))
            }
            Value::Fcn(f) if f.is_empty() => Shape::Empty,
            Value::Fcn(f) => {
                if let Some(items) = f.as_tuple() {
                    let mut shapes = Vec::with_capacity(items.len());
                    for item in items {
                        let Some(shape) = self.shape(item)? else {
                            return Ok(None);
                        };
                        shapes.push(shape);
                    }
                    Shape::Tuple(Arc::new(shapes))
                } else {
                    let Some(fields) = f.as_record() else {
                        return Ok(None);
                    };
                    let mut shapes = Vec::with_capacity(fields.len());
                    for (name, value) in fields {
                        let Some(shape) = self.shape(value)? else {
                            return Ok(None);
                        };
                        shapes.push((name.clone(), shape));
                    }
                    Shape::Record(Arc::new(shapes))
                }
            }
        }))
    }

    /// The shape that all of `elems` fit.
    fn common(&mut self, elems: &[Value]) -> Result<Option<Shape>> {
        let mut all = Shape::Hole;
        for e in elems {
            let Some(shape) = self.shape(e)? else {
                return Ok(None);
            };
            let Some(unified) = self.unify(all, shape)? else {
                return Ok(None);
            };
            all = unified;
        }
        Ok(Some(all))
    }

    /// The shape both fit, or `None` when values of the two could be open: a
    /// tuple against a record of one size, a string against a function, a
    /// scalar against another kind.
    fn unify(&mut self, left: Shape, right: Shape) -> Result<Option<Shape>> {
        self.step()?;
        let (Some(a), Some(b)) = (left.shared(), right.shared()) else {
            return self.unify_parts(left, right);
        };
        if a == b {
            return Ok(Some(left));
        }
        if let Some((_, _, known)) = self.unified.get(&(a, b)) {
            return Ok(known.clone());
        }
        let unified = self.unify_parts(left.clone(), right.clone())?;
        self.unified.insert((a, b), (left, right, unified.clone()));
        Ok(unified)
    }

    fn unify_parts(&mut self, left: Shape, right: Shape) -> Result<Option<Shape>> {
        use Shape as S;
        Ok(Some(match (left, right) {
            (S::Hole, kept)
            | (kept, S::Hole)
            | (S::Empty, kept @ (S::Empty | S::Tuple(_) | S::Record(_)))
            | (kept @ (S::Tuple(_) | S::Record(_)), S::Empty) => kept,
            (S::Bool, S::Bool) => S::Bool,
            (S::Int, S::Int) => S::Int,
            (S::Str, S::Str) => S::Str,
            (S::Set(left), S::Set(right)) => {
                let (left, right) = (Arc::unwrap_or_clone(left), Arc::unwrap_or_clone(right));
                let Some(part) = self.unify(left, right)? else {
                    return Ok(None);
                };
                S::Set(Arc::new(part))
            }
            (S::Tuple(mut all), S::Tuple(items)) => {
                // Tuples of different lengths differ by domain size, so only
                // the shared indexes constrain each other.
                let acc = Arc::make_mut(&mut all);
                if items.len() > acc.len() {
                    acc.resize(items.len(), S::Hole);
                }
                for (slot, item) in acc.iter_mut().zip(items.iter()) {
                    let prev = std::mem::replace(slot, S::Hole);
                    let Some(part) = self.unify(prev, item.clone())? else {
                        return Ok(None);
                    };
                    *slot = part;
                }
                S::Tuple(all)
            }
            (S::Record(mut all), S::Record(fields)) => {
                // Records whose field names differ have different domains:
                // field names are strings, compared by value.
                let acc = Arc::make_mut(&mut all);
                for (name, item) in fields.iter() {
                    if let Some((_, slot)) = acc.iter_mut().find(|(known, _)| known == name) {
                        let prev = std::mem::replace(slot, S::Hole);
                        let Some(part) = self.unify(prev, item.clone())? else {
                            return Ok(None);
                        };
                        *slot = part;
                    } else {
                        acc.push((name.clone(), item.clone()));
                    }
                }
                S::Record(all)
            }
            _ => return Ok(None),
        }))
    }
}

/// The [`Shape`] all of `elems` fit, if there is one: no pair among them is
/// open.
pub(crate) fn common_shape<'a>(
    elems: impl IntoIterator<Item = &'a Value>,
    poll: Poll<'_>,
) -> Result<Option<Shape>> {
    let mut shapes = Shapes::new(poll);
    let mut all = Shape::Hole;
    for e in elems {
        poll()?;
        let Some(shape) = shapes.shape(e)? else {
            return Ok(None);
        };
        let Some(unified) = shapes.unify(all, shape)? else {
            return Ok(None);
        };
        all = unified;
    }
    Ok(Some(all))
}

/// Whether all of `elems` fit one [`Shape`].
fn uniform_shape(elems: &[&Value], poll: Poll<'_>) -> Result<bool> {
    Ok(common_shape(elems.iter().copied(), poll)?.is_some())
}

/// Whether `elems` are records and tuples that fall into groups by domain
/// size, where each group's shapes unify: no pair inside a group is open,
/// and two functions whose domains differ in size differ (ADR 0172 rule 8).
/// Core's `sized_groups_apart` decides the same.
fn sized_groups_apart(elems: &[&Value], poll: &dyn Fn() -> Result<()>) -> Result<bool> {
    const GROUPS: usize = 16;
    let mut groups: Vec<(usize, Shape)> = Vec::new();
    let mut shapes = Shapes::new(poll);
    for e in elems {
        poll()?;
        let Some(s) = shapes.shape(e)? else {
            return Ok(false);
        };
        let size = match &s {
            Shape::Record(fields) => fields.len(),
            Shape::Tuple(items) => items.len(),
            Shape::Empty => 0,
            _ => return Ok(false),
        };
        if let Some((_, g)) = groups.iter_mut().find(|(n, _)| *n == size) {
            let old = std::mem::replace(g, Shape::Hole);
            let Some(u) = shapes.unify(old, s)? else {
                return Ok(false);
            };
            *g = u;
        } else if groups.len() < GROUPS {
            groups.push((size, s));
        } else {
            return Ok(false);
        }
    }
    Ok(groups.len() > 1)
}

/// The poll of a check that has no run to ask. It counts as steps of the unit
/// around it ([`dive_value::stop`]), if there is one.
#[allow(clippy::unnecessary_wraps, reason = "the signature of a poll")]
pub(crate) fn unpolled() -> Result<()> {
    dive_value::stop::ticks(Shapes::PART);
    Ok(())
}

/// The fail-closed builder check (ADR 0172 rule 1): refuses a set whose
/// element identity depends on an equality TLA+ leaves open.
///
/// Under an assumed reading ([`reading_active`]) the reading decides every
/// pair, and the result is the elements that stay apart, the least of each
/// class, when some are one value (`Some`). `poll` is called for each element
/// and pair.
///
/// # Errors
/// `unspecified-value` naming the pair, a refusal, or the error of `poll`.
pub(crate) fn check_identity(
    elems: &[Value],
    ctx: Ctx,
    poll: &dyn Fn() -> Result<()>,
) -> Result<Option<Vec<Value>>> {
    if elems.len() < 2 {
        return Ok(None);
    }
    let untyped = |v: &Value| matches!(v, Value::Model(m) if m.mv_type().is_none());
    let rest: Vec<&Value> = elems.iter().filter(|v| !untyped(v)).collect();
    if let Some(first) = rest.first() {
        let c = class(first);
        if scalar(c) && rest.iter().all(|v| class(v) == c) {
            return Ok(None);
        }
        if c == Class::Model
            && rest
                .iter()
                .all(|v| class(v) == c && !outside_type(first, v))
        {
            return Ok(None);
        }
    } else {
        return Ok(None);
    }
    if uniform_shape(&rest, poll)? || sized_groups_apart(&rest, poll)? {
        return Ok(None);
    }
    if reading_active() {
        return reading_classes(elems, ctx, poll);
    }
    let mut run = 0;
    for (i, a) in rest.iter().enumerate() {
        poll()?;
        for b in &rest[after_integers(&rest, i, &mut run)..] {
            poll()?;
            if Kernel::quick_unequal(a, b) {
                continue;
            }
            let mut kernel = Kernel::for_set(ctx);
            let form = kernel.eq(a, b)?;
            if form == Form::F {
                continue;
            }
            let what = format!(
                "whether {} and {} are one element",
                show(a, ctx),
                show(b, ctx)
            );
            match kernel.resolve(&form, &what)? {
                Resolved::Bool(false) => {}
                // Two representations of one value (`""` and `<<>>`): the
                // set keeps the least of each class, as under a reading.
                Resolved::Bool(true) => return reading_classes(elems, ctx, poll),
                Resolved::Unspecified { yes, no } => {
                    let error = unspecified(&format!(
                        "a set holding {} and {} has no determined size: they are one element if {} and two if {}; TLA+ does not say which",
                        show(a, ctx),
                        show(b, ctx),
                        kernel.describe(yes),
                        kernel.describe(no)
                    ));
                    return Err(error);
                }
            }
        }
    }
    Ok(None)
}

/// Under an assumed reading, the key of `f` that the reading makes equal to
/// `arg`, which a lookup by representation missed; `None` outside a reading
/// or when no key is equal.
///
/// # Errors
/// As the kernel's.
pub(crate) fn reading_key(f: &dive_value::Fcn, arg: &Value, ctx: Ctx) -> Result<Option<Value>> {
    if !reading_active() {
        return Ok(None);
    }
    for (k, _) in f.iter() {
        if Kernel::quick_unequal(&k, arg) {
            continue;
        }
        let mut kernel = Kernel::for_set(ctx);
        let form = kernel.eq(&k, arg)?;
        if form == Form::F {
            continue;
        }
        if settle(&mut kernel, &form, &|| {
            format!("{} = {}", show(arg, ctx), show(&k, ctx))
        })? {
            return Ok(Some(k));
        }
    }
    Ok(None)
}

/// [`check_identity`] under an assumed reading: the least element of each
/// class of the sorted `elems` that the reading makes one value, or `None`
/// when all stay apart.
fn reading_classes(
    elems: &[Value],
    ctx: Ctx,
    poll: &dyn Fn() -> Result<()>,
) -> Result<Option<Vec<Value>>> {
    let mut root: Vec<usize> = (0..elems.len()).collect();
    let mut merged = false;
    let mut run = 0;
    for (i, a) in elems.iter().enumerate() {
        poll()?;
        if root[i] != i {
            continue;
        }
        let from = after_integers(elems, i, &mut run);
        for (j, b) in elems.iter().enumerate().skip(from) {
            poll()?;
            if root[j] != j || Kernel::quick_unequal(a, b) {
                continue;
            }
            let mut kernel = Kernel::for_set(ctx);
            let form = kernel.eq(a, b)?;
            if form == Form::F {
                continue;
            }
            let what = || {
                format!(
                    "whether {} and {} are one element",
                    show(a, ctx),
                    show(b, ctx)
                )
            };
            if settle(&mut kernel, &form, &what)? {
                root[j] = i;
                merged = true;
            }
        }
    }
    Ok(merged.then(|| {
        elems
            .iter()
            .enumerate()
            .filter(|&(i, _)| root[i] == i)
            .map(|(_, e)| e.clone())
            .collect()
    }))
}

#[cfg(test)]
mod tests {
    use super::{begin_reading, common_shape, reading_active, without_reading};
    use dive_value::Value;

    /// `v`, and `n` times a tuple of the value before, twice: 2^n paths.
    fn nest(v: Value, n: usize) -> Value {
        (0..n).fold(v, |v, _| Value::tuple(vec![v.clone(), v]))
    }

    #[test]
    fn the_shape_of_a_shared_part_is_read_once() {
        let fits = |a: Value, b: Value| {
            let values = [nest(a, 60), nest(b, 60)];
            matches!(common_shape(&values, &|| Ok(())), Ok(Some(_)))
        };
        assert!(fits(Value::Int(1), Value::Int(2)));
        assert!(!fits(Value::Int(1), Value::TRUE));
    }

    /// The value of a constant part is kept for the run, so it is not computed
    /// under the reading that asks for it first.
    #[test]
    fn work_without_a_reading_leaves_it_in_place() {
        begin_reading(&[true]);
        assert!(!without_reading(reading_active));
        assert!(reading_active());
        super::READING.with(|r| r.borrow_mut().take());
        assert!(!without_reading(reading_active) && !reading_active());
    }
}
