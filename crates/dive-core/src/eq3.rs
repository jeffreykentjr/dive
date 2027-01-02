//! The three-valued comparison kernel of the default profile (ADR 0172).
//!
//! TLA+ leaves some equalities open: `TRUE = 1`, `1 = "a"`, `{2} = 1`,
//! `[a |-> 1] = <<1>>`. The kernel answers `a = b` as one of
//! - TRUE or FALSE, when every model of TLA+ agrees (Level 1, with the
//!   axiom of foundation: `{1} = 1` is FALSE);
//! - a formula over *silly atoms*, the primitive equalities TLA+ leaves
//!   open, which [`Kernel::resolve`] settles by enumerating the consistent
//!   identifications of those atoms (Level 3). When they all agree the
//!   answer stands; when two consistent identifications disagree the result
//!   is the `unspecified-value` error (Level 5); when the bounded
//!   enumeration cannot tell, `unsupported: undecided-unspecified-dependence`.
//!
//! `dive-eval`'s `eq3` module is the validator's independent implementation
//! of the same specification. Both are tested against one case table,
//! `conformance/semantics/eq3-cases.json`.
//!
//! The kernel's facts:
//! - identical values are equal;
//! - booleans, integers and strings each compare by value within their kind;
//! - an untyped model value is unequal to every other value; a typed one
//!   outside its type is TLC's error where the spec compares it, and a silly
//!   atom where only the size of a set depends on it ([`Kernel::within`]);
//! - a string is a function on `1..Len`; it is unequal to a function with
//!   another domain size, and an equal size leaves it open;
//! - functions are equal iff their domains are equal and they agree at every
//!   point; sets iff each includes the other;
//! - a value never equals a set that contains it through a chain of set
//!   memberships (foundation); the chain does not enter functions;
//! - every other pair of kinds is a silly atom.

use std::collections::HashMap;

use crate::Error;
use crate::compare::{Class, class, mv_comparable, mv_error};
use crate::handle::{Handle, Tag};
use crate::heap::Heap;
use crate::node::{Kind, View};

/// The most distinct silly atoms the Level-3 enumeration examines. It is
/// normative: `dive-eval`'s kernel uses the same bound, so every engine
/// decides the same expressions.
pub(crate) const ATOM_BOUND: usize = 10;

/// The most values inside the compared sets whose class the foundation check
/// looks for. Past it a reading that cannot hold may count as one that can,
/// and a determined claim is then reported as unspecified. Both kernels use
/// the same bound.
const INNER_BOUND: usize = 16;

/// The most comparison steps one kernel query may take before it gives up
/// as undecided.
const STEP_BOUND: usize = 1 << 26;

/// A Boolean formula over silly atoms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Form {
    /// Determined true.
    T,
    /// Determined false.
    F,
    /// Whether the atom with this index holds.
    Atom(usize),
    /// All of these hold.
    And(Vec<Form>),
    /// One of these holds.
    Or(Vec<Form>),
    /// This does not hold.
    Not(Box<Form>),
}

impl Form {
    /// The constant for `b`.
    pub(crate) const fn of(b: bool) -> Self {
        if b { Self::T } else { Self::F }
    }

    /// Strong-Kleene conjunction: FALSE absorbs, TRUE drops out.
    pub(crate) fn and(parts: Vec<Self>) -> Self {
        let mut out = Vec::new();
        for p in parts {
            match p {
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

    /// Strong-Kleene disjunction: TRUE absorbs, FALSE drops out.
    pub(crate) fn or(parts: Vec<Self>) -> Self {
        let mut out = Vec::new();
        for p in parts {
            match p {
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
    #[allow(
        clippy::should_implement_trait,
        reason = "a formula constructor, not ops::Not"
    )]
    pub(crate) fn not(self) -> Self {
        match self {
            Self::T => Self::F,
            Self::F => Self::T,
            Self::Not(inner) => *inner,
            other => Self::Not(Box::new(other)),
        }
    }

    /// The constant value, if the formula is one.
    pub(crate) const fn constant(&self) -> Option<bool> {
        match self {
            Self::T => Some(true),
            Self::F => Some(false),
            _ => None,
        }
    }

    /// The value under an assignment of the atoms (bit `i` is atom `i`).
    fn eval(&self, assign: u64) -> bool {
        match self {
            Self::T => true,
            Self::F => false,
            Self::Atom(i) => (assign >> i) & 1 == 1,
            Self::And(parts) => parts.iter().all(|p| p.eval(assign)),
            Self::Or(parts) => parts.iter().any(|p| p.eval(assign)),
            Self::Not(inner) => !inner.eval(assign),
        }
    }

    /// The value under an assignment of the atoms in the mask `known`, or
    /// `None` when it depends on another atom.
    fn eval_known(&self, assign: u64, known: u64) -> Option<bool> {
        match self {
            Self::T => Some(true),
            Self::F => Some(false),
            Self::Atom(i) => ((known >> i) & 1 == 1).then_some((assign >> i) & 1 == 1),
            Self::And(parts) => {
                let mut all = Some(true);
                for p in parts {
                    match p.eval_known(assign, known) {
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
                    match p.eval_known(assign, known) {
                        Some(true) => return Some(true),
                        Some(false) => {}
                        None => any = None,
                    }
                }
                any
            }
            Self::Not(inner) => inner.eval_known(assign, known).map(|b| !b),
        }
    }
}

/// A settled formula.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Resolved {
    /// Every consistent identification gives this value.
    Bool(bool),
    /// Consistent identifications give both values: the assignment that
    /// makes the formula true, then one that makes it false.
    Unspecified { yes: u64, no: u64 },
}

/// Whether an assignment of the atoms describes a model of TLA+.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Consistency {
    Consistent,
    Inconsistent,
    /// It depends on equalities that are not among the atoms, which the
    /// kernel notes ([`Kernel::unmet`]): `{2} = <<1>>` and `{2} = <<TRUE>>`
    /// hold together only if `TRUE = 1` does.
    Depends,
    Unknown,
}

/// One kernel query: the atoms it met and its step budget.
pub(crate) struct Kernel<'h> {
    heap: &'h Heap,
    atoms: Vec<(Handle, Handle)>,
    steps: usize,
    /// The equalities the last [`Consistency::Depends`] names.
    unmet: Vec<(Handle, Handle)>,
    /// Whether a typed model value outside its type is an atom, not TLC's
    /// error ([`Self::within`]).
    typed_atoms: bool,
    /// Whether two parts are equal where that is certain: two values built
    /// from shared parts have 2^n paths to a pair of them.
    known: HashMap<(Handle, Handle), bool>,
}

/// Whether every point of a dense integer domain has an inline handle.
fn inline_integer_domain(view: &View<'_>) -> bool {
    if view.kind != Kind::IntFcn {
        return false;
    }
    let Some((_, prefix)) = view.data.split_last() else {
        return true;
    };
    Handle::int(view.lo).is_some()
        && i64::try_from(prefix.len())
            .ok()
            .and_then(|offset| view.lo.checked_add(offset))
            .and_then(Handle::int)
            .is_some()
}

/// Compares aligned tuple fields in the kernel's demand order. A failed
/// proof falls through before passing any open field or typed-model error.
fn tuple_eq(heap: &Heap, left: &View<'_>, right: &View<'_>, remaining: &mut usize) -> Option<bool> {
    let tuple = |value: &View<'_>| value.kind == Kind::IntFcn && value.lo == 1 && !value.is_lazy();
    if !tuple(left) || !tuple(right) {
        return None;
    }
    if left.data.len() != right.data.len() {
        return Some(false);
    }
    *remaining = remaining.checked_sub(left.data.len())?;
    for (&a, &b) in left.data.iter().zip(right.data) {
        if a == b {
            continue;
        }
        match (a.tag(), b.tag()) {
            (Tag::Bool, Tag::Bool) | (Tag::Int, Tag::Int) | (Tag::Str, Tag::Str) => {
                return Some(false);
            }
            (Tag::Model, _) | (_, Tag::Model) => {
                return (mv_comparable(heap, a, b) == Some(true)).then_some(false);
            }
            _ if a.is_compound() && b.is_compound() => {
                if !tuple_eq(heap, &heap.view(a), &heap.view(b), remaining)? {
                    return Some(false);
                }
            }
            _ => return None,
        }
    }
    Some(true)
}

/// The refusal for an identity the kernel cannot settle.
pub(crate) fn undecided(what: &str) -> Error {
    Error::unsupported(format!(
        "{UNDECIDED}{what} depends on an equality TLA+ leaves unspecified, and dive cannot decide whether the answer does"
    ))
}

/// Whether `e` is the kernel's `unspecified-value` error or its undecided
/// refusal: an answer TLA+ leaves open, which a determined operand of a
/// Kleene connective or quantifier may still decide.
///
/// Not one that stands for a later conjunct's failure ([`Error::failing`]).
pub(crate) fn is_open(e: &Error) -> bool {
    !e.fails()
        && ((e.kind() == crate::ErrorKind::Eval && e.message().starts_with(UNSPECIFIED))
            || (e.kind() == crate::ErrorKind::Unsupported && e.message().starts_with(UNDECIDED)))
}

/// Whether `e` is the error of a typed model value beside a value it cannot
/// be compared with. Beside a member that is the value asked about it does
/// not count: `{1} \in SUBSET {1} \cup {A_x}` holds, as `{1} \in {{1}, A_x}`
/// does (D-062).
pub(crate) fn is_typed(e: &Error) -> bool {
    e.kind() == crate::ErrorKind::Eval && e.message().contains("typed model value")
}

/// Whether `e` is an `unspecified-value` error.
pub(crate) fn is_unspecified(e: &Error) -> bool {
    e.kind() == crate::ErrorKind::Eval && e.message().starts_with(UNSPECIFIED)
}

/// The refusal for a result the readings do not settle (see
/// [`crate::eval::Machine::settle_jointly`]): `error` itself when it is
/// already the undecided refusal, else the undecided refusal naming it.
pub(crate) fn undecided_after(error: &Error) -> Error {
    if error.kind() == crate::ErrorKind::Unsupported && error.message().starts_with(UNDECIDED) {
        return error.clone();
    }
    let inner = error
        .message()
        .strip_prefix(UNSPECIFIED)
        .unwrap_or(error.message());
    undecided(&format!("an expression over an open value ({inner})"))
}

/// The refusal for a successor or initial state whose value is open (`e`):
/// which state it is depends on an equality TLA+ leaves unspecified.
pub(crate) fn state_identity(e: &Error) -> Error {
    Error::unsupported(format!(
        "state identity depends on an unspecified value: {}",
        e.message()
    ))
}

/// The prefix of the undecided refusal's message.
const UNDECIDED: &str = "undecided-unspecified-dependence: ";

/// The prefix of every `unspecified-value` message.
const UNSPECIFIED: &str = "unspecified-value: ";

/// The `unspecified-value` error, in TLC's evaluation-error class `class`.
pub(crate) fn unspecified(class: crate::TlcClass, text: &str) -> Error {
    Error::eval_class(class, format!("{UNSPECIFIED}{text}"))
}

impl<'h> Kernel<'h> {
    pub(crate) fn new(heap: &'h Heap) -> Self {
        Self {
            heap,
            atoms: Vec::new(),
            steps: 0,
            unmet: Vec::new(),
            typed_atoms: false,
            known: HashMap::new(),
        }
    }

    /// A query that continues one whose atoms were taken with
    /// [`Self::into_atoms`].
    pub(crate) fn with_atoms(heap: &'h Heap, atoms: Vec<(Handle, Handle)>) -> Self {
        Self {
            heap,
            atoms,
            steps: 0,
            unmet: Vec::new(),
            typed_atoms: false,
            known: HashMap::new(),
        }
    }

    /// A query about an identification of atoms, or whether two values are
    /// one element of a set or one point of a domain. The spec compares
    /// nothing there, so a typed model value against a value outside its type
    /// is open, at any depth, instead of TLC's error.
    pub(crate) fn within(heap: &'h Heap) -> Self {
        Self {
            typed_atoms: true,
            known: HashMap::new(),
            ..Self::new(heap)
        }
    }

    /// The atoms met so far, to continue the query later.
    pub(crate) fn into_atoms(self) -> Vec<(Handle, Handle)> {
        self.atoms
    }

    /// For a function with domain `keys` against functions with domain
    /// `names`: whether the domains are equal, and for each key and name
    /// whether they are one point.
    ///
    /// # Errors
    /// As [`Self::eq`].
    pub(crate) fn domain_match(
        &mut self,
        keys: &[Handle],
        names: &[Handle],
    ) -> Result<(Form, Vec<Vec<Form>>), Error> {
        let mut matrix = vec![vec![Form::F; names.len()]; keys.len()];
        if keys.len() != names.len() {
            return Ok((Form::F, matrix));
        }
        for (j, &k) in keys.iter().enumerate() {
            for (i, &n) in names.iter().enumerate() {
                if !self.quick_unequal(k, n) {
                    matrix[j][i] = self.eq(k, n)?;
                }
            }
        }
        let mut parts = Vec::new();
        for row in &matrix {
            parts.push(Form::or(row.clone()));
        }
        for i in 0..names.len() {
            parts.push(Form::or(matrix.iter().map(|row| row[i].clone()).collect()));
        }
        Ok((Form::and(parts), matrix))
    }

    fn step(&mut self) -> Result<(), Error> {
        self.steps += 1;
        if self.steps > STEP_BOUND {
            return Err(undecided("a comparison this large"));
        }
        self.heap.work_poll()
    }

    /// Whether a comparison that is decided must look at the pairs it skips:
    /// `order`, whose order they follow, may be moved by the run's reduction,
    /// and a typed model value among them may fail.
    fn looks_behind(&self, order: impl IntoIterator<Item = Handle>) -> bool {
        let store = self.heap.store();
        !self.typed_atoms
            && store.permuted().is_some()
            && store.has_typed_models()
            && order
                .into_iter()
                .any(|h| crate::eval::holds_permuted(self.heap, h))
    }

    /// Compares each of `rest`, the skipped pairs or a value with the skipped
    /// elements, in a query of its own.
    fn try_rest<T>(
        &self,
        rest: impl IntoIterator<Item = T>,
        mut compare: impl FnMut(&mut Self, T) -> Result<Form, Error>,
    ) -> Result<(), Error> {
        for (tried, pair) in rest.into_iter().enumerate() {
            self.heap.work_poll()?;
            if tried == self.heap.set_limit.streamed {
                return Err(crate::eval::refusal(
                    self.heap,
                    crate::eval::TOO_MANY_BEHIND,
                ));
            }
            match compare(&mut Kernel::new(self.heap), pair) {
                Err(e) if crate::eval::ends_anyway(&e) => return Err(e),
                Err(e) if is_typed(&e) => {
                    return Err(crate::eval::refusal(self.heap, crate::eval::FAILS_BEHIND));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The index of the atom `a = b`, added if new.
    fn atom(&mut self, a: Handle, b: Handle) -> Form {
        let heap = self.heap;
        // A query of more than 63 atoms is left undecided, so that a repeated
        // one need not be found.
        let known = if self.atoms.len() > 63 {
            &[]
        } else {
            self.atoms.as_slice()
        };
        let found = known.iter().position(|&(x, y)| {
            (heap.same(x, a) && heap.same(y, b)) || (heap.same(x, b) && heap.same(y, a))
        });
        let i = found.unwrap_or_else(|| {
            self.atoms.push((a, b));
            self.atoms.len() - 1
        });
        Form::Atom(i)
    }

    /// Whether `x` is `s` or a member of `s` through a chain of set
    /// memberships (the chain does not enter functions).
    fn reaches(&mut self, s: Handle, x: Handle, depth: u8) -> Result<bool, Error> {
        self.step()?;
        if depth == 64 || class(self.heap, s) != Class::Set {
            return Ok(false);
        }
        if !s.is_compound() {
            return Ok(false);
        }
        let v = self.heap.view(s);
        match v.kind {
            Kind::Set | Kind::SetEnum => {
                for &e in v.data {
                    if self.heap.same(e, x) || self.reaches(e, x, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Kind::Interval => Ok(x
                .as_int()
                .is_some_and(|i| v.data[0].as_int().is_some_and(|hi| v.lo <= i && i <= hi))),
            _ => Ok(false),
        }
    }

    /// `a = b` on materialized, normalized handles.
    ///
    /// # Errors
    /// TLC's error for a typed model value outside its type, an unsupported
    /// symbolic operand, the step bound, or a stop.
    pub(crate) fn eq(&mut self, a: Handle, b: Handle) -> Result<Form, Error> {
        // The pairs of a small query are not kept.
        const SMALL: usize = 1 << 12;
        self.step()?;
        let keeps = self.steps > SMALL && a.is_compound() && b.is_compound();
        if keeps && let Some(&same) = self.known.get(&(a, b)) {
            return Ok(Form::of(same));
        }
        let form = self.eq_parts(a, b)?;
        if keeps && let Some(same) = form.constant() {
            self.known.insert((a, b), same);
        }
        Ok(form)
    }

    fn eq_parts(&mut self, a: Handle, b: Handle) -> Result<Form, Error> {
        let heap = self.heap;
        if heap.eq(a, b) {
            return Ok(Form::T);
        }
        match mv_comparable(heap, a, b) {
            Some(true) => return Ok(Form::F),
            Some(false) if self.typed_atoms => return Ok(self.atom(a, b)),
            Some(false) if reading_joins(heap, a, b) => return Ok(Form::T),
            Some(false) => return Err(mv_error(heap, a, b)),
            None => {}
        }
        let (ca, cb) = (class(heap, a), class(heap, b));
        match (ca, cb) {
            _ if ca == cb && ca.is_scalar() => Ok(Form::F),
            (Class::Set, Class::Set) => self.set_eq(a, b),
            (Class::Fcn, Class::Fcn) => self.fcn_eq(a, b),
            (Class::Str, Class::Fcn) => self.str_fcn(a, b),
            (Class::Fcn, Class::Str) => self.str_fcn(b, a),
            _ => {
                if self.reaches(a, b, 0)? || self.reaches(b, a, 0)? {
                    return Ok(Form::F);
                }
                Ok(self.atom(a, b))
            }
        }
    }

    /// A string against a function: a string is a function on `1..Len`.
    fn str_fcn(&mut self, s: Handle, f: Handle) -> Result<Form, Error> {
        let len = s
            .as_str_id()
            .and_then(|id| self.heap.store().strings().text(id))
            .map(|t| t.chars().count());
        let Some(len) = len else {
            return Err(Error::unsupported("a string whose text is not known"));
        };
        let n = self.heap.view(f).len();
        Ok(match (len == n, n) {
            (false, _) => Form::F,
            // Both are the unique function with an empty domain.
            (true, 0) => Form::T,
            (true, _) => self.atom(s, f),
        })
    }

    /// The elements of an explicit set.
    fn elements(&self, s: Handle) -> Result<Vec<Handle>, Error> {
        if !s.is_compound() {
            return Ok(Vec::new());
        }
        let v = self.heap.view(s);
        match v.kind {
            Kind::Set | Kind::SetEnum => Ok(v.data.to_vec()),
            Kind::Interval => {
                let hi = v.data[0].as_int().unwrap_or(v.lo - 1);
                if hi.saturating_sub(v.lo) >= 1 << 16 {
                    return Err(undecided("a comparison with a large interval"));
                }
                Ok((v.lo..=hi).filter_map(Handle::int).collect())
            }
            _ => Err(undecided("a comparison with a symbolic set")),
        }
    }

    /// Whether `x` and `y` are certainly unequal at a glance: distinct
    /// values of one scalar kind, functions with domains of different sizes
    /// or different string domains, or explicit sets of different sizes.
    pub(crate) fn quick_unequal(&self, x: Handle, y: Handle) -> bool {
        let heap = self.heap;
        if heap.eq(x, y) {
            return false;
        }
        if mv_comparable(heap, x, y) == Some(true) {
            return true;
        }
        let (cx, cy) = (class(heap, x), class(heap, y));
        if cx == cy && cx.is_scalar() {
            return true;
        }
        if !x.is_compound() || !y.is_compound() {
            // The empty set against a nonempty explicit set.
            return cx == Class::Set
                && cy == Class::Set
                && [x, y].iter().any(|&h| {
                    h.is_compound() && heap.view(h).kind == Kind::Set && !heap.view(h).is_empty()
                });
        }
        let (vx, vy) = (heap.view(x), heap.view(y));
        match (cx, cy) {
            (Class::Fcn, Class::Fcn) => {
                if vx.len() != vy.len() {
                    return true;
                }
                if vx.kind == Kind::IntFcn && vy.kind == Kind::IntFcn {
                    return vx.lo != vy.lo;
                }
                let strings = |v: &crate::node::View<'_>| {
                    v.kind == Kind::Fcn && v.keys().iter().all(|k| k.as_str_id().is_some())
                };
                strings(&vx) && strings(&vy) && vx.keys() != vy.keys()
            }
            (Class::Set, Class::Set) => {
                vx.kind == Kind::Set && vy.kind == Kind::Set && vx.len() != vy.len()
            }
            _ => false,
        }
    }

    /// `x \in elems` for the elements of an explicit set (or the keys of a
    /// function), each compared through the kernel.
    pub(crate) fn member(&mut self, x: Handle, elems: &[Handle]) -> Result<Form, Error> {
        let mut parts = Vec::new();
        let heap = self.heap;
        let tuple = x
            .is_compound()
            .then(|| heap.view(x))
            .filter(|view| view.kind == Kind::IntFcn && view.lo == 1 && !view.is_lazy());
        for (i, &e) in elems.iter().enumerate() {
            heap.work_poll()?;
            if e.is_compound()
                && tuple.as_ref().is_some_and(|query| {
                    let mut remaining = 64;
                    tuple_eq(heap, query, &heap.view(e), &mut remaining) == Some(false)
                })
            {
                self.step()?;
                continue;
            }
            if self.quick_unequal(x, e) {
                continue;
            }
            match self.eq(x, e)? {
                Form::T => {
                    if self.looks_behind(elems.iter().copied()) {
                        self.try_rest(&elems[i + 1..], |kernel, &e| kernel.eq(x, e))?;
                    }
                    return Ok(Form::T);
                }
                Form::F => {}
                open => parts.push(open),
            }
        }
        Ok(Form::or(parts))
    }

    /// Set equality: equal sizes, then inclusion both ways. Explicit sets
    /// the canonical builder accepted have no unsettled pair inside, so
    /// their sizes are exact.
    fn set_eq(&mut self, a: Handle, b: Handle) -> Result<Form, Error> {
        let (xs, ys) = (self.elements(a)?, self.elements(b)?);
        let (ua, ub) = (self.unbuilt(a), self.unbuilt(b));
        if !ua && !ub && xs.len() != ys.len() {
            return Ok(Form::F);
        }
        // An unbuilt literal's size lies between its certainly distinct
        // elements and its written ones.
        let (la, ha) = self.size_bounds(&xs, ua)?;
        let (lb, hb) = self.size_bounds(&ys, ub)?;
        if ha < lb || hb < la {
            return Ok(Form::F);
        }
        // An unbuilt set is written in order too, unless it is a literal.
        let ordered = |set: &[Handle]| {
            set.is_sorted_by(|&a, &b| self.heap.cmp(a, b) == std::cmp::Ordering::Less)
        };
        let (ordered_a, ordered_b) = (!ua || ordered(&xs), !ub || ordered(&ys));
        let mut parts = Vec::new();
        for ((from, into), sorted) in [((&xs, &ys), ordered_b), ((&ys, &xs), ordered_a)] {
            for (i, &x) in from.iter().enumerate() {
                self.heap.work_poll()?;
                let found = if sorted {
                    into.binary_search_by(|&e| self.heap.cmp(e, x)).is_ok()
                } else {
                    into.iter().any(|&e| self.heap.eq(e, x))
                };
                if found {
                    continue;
                }
                let f = self.member(x, into)?;
                if f == Form::F {
                    if self.looks_behind(from.iter().copied()) {
                        self.try_rest(&from[i + 1..], |kernel, &x| kernel.among(x, into))?;
                    }
                    return Ok(Form::F);
                }
                parts.push(f);
            }
        }
        Ok(Form::and(parts))
    }

    /// [`Self::member`], after the search for `x` itself.
    fn among(&mut self, x: Handle, elems: &[Handle]) -> Result<Form, Error> {
        if elems.iter().any(|&e| self.heap.eq(e, x)) {
            return Ok(Form::T);
        }
        self.member(x, elems)
    }

    /// Whether `s` is a set literal left unbuilt (ADR 0172 rule 1).
    fn unbuilt(&self, s: Handle) -> bool {
        self.heap.kind(s) == Some(Kind::SetEnum)
    }

    /// The least and greatest sizes of a set with elements `xs`: exact for
    /// a built set; for an unbuilt one (`unbuilt`), the size of a greedy
    /// family of pairwise certainly distinct elements, and the number of
    /// distinct written ones.
    ///
    /// # Errors
    /// The caller's stop.
    pub(crate) fn size_bounds(
        &self,
        xs: &[Handle],
        unbuilt: bool,
    ) -> Result<(usize, usize), Error> {
        if !unbuilt {
            return Ok((xs.len(), xs.len()));
        }
        // Integers in ascending order are distinct, and there may be
        // millions: they are compared only with the other elements.
        let ascending = xs
            .iter()
            .filter_map(|x| x.as_int())
            .is_sorted_by(|a, b| a < b);
        let (integers, others): (Vec<Handle>, Vec<Handle>) =
            xs.iter().partition(|x| ascending && x.as_int().is_some());
        let mut written: Vec<Handle> = Vec::new();
        let mut apart: Vec<Handle> = Vec::new();
        for &x in &others {
            if self.any(&written, |w| self.heap.eq(w, x))? {
                continue;
            }
            written.push(x);
            if !self.any(&apart, |y| !self.quick_unequal(x, y))? {
                apart.push(x);
            }
        }
        let most = integers.len() + written.len();
        // The larger family of two: one keeps every integer, the other all
        // of `apart`.
        let mut with_integers = integers.len();
        for &x in &apart {
            if !self.any(&integers, |y| !self.quick_unequal(x, y))? {
                with_integers += 1;
            }
        }
        let mut with_others = apart.len();
        for &x in &integers {
            if !self.any(&apart, |y| !self.quick_unequal(x, y))? {
                with_others += 1;
            }
        }
        Ok((with_integers.max(with_others), most))
    }

    /// Whether `test` holds of one of `xs`, polling the caller's stop.
    fn any(&self, xs: &[Handle], test: impl Fn(Handle) -> bool) -> Result<bool, Error> {
        self.heap.work_poll()?;
        for &x in xs {
            self.heap.work_poll()?;
            if test(x) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The domain of a function as (key, value) pairs.
    fn entries(v: &View<'_>) -> Vec<(Handle, Handle)> {
        match v.kind {
            Kind::IntFcn => (v.lo..)
                .zip(v.data)
                .filter_map(|(k, &x)| Handle::int(k).map(|k| (k, x)))
                .collect(),
            _ => v
                .keys()
                .iter()
                .copied()
                .zip(v.values().iter().copied())
                .collect(),
        }
    }

    /// Function equality: the domains are equal, and wherever two keys are
    /// equal the values are.
    #[allow(
        clippy::many_single_char_names,
        reason = "operand names as in the semantics"
    )]
    fn fcn_eq(&mut self, a: Handle, b: Handle) -> Result<Form, Error> {
        let heap = self.heap;
        let (a, b) = (heap.view(a), heap.view(b));
        if inline_integer_domain(&a) && inline_integer_domain(&b) {
            if a.data.len() != b.data.len() || (!a.data.is_empty() && a.lo != b.lo) {
                return Ok(Form::F);
            }
            return self.pointwise(a.data.iter().copied().zip(b.data.iter().copied()), &[]);
        }
        let (fa, fb) = (Self::entries(&a), Self::entries(&b));
        if fa.len() != fb.len() {
            return Ok(Form::F);
        }
        let same_keys = fa.iter().zip(&fb).all(|(&(x, _), &(y, _))| heap.eq(x, y));
        if same_keys {
            let values = fa.iter().zip(&fb).map(|(&(_, x), &(_, y))| (x, y));
            return self.pointwise(values, a.keys());
        }
        // Keys that may be equal: the domains' equality, then agreement at
        // every pair of keys that may be one point.
        let mut keys = vec![vec![Form::F; fb.len()]; fa.len()];
        for (i, &(x, _)) in fa.iter().enumerate() {
            for (j, &(y, _)) in fb.iter().enumerate() {
                if !self.quick_unequal(x, y) {
                    keys[i][j] = self.eq(x, y)?;
                }
            }
        }
        let mut parts = Vec::new();
        for row in &keys {
            let f = Form::or(row.clone());
            if f == Form::F {
                return Ok(Form::F);
            }
            parts.push(f);
        }
        for j in 0..fb.len() {
            let f = Form::or(keys.iter().map(|row| row[j].clone()).collect());
            if f == Form::F {
                return Ok(Form::F);
            }
            parts.push(f);
        }
        for (i, &(_, x)) in fa.iter().enumerate() {
            for (j, &(_, y)) in fb.iter().enumerate() {
                let k = std::mem::replace(&mut keys[i][j], Form::F);
                if k == Form::F {
                    continue;
                }
                let v = self.eq(x, y)?;
                let f = Form::or(vec![k.not(), v]);
                if f == Form::F {
                    if self.looks_behind(fa.iter().chain(&fb).map(|&(key, _)| key)) {
                        let rest = keys.iter().zip(&fa).flat_map(|(row, &(_, x))| {
                            row.iter()
                                .zip(&fb)
                                .filter(|(k, _)| **k != Form::F)
                                .map(move |(_, &(_, y))| (x, y))
                        });
                        self.try_rest(rest, |kernel, (x, y)| kernel.eq(x, y))?;
                    }
                    return Ok(Form::F);
                }
                parts.push(f);
            }
        }
        Ok(Form::and(parts))
    }

    /// Compares values at matching domain points in domain order, the order of
    /// `keys` where a permutation can move them.
    fn pointwise(
        &mut self,
        mut values: impl Iterator<Item = (Handle, Handle)>,
        keys: &[Handle],
    ) -> Result<Form, Error> {
        let mut parts = Vec::new();
        while let Some((left, right)) = values.next() {
            match self.eq(left, right)? {
                Form::F => {
                    if self.looks_behind(keys.iter().copied()) {
                        self.try_rest(values, |kernel, (left, right)| kernel.eq(left, right))?;
                    }
                    return Ok(Form::F);
                }
                Form::T => {}
                open => parts.push(open),
            }
        }
        Ok(Form::and(parts))
    }

    /// Settles a formula over this query's atoms (Levels 3 and 5).
    ///
    /// # Errors
    /// `undecided-unspecified-dependence` past [`ATOM_BOUND`] atoms, or when
    /// only identifications whose consistency is unknown could change the
    /// answer.
    pub(crate) fn resolve(&mut self, f: &Form, what: &str) -> Result<Resolved, Error> {
        if let Some(b) = f.constant() {
            return Ok(Resolved::Bool(b));
        }
        if reading_active() {
            // The reading decides every atom the formula meets.
            if self.atoms.len() > 63 {
                return Err(undecided(what));
            }
            let mut assign = 0u64;
            for (i, (a, b)) in self.atoms.clone().into_iter().enumerate() {
                if decide(self.heap, a, b)? {
                    assign |= 1 << i;
                }
            }
            return Ok(Resolved::Bool(f.eval(assign)));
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
                let value = f.eval(assign);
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
                        self.atom(a, b);
                    }
                }
            }
        }
    }

    /// The classes of the atoms' end points under the identification
    /// `assign`, closed under extensionality: the end points up to identity,
    /// each atom's pair of indices, the union-find forest, and whether some
    /// comparison reached a compound outside the end points.
    #[allow(clippy::type_complexity, reason = "the parts of one closure")]
    fn classes(
        &mut self,
        assign: u64,
    ) -> Result<(Vec<Handle>, Vec<(usize, usize)>, Vec<usize>, bool), Error> {
        let heap = self.heap;
        let mut nodes: Vec<Handle> = Vec::new();
        let index = |h: Handle, nodes: &mut Vec<Handle>| {
            nodes
                .iter()
                .position(|&n| heap.same(n, h))
                .unwrap_or_else(|| {
                    nodes.push(h);
                    nodes.len() - 1
                })
        };
        let ends: Vec<(usize, usize)> = self
            .atoms
            .clone()
            .into_iter()
            .map(|(a, b)| (index(a, &mut nodes), index(b, &mut nodes)))
            .collect();
        let mut parent: Vec<usize> = (0..nodes.len()).collect();
        for (i, &(a, b)) in ends.iter().enumerate() {
            if (assign >> i) & 1 == 1 {
                let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
                parent[ra] = rb;
            }
        }
        let unknown = self.extensionality(&nodes, &ends, assign, &mut parent)?;
        Ok((nodes, ends, parent, unknown))
    }

    /// The end points that the identification `assign` puts in a class of
    /// more than one member.
    fn identified(&mut self, assign: u64) -> Result<Vec<Vec<Handle>>, Error> {
        let (nodes, _, mut parent, _) = self.classes(assign)?;
        let roots: Vec<usize> = (0..nodes.len()).map(|i| find(&mut parent, i)).collect();
        let mut groups: Vec<(usize, Vec<Handle>)> = Vec::new();
        for (i, &n) in nodes.iter().enumerate() {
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

    /// Whether the identification that makes exactly the atoms in `assign`
    /// true is a model of TLA+: equality is an equivalence, values a
    /// determined comparison separates stay apart, and no set reaches
    /// itself through memberships.
    #[allow(
        clippy::too_many_lines,
        reason = "one check per axiom a model must satisfy"
    )]
    fn consistency(&mut self, assign: u64) -> Result<Consistency, Error> {
        let heap = self.heap;
        self.unmet.clear();
        let (nodes, ends, mut parent, mut unknown) = self.classes(assign)?;
        for (i, &(a, b)) in ends.iter().enumerate() {
            if (assign >> i) & 1 == 0 && find(&mut parent, a) == find(&mut parent, b) {
                return Ok(Consistency::Inconsistent);
            }
        }
        // The checks below see the members of explicit sets and the points
        // of explicit functions only; a model for an identification with
        // any other value is not shown.
        let explicit = |h: Handle| {
            !h.is_compound()
                || matches!(
                    heap.view(h).kind,
                    Kind::Set
                        | Kind::SetEnum
                        | Kind::Interval
                        | Kind::Fcn
                        | Kind::IntFcn
                        | Kind::BigInt
                )
        };
        if !nodes.iter().all(|&n| explicit(n)) {
            unknown = true;
        }
        // Two values in one class must not be separated by the kernel.
        for i in 0..nodes.len() {
            for j in i + 1..nodes.len() {
                if find(&mut parent, i) != find(&mut parent, j) {
                    continue;
                }
                let direct = ends
                    .iter()
                    .any(|&(a, b)| (a, b) == (i, j) || (a, b) == (j, i));
                if direct {
                    continue;
                }
                let mut sub = Kernel::within(heap);
                let f = sub.eq(nodes[i], nodes[j])?;
                if sub.atoms.len() > 63 {
                    unknown = true;
                    continue;
                }
                match self.under(&f, &sub.atoms, &nodes, &ends, assign, &mut parent) {
                    Ok(true) => {}
                    Ok(false) => return Ok(Consistency::Inconsistent),
                    Err(unmet) => self.unmet.extend(unmet),
                }
            }
        }
        // Foundation: membership edges between classes must not cycle.
        let classes = nodes.len();
        let mut edges = vec![Vec::new(); classes];
        for (i, &n) in nodes.iter().enumerate() {
            if class(heap, n) != Class::Set {
                continue;
            }
            for (j, &m) in nodes.iter().enumerate() {
                if self.reaches(n, m, 0)? {
                    let (ri, rj) = (find(&mut parent, i), find(&mut parent, j));
                    edges[ri].push(rj);
                }
            }
        }
        // A member that is no end point is in the class of an end point that
        // the identification makes equal to it.
        let mut joined = vec![false; classes];
        for i in 0..classes {
            let root = find(&mut parent, i);
            joined[root] |= root != i;
        }
        let inner = if joined.contains(&true) {
            self.inner(&nodes)?
        } else {
            Vec::new()
        };
        for e in inner {
            for (j, &m) in nodes.iter().enumerate() {
                // Only a class that joins a set to another value closes a
                // cycle that the values as written do not have.
                if !joined[find(&mut parent, j)] || self.quick_unequal(e, m) {
                    continue;
                }
                let mut sub = Kernel::within(heap);
                let f = sub.eq(e, m)?;
                if sub.atoms.len() > 63
                    || self.under(&f, &sub.atoms, &nodes, &ends, assign, &mut parent) != Ok(true)
                {
                    continue;
                }
                let rj = find(&mut parent, j);
                for (i, &n) in nodes.iter().enumerate() {
                    if self.reaches(n, e, 0)? {
                        edges[find(&mut parent, i)].push(rj);
                    }
                }
                break;
            }
        }
        // Depth-first search for a cycle among the class roots.
        let mut state = vec![0u8; classes];
        for i in 0..classes {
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

    /// The sets and functions inside the sets `nodes` that are not among
    /// `nodes`, through set memberships: [`INNER_BOUND`] of them at most.
    fn inner(&mut self, nodes: &[Handle]) -> Result<Vec<Handle>, Error> {
        let mut found: Vec<Handle> = Vec::new();
        let mut open: Vec<Handle> = nodes.to_vec();
        while let Some(s) = open.pop() {
            if !s.is_compound() || !matches!(self.heap.view(s).kind, Kind::Set | Kind::SetEnum) {
                continue;
            }
            for &e in self.heap.view(s).data {
                self.step()?;
                if class(self.heap, e) != Class::Set && class(self.heap, e) != Class::Fcn
                    || nodes.iter().chain(&found).any(|&n| self.heap.same(n, e))
                {
                    continue;
                }
                if found.len() == INNER_BOUND {
                    return Ok(found);
                }
                found.push(e);
                open.push(e);
            }
        }
        Ok(found)
    }

    /// Whether `x = y` under the identification `assign` with the classes in
    /// `parent`: known when both are in one class, or when their classes hold
    /// two values that a decided atom or the kinds keep apart.
    fn known(
        &self,
        x: Handle,
        y: Handle,
        nodes: &[Handle],
        ends: &[(usize, usize)],
        assign: u64,
        parent: &mut [usize],
    ) -> Option<bool> {
        let class_of = |v: Handle, parent: &mut [usize]| {
            let at = nodes.iter().position(|&n| self.heap.same(n, v))?;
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
        let members = |class: Option<Vec<usize>>, v: Handle| {
            class.map_or_else(|| vec![v], |c| c.into_iter().map(|i| nodes[i]).collect())
        };
        let (xs, ys) = (members(xs, x), members(ys, y));
        xs.iter()
            .any(|&m| ys.iter().any(|&n| self.quick_unequal(m, n)))
            .then_some(false)
    }

    /// The value of `f`, a comparison of two values whose atoms are `atoms`,
    /// under the identification `assign`: `Err` with the atoms it depends on
    /// that the identification does not decide.
    #[allow(clippy::type_complexity, reason = "a value, or the atoms it takes")]
    fn under(
        &self,
        f: &Form,
        atoms: &[(Handle, Handle)],
        nodes: &[Handle],
        ends: &[(usize, usize)],
        assign: u64,
        parent: &mut [usize],
    ) -> std::result::Result<bool, Vec<(Handle, Handle)>> {
        let (mut value, mut known) = (0u64, 0u64);
        let mut unmet = Vec::new();
        for (s, &(x, y)) in atoms.iter().enumerate() {
            match self.known(x, y, nodes, ends, assign, parent) {
                Some(same) if s < 64 => {
                    known |= 1 << s;
                    value |= u64::from(same) << s;
                }
                Some(_) => {}
                None => unmet.push((x, y)),
            }
        }
        f.eval_known(value, known).ok_or(unmet)
    }

    /// Extensionality: merges the classes of two sets, or two functions,
    /// that the identification in `parent` makes equal, until none is
    /// left (`{TRUE} = {1}` once `TRUE = 1`). Returns whether some pair's
    /// comparison reached a compound outside the atoms, which leaves the
    /// identification's consistency unknown.
    fn extensionality(
        &mut self,
        nodes: &[Handle],
        ends: &[(usize, usize)],
        assign: u64,
        parent: &mut [usize],
    ) -> Result<bool, Error> {
        let heap = self.heap;
        let outside = |v: &Handle| v.is_compound() && !nodes.iter().any(|&n| heap.same(n, *v));
        let mut unknown = false;
        loop {
            let mut merged = false;
            for i in 0..nodes.len() {
                for j in i + 1..nodes.len() {
                    if find(parent, i) == find(parent, j) {
                        continue;
                    }
                    let (ci, cj) = (class(heap, nodes[i]), class(heap, nodes[j]));
                    if ci != cj || !matches!(ci, Class::Set | Class::Fcn) {
                        continue;
                    }
                    self.step()?;
                    let mut sub = Kernel::within(heap);
                    let f = sub.eq(nodes[i], nodes[j])?;
                    if sub.atoms.len() > 63 {
                        unknown = true;
                        continue;
                    }
                    let holds = match self.under(&f, &sub.atoms, nodes, ends, assign, parent) {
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
                            for (s, &(x, y)) in sub.atoms.iter().enumerate() {
                                if self.known(x, y, nodes, ends, assign, parent) == Some(true) {
                                    same |= 1 << s;
                                }
                            }
                            if f.eval(same) {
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

    /// The identification `assign` in words: its equal atoms, or that the
    /// values are all distinct.
    pub(crate) fn describe(&self, assign: u64) -> String {
        let equal: Vec<String> = self
            .atoms
            .iter()
            .enumerate()
            .filter(|&(i, _)| (assign >> i) & 1 == 1)
            .map(|(_, &(a, b))| format!("{} = {}", show(self.heap, a), show(self.heap, b)))
            .collect();
        if equal.is_empty() {
            let all: Vec<String> = self
                .atoms
                .iter()
                .map(|&(a, b)| format!("{} # {}", show(self.heap, a), show(self.heap, b)))
                .collect();
            all.join(" and ")
        } else {
            equal.join(" and ")
        }
    }

    /// The `unspecified-value` text for `what`, which is `yes_text` under
    /// one identification and `no_text` under the other.
    pub(crate) fn explain(
        &self,
        what: &str,
        yes: u64,
        no: u64,
        yes_text: &str,
        no_text: &str,
    ) -> String {
        format!(
            "{what} is {yes_text} if {} and {no_text} if {}; TLA+ does not say which",
            self.describe(yes),
            self.describe(no)
        )
    }
}

/// A reading in progress: the open equalities one run of a judgment has
/// met, in order, and how it decided them (see [`dive_value::readings`]).
struct Reading {
    /// The decisions the run must take for its first atoms.
    prefix: Vec<bool>,
    /// The atoms met, as their two values.
    atoms: Vec<(Handle, Handle)>,
    /// Each atom's decision, and whether the other one was consistent too.
    decisions: Vec<(bool, bool)>,
    /// Whether some decision's consistency is unknown.
    unknown: bool,
    /// Whether a decision the prefix forced is inconsistent.
    dead: bool,
    /// The values in a class of more than one member under the decisions.
    identified: Vec<Handle>,
    /// Those classes.
    classes: Vec<Vec<Handle>>,
    /// What the run assumed beyond its decisions ([`assume_beyond`]).
    assumed: Vec<String>,
    /// The values the run assumed are no integer ([`assume_no_integer`]):
    /// a later decision that identifies one with an integer is
    /// inconsistent with the run.
    no_integers: Vec<Handle>,
    /// The values the run assumed are of no kind ([`assume_apart`]), as
    /// `no_integers` for functions (and strings) or sets.
    apart: Vec<(Handle, Apart)>,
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
    /// The reading the current run assumes, while a judgment is settled
    /// under each of its readings.
    static READING: std::cell::RefCell<Option<Reading>> =
        const { std::cell::RefCell::new(None) };
}

/// Whether a judgment is being evaluated under an assumed reading.
pub(crate) fn reading_active() -> bool {
    READING.with(|r| r.borrow().is_some())
}

/// How far the current run's reading has gone: its decisions and what it
/// assumed, and whether it is known to be consistent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ReadingMark(Option<(usize, usize, bool, bool)>);

/// Where the current run's reading stands. An evaluation that leaves the mark
/// as it was has not changed the reading.
pub(crate) fn reading_mark() -> ReadingMark {
    ReadingMark(READING.with(|r| {
        r.borrow()
            .as_ref()
            .map(|st| (st.decisions.len(), st.assumed.len(), st.unknown, st.dead))
    }))
}

/// Starts a run under the reading that `prefix` begins.
pub(crate) fn begin_reading(prefix: &[bool]) {
    READING.with(|r| {
        *r.borrow_mut() = Some(Reading {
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

/// What a finished run decided.
pub(crate) struct Finished {
    /// Each atom's decision, and whether it was a branch.
    pub(crate) decisions: Vec<(bool, bool)>,
    /// Whether every decision was shown consistent.
    pub(crate) realizable: dive_value::readings::Realizable,
    /// Whether the reading is inconsistent.
    pub(crate) dead: bool,
    /// Whether the run assumed more than its decisions.
    pub(crate) partial: bool,
    /// The reading in words.
    pub(crate) reading: String,
}

/// Ends the current run, with its reading described while its values are
/// still live.
pub(crate) fn end_reading(heap: &Heap) -> Finished {
    let st = READING.with(|r| r.borrow_mut().take());
    let Some(st) = st else {
        return Finished {
            decisions: Vec::new(),
            realizable: dive_value::readings::Realizable::Unknown,
            dead: true,
            partial: false,
            reading: String::new(),
        };
    };
    let parts: Vec<String> = st
        .atoms
        .iter()
        .zip(&st.decisions)
        .map(|(&(a, b), &(same, _))| {
            format!(
                "{} {} {}",
                show(heap, a),
                if same { "=" } else { "#" },
                show(heap, b)
            )
        })
        .chain(st.assumed.iter().cloned())
        .collect();
    Finished {
        decisions: st.decisions,
        realizable: if st.unknown {
            dive_value::readings::Realizable::Unknown
        } else {
            dive_value::readings::Realizable::Shown
        },
        dead: st.dead,
        partial: !st.assumed.is_empty(),
        reading: parts.join(" and "),
    }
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
pub(crate) fn assume_no_integer(x: Handle, what: String) {
    READING.with(|r| {
        if let Some(st) = r.borrow_mut().as_mut() {
            st.no_integers.push(x);
        }
    });
    assume_beyond(what);
}

/// Records that the current run assumes `x` is no value of the kind
/// `kind`, in words `what` ([`assume_beyond`]), so that later decisions
/// keep to it.
pub(crate) fn assume_apart(x: Handle, kind: Apart, what: String) {
    READING.with(|r| {
        if let Some(st) = r.borrow_mut().as_mut() {
            st.apart.push((x, kind));
        }
    });
    assume_beyond(what);
}

/// Whether the identification `assign` keeps every value the run assumed
/// is no integer apart from the integers, and every value it assumed is
/// of no kind ([`assume_apart`]) apart from the values of that kind.
fn keeps_no_integers(
    heap: &Heap,
    kernel: &mut Kernel<'_>,
    st: &Reading,
    assign: u64,
) -> Consistency {
    if st.no_integers.is_empty() && st.apart.is_empty() {
        return Consistency::Consistent;
    }
    let Ok(classes) = kernel.identified(assign) else {
        return Consistency::Unknown;
    };
    let of_kind = |m: Handle, kind: Apart| {
        matches!(
            (class(heap, m), kind),
            (Class::Fcn | Class::Str, Apart::Function) | (Class::Set, Apart::Set)
        )
    };
    let broken = classes.iter().any(|c| {
        (c.iter().any(|&m| heap.is_int(m))
            && c.iter()
                .any(|&m| st.no_integers.iter().any(|&x| heap.eq(x, m))))
            || st.apart.iter().any(|&(x, kind)| {
                c.iter().any(|&m| heap.eq(x, m)) && c.iter().any(|&m| of_kind(m, kind))
            })
    });
    if broken {
        Consistency::Inconsistent
    } else {
        Consistency::Consistent
    }
}

/// The current reading's decision on the atom `a = b`: the one taken
/// before, the prefix's, or else distinct unless only equal is consistent.
fn decide(heap: &Heap, a: Handle, b: Handle) -> Result<bool, Error> {
    let Some(mut st) = READING.with(|r| r.borrow_mut().take()) else {
        return Err(Error::internal("a reading decision outside a reading"));
    };
    let r = decide_in(heap, &mut st, a, b);
    READING.with(|r| *r.borrow_mut() = Some(st));
    r
}

fn decide_in(heap: &Heap, st: &mut Reading, a: Handle, b: Handle) -> Result<bool, Error> {
    if st.dead {
        return Err(undecided("an inconsistent reading"));
    }
    if let Some(i) = st.atoms.iter().position(|&(x, y)| {
        (heap.same(x, a) && heap.same(y, b)) || (heap.same(x, b) && heap.same(y, a))
    }) {
        return Ok(st.decisions[i].0);
    }
    if st.atoms.len() == dive_value::readings::ATOM_BOUND {
        st.unknown = true;
        return Err(undecided(
            "a judgment over this many unspecified equalities",
        ));
    }
    st.atoms.push((a, b));
    let i = st.atoms.len() - 1;
    let mut base = 0u64;
    for (j, &(same, _)) in st.decisions.iter().enumerate() {
        if same {
            base |= 1 << j;
        }
    }
    let mut kernel = Kernel::with_atoms(heap, st.atoms.clone());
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
    let on = match (on, keeps_no_integers(heap, &mut kernel, st, base | 1 << i)) {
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
    st.identified = nodes.iter().flatten().copied().collect();
    st.classes = nodes;
    if c == Consistency::Depends {
        // The decision holds only with equalities the run has not met.
        for (a, b) in if same { on_unmet } else { off_unmet } {
            decide_in(heap, st, a, b)?;
        }
    }
    Ok(same)
}

/// Whether `h` holds, at some depth, a value that the current reading
/// identifies with a differently represented one. An operation that would
/// observe which representative stands for such a value (a choice by
/// canonical order, a printed form) is not congruent with the reading.
pub(crate) fn identified_inside(heap: &Heap, h: Handle) -> bool {
    READING.with(|r| {
        let r = r.borrow();
        let Some(st) = r.as_ref() else {
            return false;
        };
        !st.identified.is_empty() && holds_any(heap, h, &st.identified, 0)
    })
}

/// Whether the current reading makes `a` and `b` equal. A set built under the
/// reading keeps only one of the two: `{T_a, "a"}` holds `"a"` also as `T_a`,
/// a typed model value that TLC cannot compare with it.
fn reading_joins(heap: &Heap, a: Handle, b: Handle) -> bool {
    let among = |class: &[Handle], h| class.iter().any(|&x| heap.same(x, h));
    READING.with(|r| {
        let r = r.borrow();
        let mut classes = r.as_ref().map_or(&[][..], |st| &st.classes[..]).iter();
        classes.any(|class| among(class, a) && among(class, b))
    })
}

/// The integer that the current reading makes equal to `h`.
pub(crate) fn reading_integer(heap: &Heap, h: Handle) -> Option<Handle> {
    READING.with(|r| {
        let r = r.borrow();
        let mut classes = r.as_ref()?.classes.iter();
        let class = classes.find(|class| class.iter().any(|&x| heap.same(x, h)))?;
        class.iter().copied().find(|&x| heap.is_int(x))
    })
}

/// The Boolean that `h` is under the current reading, as `"a"` is where
/// `"a" = TRUE` holds.
pub(crate) fn reading_boolean(heap: &Heap, h: Handle) -> Option<bool> {
    h.as_bool().or_else(|| {
        READING.with(|r| {
            let r = r.borrow();
            let mut classes = r.as_ref()?.classes.iter();
            let class = classes.find(|class| class.iter().any(|&x| heap.same(x, h)))?;
            class.iter().find_map(|x| x.as_bool())
        })
    })
}

/// The most ways [`representatives`] lists: an operator call under a
/// reading runs once for each.
const CHOICE_BOUND: usize = 16;

/// Under the current reading, every way of choosing one member of each
/// class of more than one member: for each way, every member paired with
/// the one chosen for its class. `None` past [`CHOICE_BOUND`] ways.
pub(crate) fn representatives() -> Option<Vec<Vec<(Handle, Handle)>>> {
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
                        let rep = c[way % c.len()];
                        way /= c.len();
                        map.extend(c.iter().map(|&m| (m, rep)));
                    }
                    map
                })
                .collect(),
        )
    })
}

/// `h` with every value that `map` pairs replaced, at every depth, by its
/// partner, and the sets and functions holding them rebuilt: under a
/// reading that identifies each value with its partner, the same value,
/// with each class written by one member. `None` for a value it cannot
/// rebuild (an infinite set or a lazy value holding a paired one, or a
/// function two of whose points become one with different values).
pub(crate) fn substitute(
    heap: &mut Heap,
    h: Handle,
    map: &[(Handle, Handle)],
    depth: u8,
) -> Option<Handle> {
    if depth == 32 {
        return None;
    }
    let h = match map.iter().find(|&&(m, _)| heap.same(m, h)) {
        Some(&(_, rep)) if !heap.same(rep, h) => return substitute(heap, rep, map, depth + 1),
        _ => h,
    };
    if !h.is_compound() {
        return Some(h);
    }
    let members: Vec<Handle> = map.iter().map(|&(m, _)| m).collect();
    let v = heap.view(h);
    let (kind, lo, view) = (
        v.kind,
        v.lo,
        v.flags & (crate::node::flags::RECORD | crate::node::flags::TUPLE),
    );
    let data = v.data.to_vec();
    match kind {
        Kind::Set | Kind::SetEnum => {
            let mut elems = Vec::with_capacity(data.len());
            for e in data {
                elems.push(substitute(heap, e, map, depth + 1)?);
            }
            Some(heap.set_from(&mut elems))
        }
        Kind::IntFcn | Kind::Fcn => {
            // The points, a tuple's indexes included: an index the reading
            // identifies is written by its class's member too.
            let points: Vec<(Handle, Handle)> = if kind == Kind::IntFcn {
                let mut points = Vec::with_capacity(data.len());
                for (i, &x) in data.iter().enumerate() {
                    let k = i64::try_from(i).ok().and_then(|i| lo.checked_add(i))?;
                    points.push((Handle::int(k)?, x));
                }
                points
            } else {
                let n = data.len() / 2;
                (0..n).map(|i| (data[i], data[n + i])).collect()
            };
            let mut pairs = Vec::with_capacity(points.len());
            for (k, x) in points {
                pairs.push((
                    substitute(heap, k, map, depth + 1)?,
                    substitute(heap, x, map, depth + 1)?,
                ));
            }
            if kind == Kind::IntFcn
                && pairs.iter().zip(&data).enumerate().all(|(i, ((k, _), _))| {
                    k.as_int() == i64::try_from(i).ok().and_then(|i| lo.checked_add(i))
                })
            {
                // The indexes stay: keep the tuple's representation.
                let vals: Vec<Handle> = pairs.into_iter().map(|(_, x)| x).collect();
                return Some(heap.int_fcn_as(lo, &vals, view));
            }
            pairs.sort_unstable_by(|a, b| heap.cmp(a.0, b.0));
            let mut keys: Vec<Handle> = Vec::with_capacity(pairs.len());
            let mut vals: Vec<Handle> = Vec::with_capacity(pairs.len());
            for (k, x) in pairs {
                if let Some(&last) = keys.last()
                    && heap.eq(last, k)
                {
                    // Two points that become one must agree.
                    if !vals.last().is_some_and(|&y| heap.eq(y, x)) {
                        return None;
                    }
                    continue;
                }
                keys.push(k);
                vals.push(x);
            }
            Some(heap.fcn_sorted_as(&keys, &vals, view))
        }
        Kind::BigInt => Some(h),
        _ if !holds_any(heap, h, &members, depth) => Some(h),
        // A finite symbolic set holding a paired value, as its elements.
        k if k.is_symbolic() && heap.is_finite(h) => {
            let mut elems = Vec::new();
            for e in heap.elements(h).ok()? {
                elems.push(substitute(heap, e, map, depth + 1)?);
            }
            Some(heap.set_from(&mut elems))
        }
        _ => None,
    }
}

/// Whether `h` is one of `nodes` or holds one at some depth; true past the
/// depth bound and for an infinite set that may hold one.
fn holds_any(heap: &Heap, h: Handle, nodes: &[Handle], depth: u8) -> bool {
    if nodes.iter().any(|&n| heap.same(n, h)) {
        return true;
    }
    if !h.is_compound() {
        return false;
    }
    if depth == 32 {
        return true;
    }
    let v = heap.view(h);
    match v.kind {
        Kind::Interval => {
            let hi = v.data[0].as_int().unwrap_or(v.lo - 1);
            nodes
                .iter()
                .any(|n| n.as_int().is_some_and(|i| v.lo <= i && i <= hi))
        }
        Kind::BigInt => false,
        Kind::BigRange | Kind::Nat | Kind::Int => nodes
            .iter()
            .any(|&n| n.as_int().is_some() || heap.kind(n) == Some(Kind::BigInt)),
        _ => v.data.iter().any(|&c| holds_any(heap, c, nodes, depth + 1)),
    }
}

/// The root of `i` in a union-find forest.
fn find(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

/// Whether a depth-first search from `i` meets a node on its own path.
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

/// A short TLA+ rendering of a value for messages.
pub(crate) fn show(heap: &Heap, h: Handle) -> String {
    let mut out = String::new();
    show_into(heap, h, &mut out, 0);
    out
}

fn show_into(heap: &Heap, h: Handle, out: &mut String, depth: u8) {
    use std::fmt::Write as _;
    if out.len() > 120 || depth > 6 {
        out.push_str("...");
        return;
    }
    match h.tag() {
        Tag::Bool => out.push_str(if h.as_bool() == Some(true) {
            "TRUE"
        } else {
            "FALSE"
        }),
        Tag::Int => {
            let _ = write!(out, "{}", h.as_int().unwrap_or_default());
        }
        Tag::Str => {
            let text = h.as_str_id().and_then(|id| heap.store().strings().text(id));
            let _ = write!(out, "{:?}", text.as_deref().unwrap_or("?"));
        }
        Tag::Model => {
            let text = h
                .as_model_id()
                .and_then(|id| heap.store().strings().text(id));
            out.push_str(text.as_deref().unwrap_or("?"));
        }
        Tag::Empty => out.push_str("{}"),
        Tag::Persistent | Tag::Transient => {
            let v = heap.view(h);
            let list = |out: &mut String, items: &[Handle], open: &str, close: &str| {
                out.push_str(open);
                for (i, &e) in items.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    show_into(heap, e, out, depth + 1);
                }
                out.push_str(close);
            };
            match v.kind {
                Kind::Set => list(out, v.data, "{", "}"),
                Kind::IntFcn if v.lo == 1 => list(out, v.data, "<<", ">>"),
                Kind::Interval => {
                    let _ = write!(out, "{}..{}", v.lo, v.data[0].as_int().unwrap_or_default());
                }
                Kind::IntFcn | Kind::Fcn => {
                    let entries: Vec<(Handle, Handle)> = if v.kind == Kind::IntFcn {
                        (v.lo..)
                            .zip(v.data)
                            .filter_map(|(k, &x)| Handle::int(k).map(|k| (k, x)))
                            .collect()
                    } else {
                        v.keys()
                            .iter()
                            .copied()
                            .zip(v.values().iter().copied())
                            .collect()
                    };
                    let record = entries.iter().all(|(k, _)| k.as_str_id().is_some());
                    out.push('[');
                    for (i, &(k, x)) in entries.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        if record {
                            let text = k.as_str_id().and_then(|id| heap.store().strings().text(id));
                            out.push_str(text.as_deref().unwrap_or("?"));
                        } else {
                            show_into(heap, k, out, depth + 1);
                        }
                        out.push_str(" |-> ");
                        show_into(heap, x, out, depth + 1);
                    }
                    out.push(']');
                }
                Kind::BigInt => out.push_str("a large integer"),
                _ => out.push_str("a symbolic set"),
            }
        }
    }
}
