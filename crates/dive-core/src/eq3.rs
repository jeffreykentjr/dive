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
//!   outside its type is TLC's error;
//! - a string is a function on `1..Len`; it is unequal to a function with
//!   another domain size, and an equal size leaves it open;
//! - functions are equal iff their domains are equal and they agree at every
//!   point; sets iff each includes the other;
//! - a value never equals a set that contains it through a chain of set
//!   memberships (foundation); the chain does not enter functions;
//! - every other pair of kinds is a silly atom.

use crate::Error;
use crate::compare::{Class, class, mv_comparable, mv_error};
use crate::handle::{Handle, Tag};
use crate::heap::Heap;
use crate::node::Kind;

/// The most distinct silly atoms the Level-3 enumeration examines. It is
/// normative: `dive-eval`'s kernel uses the same bound, so every engine
/// decides the same expressions.
pub(crate) const ATOM_BOUND: usize = 10;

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
    Unknown,
}

/// One kernel query: the atoms it met and its step budget.
pub(crate) struct Kernel<'h> {
    heap: &'h Heap,
    atoms: Vec<(Handle, Handle)>,
    steps: usize,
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
pub(crate) fn is_open(e: &Error) -> bool {
    (e.kind() == crate::ErrorKind::Eval && e.message().starts_with(UNSPECIFIED))
        || (e.kind() == crate::ErrorKind::Unsupported && e.message().starts_with(UNDECIDED))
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
        }
    }

    /// A query that continues one whose atoms were taken with
    /// [`Self::into_atoms`].
    pub(crate) fn with_atoms(heap: &'h Heap, atoms: Vec<(Handle, Handle)>) -> Self {
        Self {
            heap,
            atoms,
            steps: 0,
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

    /// The index of the atom `a = b`, added if new.
    fn atom(&mut self, a: Handle, b: Handle) -> Form {
        let heap = self.heap;
        let found = self.atoms.iter().position(|&(x, y)| {
            (heap.eq(x, a) && heap.eq(y, b)) || (heap.eq(x, b) && heap.eq(y, a))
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
                    if self.heap.eq(e, x) || self.reaches(e, x, depth + 1)? {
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
        self.step()?;
        let heap = self.heap;
        if heap.eq(a, b) {
            return Ok(Form::T);
        }
        match mv_comparable(heap, a, b) {
            Some(true) => return Ok(Form::F),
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
        for &e in elems {
            if self.quick_unequal(x, e) {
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
        let (la, ha) = self.size_bounds(&xs, ua);
        let (lb, hb) = self.size_bounds(&ys, ub);
        if ha < lb || hb < la {
            return Ok(Form::F);
        }
        let mut parts = Vec::new();
        for ((from, into), sorted) in [((&xs, &ys), !ub), ((&ys, &xs), !ua)] {
            for &x in from {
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
                    return Ok(Form::F);
                }
                parts.push(f);
            }
        }
        Ok(Form::and(parts))
    }

    /// Whether `s` is a set literal left unbuilt (ADR 0172 rule 1).
    fn unbuilt(&self, s: Handle) -> bool {
        self.heap.kind(s) == Some(Kind::SetEnum)
    }

    /// The least and greatest sizes of a set with elements `xs`: exact for
    /// a built set; for an unbuilt one (`unbuilt`), the size of a greedy
    /// family of pairwise certainly distinct elements, and the number of
    /// distinct written ones.
    pub(crate) fn size_bounds(&self, xs: &[Handle], unbuilt: bool) -> (usize, usize) {
        if !unbuilt {
            return (xs.len(), xs.len());
        }
        let mut written: Vec<Handle> = Vec::new();
        let mut apart: Vec<Handle> = Vec::new();
        for &x in xs {
            if written.iter().any(|&w| self.heap.eq(w, x)) {
                continue;
            }
            written.push(x);
            if apart.iter().all(|&y| self.quick_unequal(x, y)) {
                apart.push(x);
            }
        }
        (apart.len(), written.len())
    }

    /// The domain of a function as (key, value) pairs.
    fn entries(&self, f: Handle) -> Vec<(Handle, Handle)> {
        let v = self.heap.view(f);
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
        let (fa, fb) = (self.entries(a), self.entries(b));
        if fa.len() != fb.len() {
            return Ok(Form::F);
        }
        let same_keys = fa.len() == fb.len()
            && fa
                .iter()
                .zip(&fb)
                .all(|(&(x, _), &(y, _))| self.heap.eq(x, y));
        if same_keys {
            let mut parts = Vec::new();
            for (&(_, x), &(_, y)) in fa.iter().zip(&fb) {
                let f = self.eq(x, y)?;
                if f == Form::F {
                    return Ok(Form::F);
                }
                parts.push(f);
            }
            return Ok(Form::and(parts));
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
                    return Ok(Form::F);
                }
                parts.push(f);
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
        let n = self.atoms.len();
        if n > ATOM_BOUND {
            return Err(undecided(what));
        }
        let (mut yes, mut no) = (None, None);
        let (mut maybe_yes, mut maybe_no) = (false, false);
        for assign in 0..1u64 << n {
            let value = f.eval(assign);
            match self.consistency(assign)? {
                Consistency::Inconsistent => {}
                Consistency::Consistent => {
                    if value {
                        yes.get_or_insert(assign);
                    } else {
                        no.get_or_insert(assign);
                    }
                }
                Consistency::Unknown => {
                    if value {
                        maybe_yes = true;
                    } else {
                        maybe_no = true;
                    }
                }
            }
        }
        match (yes, no) {
            (Some(yes), Some(no)) => Ok(Resolved::Unspecified { yes, no }),
            (Some(_), None) if !maybe_no => Ok(Resolved::Bool(true)),
            (None, Some(_)) if !maybe_yes => Ok(Resolved::Bool(false)),
            _ => Err(undecided(what)),
        }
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
        // The atoms' end points, up to identity.
        let mut nodes: Vec<Handle> = Vec::new();
        let index = |h: Handle, nodes: &mut Vec<Handle>| {
            nodes
                .iter()
                .position(|&n| heap.eq(n, h))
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
        let mut unknown = self.extensionality(&nodes, &mut parent)?;
        for (i, &(a, b)) in ends.iter().enumerate() {
            if (assign >> i) & 1 == 0 && find(&mut parent, a) == find(&mut parent, b) {
                return Ok(Consistency::Inconsistent);
            }
        }
        if forced_conflict(&nodes, &mut parent, |h| {
            (!h.is_compound()).then(|| show(heap, h))
        }) {
            return Ok(Consistency::Inconsistent);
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
                let mut sub = Kernel::new(heap);
                let f = sub.eq(nodes[i], nodes[j])?;
                match f.constant() {
                    Some(true) => {}
                    Some(false) => return Ok(Consistency::Inconsistent),
                    None => {
                        // The sub-query's atoms hold exactly between values
                        // of one class. A scalar outside every atom is only
                        // itself; a compound outside them might be forced
                        // equal to a class through extensionality.
                        let mut sub_assign = 0u64;
                        let mut open = false;
                        for (s, &(x, y)) in sub.atoms.iter().enumerate() {
                            let ix = nodes.iter().position(|&n| heap.eq(n, x));
                            let iy = nodes.iter().position(|&n| heap.eq(n, y));
                            match (ix, iy) {
                                (Some(ix), Some(iy)) => {
                                    if find(&mut parent, ix) == find(&mut parent, iy) {
                                        sub_assign |= 1 << s;
                                    }
                                }
                                _ if (ix.is_none() && x.is_compound())
                                    || (iy.is_none() && y.is_compound()) =>
                                {
                                    open = true;
                                }
                                _ => {}
                            }
                        }
                        if open || sub.atoms.len() > 63 {
                            unknown = true;
                        } else if !f.eval(sub_assign) {
                            return Ok(Consistency::Inconsistent);
                        }
                    }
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
        // Depth-first search for a cycle among the class roots.
        let mut state = vec![0u8; classes];
        for i in 0..classes {
            if state[i] == 0 && cyclic(&edges, &mut state, i) {
                return Ok(Consistency::Inconsistent);
            }
        }
        Ok(if unknown {
            Consistency::Unknown
        } else {
            Consistency::Consistent
        })
    }

    /// Extensionality: merges the classes of two sets, or two functions,
    /// that the identification in `parent` makes equal, until none is
    /// left (`{TRUE} = {1}` once `TRUE = 1`). Returns whether some pair's
    /// comparison reached a compound outside the atoms, which leaves the
    /// identification's consistency unknown.
    fn extensionality(&mut self, nodes: &[Handle], parent: &mut [usize]) -> Result<bool, Error> {
        let heap = self.heap;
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
                    let mut sub = Kernel::new(heap);
                    let f = sub.eq(nodes[i], nodes[j])?;
                    let holds = if let Some(b) = f.constant() {
                        b
                    } else {
                        let mut sub_assign = 0u64;
                        let mut open = sub.atoms.len() > 63;
                        for (s, &(x, y)) in sub.atoms.iter().enumerate() {
                            let ix = nodes.iter().position(|&n| heap.eq(n, x));
                            let iy = nodes.iter().position(|&n| heap.eq(n, y));
                            match (ix, iy) {
                                (Some(ix), Some(iy)) => {
                                    if s < 64 && find(parent, ix) == find(parent, iy) {
                                        sub_assign |= 1 << s;
                                    }
                                }
                                _ if (ix.is_none() && x.is_compound())
                                    || (iy.is_none() && y.is_compound()) =>
                                {
                                    open = true;
                                }
                                _ => {}
                            }
                        }
                        if open {
                            unknown = true;
                            false
                        } else {
                            f.eval(sub_assign)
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

    /// Records which values the atoms of `error` relate, when all are
    /// scalars (see [`crate::eval::Open::error`]).
    pub(crate) fn register_open(&self, error: &Error) {
        let mut nodes: Vec<String> = Vec::new();
        for &(a, b) in &self.atoms {
            for v in [a, b] {
                if !leaves(self.heap, v, &mut nodes, 0) {
                    return;
                }
            }
        }
        let scalar = self
            .atoms
            .iter()
            .all(|&(a, b)| !a.is_compound() && !b.is_compound());
        record_open(error, nodes, scalar);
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

thread_local! {
    /// The values the atoms of recent `unspecified-value` errors relate, by
    /// message, when they are all scalars.
    static OPEN_ATOMS: std::cell::RefCell<std::collections::VecDeque<OpenEntry>> =
        const { std::cell::RefCell::new(std::collections::VecDeque::new()) };
}

/// The scalar values the atoms of a recorded `unspecified-value` error
/// relate.
pub(crate) fn open_atoms(error: &Error) -> Option<Vec<String>> {
    open_entry(error).map(|(nodes, _)| nodes)
}

/// The scalars a recorded open error relates, and whether its atoms are
/// all between scalars.
pub(crate) fn open_entry(error: &Error) -> Option<(Vec<String>, bool)> {
    OPEN_ATOMS.with(|open| {
        open.borrow()
            .iter()
            .rev()
            .find(|(message, _, _)| message == error.message())
            .map(|(_, nodes, scalar)| (nodes.clone(), *scalar))
    })
}

/// A recorded open error: its message, the scalars its atoms relate
/// (inside compound values too), and whether every atom is between
/// scalars.
type OpenEntry = (String, Vec<String>, bool);

/// Records the scalar values the atoms of `error` relate.
pub(crate) fn record_open(error: &Error, nodes: Vec<String>, scalar: bool) {
    OPEN_ATOMS.with(|open| {
        let mut open = open.borrow_mut();
        if open.len() == 64 {
            open.pop_front();
        }
        open.push_back((error.message().to_owned(), nodes, scalar));
    });
}

/// The start of the refusal for several open comparisons over shared
/// scalars, which [`crate::eval::Machine`] settles jointly.
const SEVERAL: &str = "a result that combines comparisons of ";

/// The refusal for a result that combines open comparisons relating the
/// scalars `atoms`, recorded so that an enclosing connective can combine it
/// again.
pub(crate) fn several(atoms: Vec<String>, scalar: bool) -> Error {
    let error = undecided(&format!("{SEVERAL}{}", atoms.join(", ")));
    record_open(&error, atoms, scalar);
    error
}

/// The scalars of a [`several`] refusal.
pub(crate) fn several_atoms(error: &Error) -> Option<Vec<String>> {
    if !is_several(error) {
        return None;
    }
    open_atoms(error)
}

/// Whether `error` is a [`several`] refusal.
pub(crate) fn is_several(error: &Error) -> bool {
    error.kind() == crate::ErrorKind::Unsupported
        && error
            .message()
            .strip_prefix(UNDECIDED)
            .is_some_and(|rest| rest.starts_with(SEVERAL))
}

/// The most scalars a joint settlement identifies (see [`partitions`]).
const JOINT_BOUND: usize = 6;

/// The scalar kind of a shown value: boolean, integer or string.
fn scalar_kind(shown: &str) -> Option<u8> {
    match shown {
        "TRUE" | "FALSE" => Some(0),
        _ if shown.starts_with('"') => Some(2),
        _ => {
            let digits = shown.strip_prefix('-').unwrap_or(shown);
            (!digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())).then_some(1)
        }
    }
}

/// Every identification of the scalars `atoms` that TLA+ allows: values of
/// one kind stay apart, values of different kinds may be one. Each is the
/// block of every scalar. `None` past [`JOINT_BOUND`] scalars or for a
/// value that is no boolean, integer or string.
pub(crate) fn partitions(atoms: &[String]) -> Option<Vec<Vec<(String, usize)>>> {
    fn go(kinds: &[u8], blocks: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        let i = blocks.len();
        if i == kinds.len() {
            out.push(blocks.clone());
            return;
        }
        let used = blocks.iter().copied().max().map_or(0, |m| m + 1);
        for b in 0..=used {
            if (0..i).any(|j| blocks[j] == b && kinds[j] == kinds[i]) {
                continue;
            }
            blocks.push(b);
            go(kinds, blocks, out);
            blocks.pop();
        }
    }
    if atoms.len() > JOINT_BOUND {
        return None;
    }
    let kinds: Vec<u8> = atoms
        .iter()
        .map(|a| scalar_kind(a))
        .collect::<Option<_>>()?;
    let mut out = Vec::new();
    let mut blocks: Vec<usize> = Vec::with_capacity(atoms.len());
    go(&kinds, &mut blocks, &mut out);
    Some(
        out.into_iter()
            .map(|bs| atoms.iter().cloned().zip(bs).collect())
            .collect(),
    )
}

/// An identification from [`partitions`] in words.
pub(crate) fn describe_partition(part: &[(String, usize)]) -> String {
    let mut equal = Vec::new();
    for (i, (a, ba)) in part.iter().enumerate() {
        if let Some((b, _)) = part[..i].iter().find(|(_, bb)| bb == ba) {
            equal.push(format!("{b} = {a}"));
        }
    }
    if equal.is_empty() {
        let names: Vec<&str> = part.iter().map(|(a, _)| a.as_str()).collect();
        format!("{} all differ", names.join(", "))
    } else {
        equal.join(" and ")
    }
}

thread_local! {
    /// The identification of scalars a joint settlement assumes, while it
    /// evaluates under it.
    static FORCED: std::cell::RefCell<Option<Vec<(String, usize)>>> =
        const { std::cell::RefCell::new(None) };
}

/// Whether a joint settlement is evaluating under an assumed
/// identification.
pub(crate) fn forced_active() -> bool {
    FORCED.with(|f| f.borrow().is_some())
}

/// Runs `f` with the kernel assuming the identification `part`: an
/// identification of atoms that puts two of its scalars together exactly
/// when `part` does not is inconsistent.
pub(crate) fn with_forced<R>(part: &[(String, usize)], f: impl FnOnce() -> R) -> R {
    let old = FORCED.with(|forced| forced.replace(Some(part.to_vec())));
    let r = f();
    FORCED.with(|forced| forced.replace(old));
    r
}

/// Whether the classes in `parent` contradict the assumed identification
/// on two scalars among `nodes` (shown by `scalar`).
fn forced_conflict<T: Copy>(
    nodes: &[T],
    parent: &mut [usize],
    scalar: impl Fn(T) -> Option<String>,
) -> bool {
    FORCED.with(|forced| {
        let forced = forced.borrow();
        let Some(part) = forced.as_ref() else {
            return false;
        };
        let block = |shown: &str| part.iter().find(|(a, _)| a == shown).map(|&(_, b)| b);
        let blocks: Vec<Option<usize>> = nodes
            .iter()
            .map(|&n| scalar(n).and_then(|s| block(&s)))
            .collect();
        for i in 0..nodes.len() {
            for j in i + 1..nodes.len() {
                if let (Some(bi), Some(bj)) = (blocks[i], blocks[j])
                    && (find(parent, i) == find(parent, j)) != (bi == bj)
                {
                    return true;
                }
            }
        }
        false
    })
}

/// Adds the scalars in `h` (itself, or inside an explicit set or a
/// function, keys included) to `out`. False for any other value.
fn leaves(heap: &Heap, h: Handle, out: &mut Vec<String>, depth: u8) -> bool {
    let mut add = |shown: String| {
        if !out.contains(&shown) {
            out.push(shown);
        }
    };
    if !h.is_compound() {
        add(show(heap, h));
        return true;
    }
    if depth == 8 {
        return false;
    }
    let v = heap.view(h);
    match v.kind {
        Kind::Set | Kind::SetEnum => v.data.iter().all(|&e| leaves(heap, e, out, depth + 1)),
        Kind::Fcn => v
            .keys()
            .iter()
            .chain(v.values())
            .all(|&e| leaves(heap, e, out, depth + 1)),
        Kind::IntFcn => {
            let n = i64::try_from(v.data.len()).unwrap_or(i64::MAX);
            (v.lo..v.lo.saturating_add(n)).for_each(|i| add(i.to_string()));
            v.data.iter().all(|&e| leaves(heap, e, out, depth + 1))
        }
        _ => false,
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
