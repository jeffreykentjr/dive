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

use dive_value::{Ctx, SetKind, Value, tlc};

use crate::error::{EvalError, Result};

/// The most distinct silly atoms the enumeration examines; the same bound
/// as Core's kernel.
pub(crate) const ATOM_BOUND: usize = 10;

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
/// operand of a Kleene connective may still decide.
pub(crate) fn is_open(error: &EvalError) -> bool {
    error.message().starts_with("unspecified-value: ")
        || error
            .message()
            .starts_with("undecided-unspecified-dependence: ")
}

/// The open operands of a strong-Kleene connective or quantifier: the
/// first one's error, and whether there were several. One open operand
/// beside determined ones decides the result as it does, so its proof of
/// dependence carries over; with several there is no such proof, and the
/// result is the undecided refusal.
#[derive(Default)]
pub(crate) struct Open {
    first: Option<EvalError>,
    several: bool,
    /// Each open operand's atom values, while all are known (see
    /// [`Self::error`]).
    parts: Option<Vec<(Vec<String>, bool)>>,
}

impl Open {
    /// Records an open operand's error.
    pub(crate) fn note(&mut self, e: EvalError) {
        let atoms = open_entry(&e);
        match (&mut self.parts, atoms) {
            (Some(parts), Some(atoms)) => parts.push(atoms),
            (None, Some(atoms)) if self.first.is_none() => self.parts = Some(vec![atoms]),
            (parts, _) => *parts = None,
        }
        if self.first.is_some() {
            self.several = true;
        } else {
            self.first = Some(e);
        }
    }

    /// The error of an undecided result, if any operand was open. With
    /// several open operands the first one's error stands only when their
    /// atoms relate disjoint sets of scalars: each operand then varies on
    /// its own, so the combination does too. Otherwise the result is the
    /// undecided refusal.
    pub(crate) fn error(self) -> Option<EvalError> {
        let first = self.first?;
        if !self.several {
            return Some(first);
        }
        let Some(parts) = self.parts else {
            return Some(undecided("a result that combines several comparisons"));
        };
        let scalar = parts.iter().all(|(_, scalar)| *scalar);
        let independent = scalar
            && parts.iter().enumerate().all(|(i, (a, _))| {
                parts[i + 1..]
                    .iter()
                    .all(|(b, _)| a.iter().all(|x| !b.contains(x)))
            });
        if independent && first.message().starts_with("unspecified-value: ") {
            return Some(first);
        }
        let mut atoms: Vec<String> = Vec::new();
        for x in parts.into_iter().flat_map(|(nodes, _)| nodes) {
            if !atoms.contains(&x) {
                atoms.push(x);
            }
        }
        Some(several(atoms, scalar))
    }
}

/// The least and greatest sizes of a set with the distinct, sorted elements
/// `xs`: exact for a built set; for an unbuilt literal (`unbuilt`), the size
/// of a greedy family of pairwise certainly distinct elements, and the
/// number of written ones.
pub(crate) fn size_bounds(xs: &[Value], unbuilt: bool) -> (usize, usize) {
    if !unbuilt {
        return (xs.len(), xs.len());
    }
    let mut apart: Vec<&Value> = Vec::new();
    for x in xs {
        if apart.iter().all(|y| Kernel::quick_unequal(x, y)) {
            apart.push(x);
        }
    }
    (apart.len(), xs.len())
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
}

impl<'a> Kernel<'a> {
    pub(crate) const fn new(ctx: Ctx) -> Self {
        Self {
            ctx,
            atoms: Vec::new(),
            steps: 0,
            poll: None,
        }
    }

    /// A query that polls `poll` as it works.
    pub(crate) const fn with_poll(ctx: Ctx, poll: Poll<'a>) -> Self {
        Self {
            ctx,
            atoms: Vec::new(),
            steps: 0,
            poll: Some(poll),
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

    fn atom(&mut self, a: &Value, b: &Value) -> Form {
        let found = self
            .atoms
            .iter()
            .position(|(x, y)| (x == a && y == b) || (x == b && y == a));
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
        if let Some(elems) = crate::tla_cmp::unbuilt_elements(s) {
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
        if let Some(elems) = crate::tla_cmp::unbuilt_elements(set) {
            for e in elems {
                if e == x || self.reaches(e, x, depth + 1)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        match set.kind() {
            SetKind::Enum | SetKind::Raw => {
                for e in set.elements(self.ctx)?.iter() {
                    if e == x || self.reaches(e, x, depth + 1)? {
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
        if a == b {
            return Ok(Form::T);
        }
        if matches!(a, Value::Model(_)) || matches!(b, Value::Model(_)) {
            return Ok(if tlc::equals(a, b, self.ctx)? {
                Form::T
            } else {
                Form::F
            });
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
        if let (Value::Model(m), _) | (_, Value::Model(m)) = (x, y)
            && m.mv_type().is_none()
        {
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
        let mut parts = Vec::new();
        for e in elems {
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

    fn set_eq(&mut self, a: &Value, b: &Value) -> Result<Form> {
        let (xs, ys) = (self.elements(a)?, self.elements(b)?);
        let unbuilt =
            |v: &Value| matches!(v, Value::Set(s) if crate::tla_cmp::unbuilt_elements(s).is_some());
        let (ua, ub) = (unbuilt(a), unbuilt(b));
        if !ua && !ub && xs.len() != ys.len() {
            return Ok(Form::F);
        }
        // An unbuilt literal's size lies between its certainly distinct
        // elements and its written ones.
        let (la, ha) = size_bounds(&xs, ua);
        let (lb, hb) = size_bounds(&ys, ub);
        if ha < lb || hb < la {
            return Ok(Form::F);
        }
        let order = self.ctx.order;
        let mut parts = Vec::new();
        for (from, into) in [(&xs, &ys), (&ys, &xs)] {
            for x in from {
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
        let n = self.atoms.len();
        if n > ATOM_BOUND {
            return Err(undecided(what));
        }
        let (mut yes, mut no) = (None, None);
        let (mut maybe_yes, mut maybe_no) = (false, false);
        for assign in 0..1u64 << n {
            let value = f.holds(assign);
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

    #[allow(
        clippy::too_many_lines,
        reason = "one check per axiom a model must satisfy"
    )]
    fn consistency(&mut self, assign: u64) -> Result<Consistency> {
        let mut nodes: Vec<Value> = Vec::new();
        let index = |v: &Value, nodes: &mut Vec<Value>| {
            nodes.iter().position(|n| n == v).unwrap_or_else(|| {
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
        let mut unknown = self.extensionality(&nodes, &mut parent)?;
        for (i, &(a, b)) in ends.iter().enumerate() {
            if (assign >> i) & 1 == 0 && find(&mut parent, a) == find(&mut parent, b) {
                return Ok(Consistency::Inconsistent);
            }
        }
        let ctx = self.ctx;
        if forced_conflict(&nodes, &mut parent, |v| {
            matches!(
                v,
                Value::Bool(_) | Value::Int(_) | Value::BigInt(_) | Value::Str(_)
            )
            .then(|| show(v, ctx))
        }) {
            return Ok(Consistency::Inconsistent);
        }
        for i in 0..nodes.len() {
            for j in i + 1..nodes.len() {
                if find(&mut parent, i) != find(&mut parent, j)
                    || ends.iter().any(|&p| p == (i, j) || p == (j, i))
                {
                    continue;
                }
                let mut sub = Kernel {
                    ctx: self.ctx,
                    atoms: Vec::new(),
                    steps: 0,
                    poll: self.poll,
                };
                let f = sub.eq(&nodes[i], &nodes[j])?;
                match f.constant() {
                    Some(true) => {}
                    Some(false) => return Ok(Consistency::Inconsistent),
                    None => {
                        // The sub-query's atoms hold exactly between values
                        // of one class; a scalar outside every atom is only
                        // itself, a compound outside them is not settled.
                        let mut sub_assign = 0u64;
                        let mut open = false;
                        for (s, (x, y)) in sub.atoms.iter().enumerate() {
                            let ix = nodes.iter().position(|n| n == x);
                            let iy = nodes.iter().position(|n| n == y);
                            let compound = |v: &Value| matches!(v, Value::Set(_) | Value::Fcn(_));
                            match (ix, iy) {
                                (Some(ix), Some(iy)) => {
                                    if find(&mut parent, ix) == find(&mut parent, iy) {
                                        sub_assign |= 1 << s;
                                    }
                                }
                                _ if (ix.is_none() && compound(x))
                                    || (iy.is_none() && compound(y)) =>
                                {
                                    open = true;
                                }
                                _ => {}
                            }
                        }
                        if open || sub.atoms.len() > 63 {
                            unknown = true;
                        } else if !f.holds(sub_assign) {
                            return Ok(Consistency::Inconsistent);
                        }
                    }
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
        let mut state = vec![0u8; nodes.len()];
        for i in 0..nodes.len() {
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
    /// that the identification in `parent` makes equal, until none is left
    /// (`{TRUE} = {1}` once `TRUE = 1`). Returns whether some comparison
    /// reached a compound outside the atoms, which leaves consistency
    /// unknown.
    fn extensionality(&mut self, nodes: &[Value], parent: &mut [usize]) -> Result<bool> {
        let compound = |v: &Value| matches!(v, Value::Set(_) | Value::Fcn(_));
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
                    let mut sub = Kernel {
                        ctx: self.ctx,
                        atoms: Vec::new(),
                        steps: 0,
                        poll: self.poll,
                    };
                    let f = sub.eq(&nodes[i], &nodes[j])?;
                    let holds = if let Some(b) = f.constant() {
                        b
                    } else {
                        let mut sub_assign = 0u64;
                        let mut open = sub.atoms.len() > 63;
                        for (s, (x, y)) in sub.atoms.iter().enumerate() {
                            let ix = nodes.iter().position(|n| n == x);
                            let iy = nodes.iter().position(|n| n == y);
                            match (ix, iy) {
                                (Some(ix), Some(iy)) => {
                                    if s < 64 && find(parent, ix) == find(parent, iy) {
                                        sub_assign |= 1 << s;
                                    }
                                }
                                _ if (ix.is_none() && compound(x))
                                    || (iy.is_none() && compound(y)) =>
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
                            f.holds(sub_assign)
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
    dive_value::print::to_tlc_string(v, ctx).unwrap_or_else(|_| v.kind_name().to_owned())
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
        Resolved::Unspecified { yes, no } => {
            let error = unspecified(&format!(
                "{text} is TRUE if {} and FALSE if {}; TLA+ does not say which",
                kernel.describe(yes),
                kernel.describe(no)
            ));
            register_open(&error, kernel);
            Err(error)
        }
    }
}

thread_local! {
    /// The values the atoms of recent `unspecified-value` errors relate, by
    /// message, when they are all scalars (see [`Open::error`]).
    static OPEN_ATOMS: std::cell::RefCell<std::collections::VecDeque<OpenEntry>> =
        const { std::cell::RefCell::new(std::collections::VecDeque::new()) };
}

/// Records which values the atoms of `error` relate, when all are scalars.
fn register_open(error: &EvalError, kernel: &Kernel) {
    let mut nodes: Vec<String> = Vec::new();
    for (a, b) in &kernel.atoms {
        for v in [a, b] {
            if !leaves(v, kernel.ctx, &mut nodes, 0) {
                return;
            }
        }
    }
    let scalar = |v: &Value| !matches!(v, Value::Set(_) | Value::Fcn(_));
    let all = kernel.atoms.iter().all(|(a, b)| scalar(a) && scalar(b));
    record_open(error, nodes, all);
}

/// Adds the scalars in `v` (itself, or inside an explicit set or a
/// function, keys included) to `out`. False for any other value.
fn leaves(v: &Value, ctx: Ctx, out: &mut Vec<String>, depth: u8) -> bool {
    match v {
        Value::Set(s) => {
            let Some(elems) = s
                .stored_elements()
                .or_else(|| s.raw_elements())
                .or_else(|| crate::tla_cmp::unbuilt_elements(s))
            else {
                return false;
            };
            depth < 8 && elems.iter().all(|e| leaves(e, ctx, out, depth + 1))
        }
        Value::Fcn(f) => {
            depth < 8
                && f.iter()
                    .all(|(k, e)| leaves(&k, ctx, out, depth + 1) && leaves(e, ctx, out, depth + 1))
        }
        _ => {
            let shown = show(v, ctx);
            if !out.contains(&shown) {
                out.push(shown);
            }
            true
        }
    }
}

/// Records the scalar values the atoms of `error` relate.
pub(crate) fn record_open(error: &EvalError, nodes: Vec<String>, scalar: bool) {
    OPEN_ATOMS.with(|open| {
        let mut open = open.borrow_mut();
        if open.len() == 64 {
            open.pop_front();
        }
        open.push_back((error.message().to_owned(), nodes, scalar));
    });
}

/// The start of the refusal for several open comparisons over shared
/// scalars, which the evaluator settles jointly.
const SEVERAL: &str = "a result that combines comparisons of ";

/// The prefix of the undecided refusal's message.
const UNDECIDED: &str = "undecided-unspecified-dependence: ";

/// The refusal for a result that combines open comparisons relating the
/// scalars `atoms`, recorded so that an enclosing connective can combine it
/// again.
pub(crate) fn several(atoms: Vec<String>, scalar: bool) -> EvalError {
    let error = undecided(&format!("{SEVERAL}{}", atoms.join(", ")));
    record_open(&error, atoms, scalar);
    error
}

/// Whether `error` is a [`several`] refusal.
pub(crate) fn is_several(error: &EvalError) -> bool {
    error
        .message()
        .strip_prefix(UNDECIDED)
        .is_some_and(|rest| rest.starts_with(SEVERAL))
}

/// The scalars of a [`several`] refusal.
pub(crate) fn several_atoms(error: &EvalError) -> Option<Vec<String>> {
    if !is_several(error) {
        return None;
    }
    open_atoms(error)
}

/// The most scalars a joint settlement identifies; the same bound as
/// Core's.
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
/// one kind stay apart, values of different kinds may be one. Each gives
/// the block of every scalar. `None` past [`JOINT_BOUND`] scalars or for a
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
    go(&kinds, &mut Vec::with_capacity(atoms.len()), &mut out);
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
/// identification. Nothing computed then may be cached.
pub(crate) fn forced_active() -> bool {
    FORCED.with(|f| f.borrow().is_some())
}

/// Runs `f` with the kernel assuming the identification `part`.
pub(crate) fn with_forced<R>(part: &[(String, usize)], f: impl FnOnce() -> R) -> R {
    let old = FORCED.with(|forced| forced.replace(Some(part.to_vec())));
    let r = f();
    FORCED.with(|forced| forced.replace(old));
    r
}

/// Whether the classes in `parent` contradict the assumed identification
/// on two scalars among `nodes` (shown by `scalar`).
fn forced_conflict(
    nodes: &[Value],
    parent: &mut [usize],
    scalar: impl Fn(&Value) -> Option<String>,
) -> bool {
    FORCED.with(|forced| {
        let forced = forced.borrow();
        let Some(part) = forced.as_ref() else {
            return false;
        };
        let block = |shown: &str| part.iter().find(|(a, _)| a == shown).map(|&(_, b)| b);
        let blocks: Vec<Option<usize>> = nodes
            .iter()
            .map(|n| scalar(n).and_then(|s| block(&s)))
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

/// The scalar values the atoms of a recorded `unspecified-value` error
/// relate.
fn open_atoms(error: &EvalError) -> Option<Vec<String>> {
    open_entry(error).map(|(nodes, _)| nodes)
}

/// The scalars a recorded open error relates, and whether its atoms are
/// all between scalars.
pub(crate) fn open_entry(error: &EvalError) -> Option<(Vec<String>, bool)> {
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

/// A determined comparison shape (ADR 0172 rule 8): two distinct values of
/// one shape are unequal in every model of TLA+, because every position
/// they share holds scalars of one kind, and positions they do not share
/// make their domains differ in size or in determined keys.
#[derive(Clone, PartialEq, Eq)]
enum Shape {
    /// No constraint: an untyped model value, or an element of `{}`.
    Hole,
    Bool,
    Int,
    Str,
    /// An explicit finite set, with its elements' shape.
    Set(Box<Shape>),
    /// `<<>>`, which differs from every nonempty function by domain size.
    Empty,
    /// A nonempty tuple, by index.
    Tuple(Vec<Shape>),
    /// A nonempty record, by field.
    Record(Vec<(dive_value::Atom, Shape)>),
}

/// The shape of `v`, or `None` where this check does not model it.
fn shape(v: &Value) -> Option<Shape> {
    Some(match v {
        Value::Bool(_) => Shape::Bool,
        Value::Int(_) | Value::BigInt(_) => Shape::Int,
        Value::Str(_) => Shape::Str,
        Value::Model(m) if m.mv_type().is_none() => Shape::Hole,
        Value::Model(_) => return None,
        Value::Set(s) => {
            if s.as_interval().is_some() {
                return Some(Shape::Set(Box::new(Shape::Int)));
            }
            let mut acc = Shape::Hole;
            for e in s.stored_elements()? {
                acc = unify(acc, shape(e)?)?;
            }
            Shape::Set(Box::new(acc))
        }
        Value::Fcn(f) if f.is_empty() => Shape::Empty,
        Value::Fcn(f) => {
            if let Some(items) = f.as_tuple() {
                Shape::Tuple(items.iter().map(shape).collect::<Option<_>>()?)
            } else {
                let fields = f.as_record()?;
                let mut out = Vec::with_capacity(fields.len());
                for (k, x) in fields {
                    out.push((k.clone(), shape(x)?));
                }
                Shape::Record(out)
            }
        }
    })
}

/// The shape both `a` and `b` fit, or `None` when values of the two could
/// be open: a tuple against a record of one size, a string against a
/// function, a scalar against another kind.
fn unify(left: Shape, right: Shape) -> Option<Shape> {
    use Shape as S;
    Some(match (left, right) {
        (S::Hole, kept)
        | (kept, S::Hole)
        | (S::Empty, kept @ (S::Empty | S::Tuple(_) | S::Record(_)))
        | (kept @ (S::Tuple(_) | S::Record(_)), S::Empty) => kept,
        (scalar @ (S::Bool | S::Int | S::Str), other) if scalar == other => scalar,
        (S::Set(left), S::Set(right)) => S::Set(Box::new(unify(*left, *right)?)),
        (S::Tuple(mut acc), S::Tuple(items)) => {
            // Tuples of different lengths differ by domain size, so only
            // the shared indexes constrain each other.
            if items.len() > acc.len() {
                acc.resize(items.len(), S::Hole);
            }
            for (index, item) in items.into_iter().enumerate() {
                let prev = std::mem::replace(&mut acc[index], S::Hole);
                acc[index] = unify(prev, item)?;
            }
            S::Tuple(acc)
        }
        (S::Record(mut acc), S::Record(fields)) => {
            // Records whose field names differ have different domains:
            // field names are strings, compared by value.
            for (name, item) in fields {
                if let Some(at) = acc.iter().position(|(known, _)| *known == name) {
                    let prev = std::mem::replace(&mut acc[at].1, S::Hole);
                    acc[at].1 = unify(prev, item)?;
                } else {
                    acc.push((name, item));
                }
            }
            S::Record(acc)
        }
        _ => return None,
    })
}

/// Whether all of `elems` fit one [`Shape`], so no pair among them is open.
fn uniform_shape(elems: &[&Value]) -> bool {
    let mut acc = Shape::Hole;
    for e in elems {
        let Some(s) = shape(e) else {
            return false;
        };
        let Some(u) = unify(acc, s) else {
            return false;
        };
        acc = u;
    }
    true
}

/// The fail-closed builder check (ADR 0172 rule 1): refuses a set whose
/// element identity depends on an equality TLA+ leaves open.
///
/// # Errors
/// `unspecified-value` naming the pair, or a refusal.
pub(crate) fn check_identity(elems: &[Value], ctx: Ctx) -> Result<()> {
    if elems.len() < 2 {
        return Ok(());
    }
    let untyped = |v: &Value| matches!(v, Value::Model(m) if m.mv_type().is_none());
    let rest: Vec<&Value> = elems.iter().filter(|v| !untyped(v)).collect();
    if let Some(first) = rest.first() {
        let c = class(first);
        if scalar(c) && rest.iter().all(|v| class(v) == c) {
            return Ok(());
        }
    } else {
        return Ok(());
    }
    if uniform_shape(&rest) {
        return Ok(());
    }
    for (i, a) in rest.iter().enumerate() {
        for b in &rest[i + 1..] {
            // A model value is unequal to every other value; a typed one is
            // TLC's error only where the spec compares it outside its type,
            // which building a set does not (TLC builds `{A_x, 1}`).
            if matches!(a, Value::Model(_)) || matches!(b, Value::Model(_)) {
                continue;
            }
            if Kernel::quick_unequal(a, b) {
                continue;
            }
            let mut kernel = Kernel::new(ctx);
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
                Resolved::Bool(true) => {
                    return Err(EvalError::unsupported(format!(
                        "a set holding {} and {}, which TLA+ proves equal but dive represents apart",
                        show(a, ctx),
                        show(b, ctx)
                    )));
                }
                Resolved::Unspecified { yes, no } => {
                    let error = unspecified(&format!(
                        "a set holding {} and {} has no determined size: they are one element if {} and two if {}; TLA+ does not say which",
                        show(a, ctx),
                        show(b, ctx),
                        kernel.describe(yes),
                        kernel.describe(no)
                    ));
                    register_open(&error, &kernel);
                    return Err(error);
                }
            }
        }
    }
    Ok(())
}
