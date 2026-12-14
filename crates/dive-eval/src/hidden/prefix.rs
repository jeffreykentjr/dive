//! A hidden common prefix: a `VIEW` that drops the longest common prefix of
//! a group of sequences (issue #1848).
//!
//! A [`Prefix`] mask hides, in each sequence of a group, its first `len`
//! elements, a prefix `P` the group shares. Each sequence is then
//! [`Abs::Prefixed`]: `P \o r` with `r` its own rest. Neither the content of
//! `P` nor its length `n` is known; the masked state stands for every
//! sequence `P`. The evaluator decides only the forms in which `P` cancels,
//! each exact for every `P`:
//!
//! - `Len(P \o r)` is `n + Len(r)`, a hidden length; adding or subtracting a
//!   known integer keeps it one. The difference of two lengths over the same
//!   `P` is known, and so is their comparison (`<`, `\leq`, `>`, `\geq`, `=`).
//! - `SubSeq(P \o r, n + i, n + j)` is `SubSeq(r, i, j)` when `i > j`, or when
//!   `1 <= i` and `j <= Len(r)`; `(P \o r)[n + k]` is `r[k]` for
//!   `1 <= k <= Len(r)`.
//! - `(P \o r) \o s` and `Append(P \o r, x)` keep `P`.
//! - `P \o r = P \o s` exactly when `r = s`, and `IsPrefix(P \o r, P \o s)`
//!   exactly when `IsPrefix(r, s)`.
//! - `LongestCommonPrefix` of a nonempty set of sequences over the same `P`
//!   is `P \o LongestCommonPrefix` of their rests.
//!
//! Anything else that reads `P` is undecided, or a hidden value that a
//! decision then finds undecided: a length compared with a known integer,
//! an index or a `SubSeq` bound that is not `n` plus a known offset inside
//! `r`, equality with a sequence that is not over `P`, `Head` and `Tail`.

use super::{Abs, EvalError, ExprId, Fail, Masked, Node, R, Session, Shape, StdOp, Term, Value};
use super::{close, index_key};

use std::sync::Arc;
use std::sync::atomic::Ordering;

/// A group of sequences that share one hidden prefix: the sequences at
/// `paths` (function arguments) inside variable `var`, whose first `len`
/// elements are the prefix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prefix {
    /// The variable.
    pub var: usize,
    /// The sequences, each a list of function arguments inside the variable.
    pub paths: Vec<Vec<Value>>,
    /// The length of the shared prefix in the concrete state.
    pub len: usize,
}

/// A sequence `P \o r`: the group's hidden prefix `P` and the rest `r`.
#[derive(Clone, Debug)]
pub struct Prefixed {
    /// `P`, the same term for every sequence of the group.
    prefix: Term,
    /// `r`.
    rest: Vec<Abs>,
}

impl Prefixed {
    /// The elements after the hidden prefix.
    #[must_use]
    pub fn rest(&self) -> &[Abs] {
        &self.rest
    }

    /// Whether `other` has the same hidden prefix.
    #[must_use]
    pub fn same_prefix(&self, other: &Self) -> bool {
        same_prefix(&self.prefix, &other.prefix)
    }
}

fn prefixed(prefix: &Term, rest: Vec<Abs>) -> Abs {
    Abs::Prefixed(Arc::new(Prefixed {
        prefix: prefix.clone(),
        rest,
    }))
}

/// Whether two prefix terms are the same prefix.
fn same_prefix(a: &Term, b: &Term) -> bool {
    if Arc::ptr_eq(&a.0, &b.0) {
        return true;
    }
    match (&*a.0, &*b.0) {
        (Node::Prefix { mask, group }, Node::Prefix { mask: m, group: g }) => {
            mask == m && group == g
        }
        (Node::Fresh(i), Node::Fresh(j)) => i == j,
        _ => false,
    }
}

/// `n + k` for the length `n` of `prefix`.
fn length(prefix: &Term, k: i64) -> Abs {
    Abs::Hidden(Term(Arc::new(Node::Len {
        prefix: prefix.clone(),
        k,
    })))
}

/// The prefix and offset of a hidden length `n + k`.
pub(super) fn as_length(a: &Abs) -> Option<(&Term, i64)> {
    match a {
        Abs::Hidden(Term(node)) => match &**node {
            Node::Len { prefix, k } => Some((prefix, *k)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `a` is a sequence with a hidden prefix or a hidden length.
pub(super) fn involves(a: &Abs) -> bool {
    a.prefixed().is_some() || as_length(a).is_some()
}

/// The elements of a concrete sequence (a function with domain `1..n`).
#[must_use]
pub fn items(v: &Value) -> Option<Vec<Value>> {
    let Value::Fcn(f) = v else {
        return None;
    };
    if let Some(t) = f.as_tuple() {
        return Some(t.to_vec());
    }
    let mut out = Vec::with_capacity(f.len());
    for (i, (k, x)) in f.iter().enumerate() {
        if k != index_key(i) {
            return None;
        }
        out.push(x.clone());
    }
    Some(out)
}

/// The elements of an abstract sequence whose parts are all present.
fn abs_items(v: &Abs) -> Option<Vec<Abs>> {
    match v {
        Abs::Known(v) => Some(items(v)?.into_iter().map(Abs::Known).collect()),
        Abs::Fcn(p) => {
            if p.shape != Shape::Tuple && !p.entries.is_empty() {
                return None;
            }
            Some(p.entries.iter().map(|(_, v)| v.clone()).collect())
        }
        _ => None,
    }
}

fn int(v: &Abs) -> Option<i64> {
    v.known().and_then(Value::as_int).and_then(|i| i.to_i64())
}

fn usize_of(n: usize) -> R<i64> {
    i64::try_from(n).map_err(|_| Fail::Eval(EvalError::bug("sequence length")))
}

/// `a` with the value at `path` replaced by `new` of it.
fn replace_at(
    a: &Abs,
    path: &[Value],
    ctx: dive_value::Ctx,
    new: &mut dyn FnMut(&Abs) -> Result<Abs, EvalError>,
) -> Result<Abs, EvalError> {
    let Some((first, rest)) = path.split_first() else {
        return new(a);
    };
    let Some(mut p) = a.entries() else {
        return Err(EvalError::bug("a prefix path outside the value"));
    };
    let mut found = false;
    for (k, v) in &mut p.entries {
        if k == first {
            *v = replace_at(v, rest, ctx, new)?;
            found = true;
        }
    }
    if !found {
        return Err(EvalError::bug("a prefix path outside the value"));
    }
    close(p.shape, p.entries, ctx)
}

/// The value at `path` inside `a`, if it has one there.
fn at<'a>(a: &'a Abs, path: &[Value]) -> Option<&'a Abs> {
    let Some((first, rest)) = path.split_first() else {
        return Some(a);
    };
    match a {
        Abs::Fcn(p) => p
            .entries
            .iter()
            .find(|(k, _)| k == first)
            .and_then(|(_, v)| at(v, rest)),
        _ => None,
    }
}

impl Abs {
    /// The sequence with a hidden prefix, if this is one.
    #[must_use]
    pub fn prefixed(&self) -> Option<&Prefixed> {
        match self {
            Self::Prefixed(p) => Some(p),
            _ => None,
        }
    }

    /// The part of this value at `path`, when the parts above it are
    /// functions with hidden values.
    #[must_use]
    pub fn part(&self, path: &[Value]) -> Option<&Self> {
        at(self, path)
    }

    /// This value with a fresh hidden prefix for the group at `paths`, so
    /// that the sequence at `paths[i]` keeps only its last `rest[i]`
    /// elements: the same generalisation for a successor that
    /// [`Abs::hide`] is for a part. `None` unless every sequence of the
    /// group is over one hidden prefix with known elements, at least
    /// `rest[i]` of them, and the elements moved into the prefix are the
    /// same in every sequence.
    ///
    /// # Errors
    /// A value that cannot be rebuilt.
    pub fn hide_prefix(
        &self,
        paths: &[Vec<Value>],
        rest: &[usize],
        ctx: dive_value::Ctx,
    ) -> Result<Option<Self>, EvalError> {
        if paths.len() != rest.len() || paths.is_empty() {
            return Ok(None);
        }
        let mut lead: Option<Vec<Value>> = None;
        let mut prefix: Option<&Term> = None;
        for (path, &keep) in paths.iter().zip(rest) {
            let Some(Self::Prefixed(p)) = at(self, path) else {
                return Ok(None);
            };
            match prefix {
                Some(q) if !same_prefix(q, &p.prefix) => return Ok(None),
                _ => prefix = Some(&p.prefix),
            }
            let Some(known) = p
                .rest
                .iter()
                .map(|v| v.known().cloned())
                .collect::<Option<Vec<Value>>>()
            else {
                return Ok(None);
            };
            let Some(cut) = known.len().checked_sub(keep) else {
                return Ok(None);
            };
            let moved = known[..cut].to_vec();
            match &lead {
                Some(l) if *l != moved => return Ok(None),
                _ => lead = Some(moved),
            }
        }
        let fresh = Term::fresh();
        let mut out = self.clone();
        for (path, &keep) in paths.iter().zip(rest) {
            out = replace_at(&out, path, ctx, &mut |v| {
                let Self::Prefixed(p) = v else {
                    return Err(EvalError::bug("a prefix path without a prefix"));
                };
                let cut = p.rest.len() - keep;
                Ok(prefixed(&fresh, p.rest[cut..].to_vec()))
            })?;
        }
        Ok(Some(out))
    }

    /// Whether `concrete` is `Q \o c` for this `P \o r`, with `c` covered
    /// by `r` and `Q` the one prefix recorded for `P` in `seen`.
    pub(super) fn covers_prefixed(
        p: &Prefixed,
        concrete: &Value,
        ev: &crate::Evaluator,
        seen: &mut Vec<(Term, Value)>,
    ) -> Result<bool, EvalError> {
        let Some(c) = items(concrete) else {
            return Ok(false);
        };
        let Some(cut) = c.len().checked_sub(p.rest.len()) else {
            return Ok(false);
        };
        for (a, v) in p.rest.iter().zip(&c[cut..]) {
            if !a.covers_in(v, ev, seen)? {
                return Ok(false);
            }
        }
        let lead = Value::tuple(c[..cut].to_vec());
        if let Some((_, q)) = seen.iter().find(|(t, _)| same_prefix(t, &p.prefix)) {
            return ev.equal_values(q, &lead);
        }
        seen.push((p.prefix.clone(), lead));
        Ok(true)
    }
}

impl Session {
    /// A masked state from a concrete one, with the parts at `paths` hidden
    /// and, for each group of `prefixes`, its shared prefix hidden.
    ///
    /// # Errors
    /// A value that cannot be rebuilt, or a group whose sequences do not
    /// share a prefix of its length.
    pub fn mask_with(
        &self,
        state: &[Value],
        paths: &[(usize, Vec<Value>)],
        prefixes: &[Prefix],
    ) -> Result<Masked, EvalError> {
        let masked = self.mask(state, paths)?;
        if prefixes.is_empty() {
            return Ok(masked);
        }
        let mut out: Vec<Option<Abs>> = masked.to_vec();
        let mask = super::NEXT_TERM.fetch_add(1, Ordering::Relaxed);
        for (group, g) in prefixes.iter().enumerate() {
            let term = Term(Arc::new(Node::Prefix { mask, group }));
            let mut lead: Option<Vec<Value>> = None;
            let Some(Some(v)) = out.get(g.var).cloned() else {
                return Err(EvalError::bug("a prefix group of an unassigned variable"));
            };
            let mut v = v;
            for path in &g.paths {
                v = replace_at(&v, path, self.core.ctx, &mut |a| {
                    let Some(seq) = a.known().and_then(items) else {
                        return Err(EvalError::bug("a prefix group member is not a sequence"));
                    };
                    if seq.len() < g.len {
                        return Err(EvalError::bug("a prefix longer than its sequence"));
                    }
                    let head = seq[..g.len].to_vec();
                    match &lead {
                        Some(l) if *l != head => {
                            return Err(EvalError::bug("a prefix group without a common prefix"));
                        }
                        _ => lead = Some(head),
                    }
                    Ok(prefixed(
                        &term,
                        seq[g.len..].iter().cloned().map(Abs::Known).collect(),
                    ))
                })?;
            }
            out[g.var] = Some(v);
        }
        Ok(out.into())
    }

    /// Equality of two values one of which has a hidden prefix or is a
    /// hidden length ([`involves`]): `Some` where the rules decide it.
    pub(super) fn prefix_equal(&self, a: &Abs, b: &Abs) -> R<Option<bool>> {
        if let (Some((p, j)), Some((q, k))) = (as_length(a), as_length(b)) {
            return Ok(same_prefix(p, q).then_some(j == k));
        }
        let (Some(p), Some(q)) = (a.prefixed(), b.prefixed()) else {
            return Ok(None);
        };
        if !p.same_prefix(q) {
            return Ok(None);
        }
        if p.rest.len() != q.rest.len() {
            return Ok(Some(false));
        }
        let mut unknown = false;
        for (x, y) in p.rest.iter().zip(&q.rest) {
            match self.equal(x, y)? {
                Some(false) => return Ok(Some(false)),
                Some(true) => {}
                None => unknown = true,
            }
        }
        Ok(if unknown { None } else { Some(true) })
    }

    /// Whether two prefix terms or lengths are computed alike.
    pub(super) fn prefix_same(&self, a: &Abs, b: &Abs) -> R<Option<bool>> {
        if let (Some((p, j)), Some((q, k))) = (as_length(a), as_length(b)) {
            return Ok(Some(same_prefix(p, q) && j == k));
        }
        match (a.prefixed(), b.prefixed()) {
            (Some(p), Some(q)) => {
                if !p.same_prefix(q) || p.rest.len() != q.rest.len() {
                    return Ok(Some(false));
                }
                for (x, y) in p.rest.iter().zip(&q.rest) {
                    if !self.same(x, y)? {
                        return Ok(Some(false));
                    }
                }
                Ok(Some(true))
            }
            (Some(_), None) | (None, Some(_)) => Ok(Some(false)),
            (None, None) => Ok(None),
        }
    }

    /// `(P \o r)[a]`.
    pub(super) fn prefix_apply(p: &Prefixed, a: &Abs, e: ExprId) -> R<Abs> {
        if let Some((q, k)) = as_length(a)
            && same_prefix(&p.prefix, q)
            && k >= 1
            && let Ok(i) = usize::try_from(k - 1)
            && let Some(v) = p.rest.get(i)
        {
            return Ok(v.clone());
        }
        Err(Fail::Undecided {
            expr: e,
            what: "an index into a sequence whose prefix the VIEW drops",
        })
    }

    /// A standard operator over values with a hidden prefix or length, where
    /// a rule decides it; `None` leaves it to the general case.
    #[allow(clippy::too_many_lines, reason = "one arm per rule")]
    pub(super) fn prefix_std(&self, s: StdOp, vals: &[Abs], e: ExprId) -> Option<R<Abs>> {
        let ctx = self.core.ctx;
        let rebuild = |items: Vec<Abs>| -> R<Abs> {
            let entries = items
                .into_iter()
                .enumerate()
                .map(|(i, v)| (index_key(i), v))
                .collect();
            Ok(close(Shape::Tuple, entries, ctx)?)
        };
        let overflow = || {
            Err(Fail::Undecided {
                expr: e,
                what: "arithmetic on a length the VIEW drops",
            })
        };
        let compare = |j: i64, k: i64| -> Option<bool> {
            match s {
                StdOp::IntegersLt | StdOp::NaturalsLt => Some(j < k),
                StdOp::IntegersLeq | StdOp::NaturalsLeq => Some(j <= k),
                StdOp::IntegersGt | StdOp::NaturalsGt => Some(j > k),
                StdOp::IntegersGeq | StdOp::NaturalsGeq => Some(j >= k),
                _ => None,
            }
        };
        let plus = matches!(s, StdOp::IntegersPlus | StdOp::NaturalsPlus);
        let minus = matches!(s, StdOp::IntegersMinus | StdOp::NaturalsMinus);
        match vals {
            [a, b] if as_length(a).is_some() || as_length(b).is_some() => {
                match (as_length(a), as_length(b)) {
                    (Some((p, j)), Some((q, k))) if same_prefix(p, q) => {
                        if minus {
                            return Some(match j.checked_sub(k) {
                                Some(d) => Ok(Abs::Known(Value::Int(d))),
                                None => overflow(),
                            });
                        }
                        compare(j, k).map(|b| Ok(Abs::Known(Value::Bool(b))))
                    }
                    (Some((p, j)), None) if plus || minus => {
                        let c = int(b)?;
                        let k = if plus {
                            j.checked_add(c)
                        } else {
                            j.checked_sub(c)
                        };
                        Some(k.map_or_else(overflow, |k| Ok(length(p, k))))
                    }
                    (None, Some((q, k))) if plus => {
                        let c = int(a)?;
                        Some(c.checked_add(k).map_or_else(overflow, |k| Ok(length(q, k))))
                    }
                    _ => None,
                }
            }
            [a] if s == StdOp::SequencesLen => {
                let p = a.prefixed()?;
                Some(usize_of(p.rest.len()).map(|k| length(&p.prefix, k)))
            }
            [a, x] if s == StdOp::SequencesAppend => {
                let p = a.prefixed()?;
                let mut rest = p.rest.clone();
                rest.push(x.clone());
                Some(Ok(prefixed(&p.prefix, rest)))
            }
            [a, b] if s == StdOp::SequencesConcat => {
                let p = a.prefixed()?;
                let tail = abs_items(b)?;
                let mut rest = p.rest.clone();
                rest.extend(tail);
                Some(Ok(prefixed(&p.prefix, rest)))
            }
            [a, m, n] if s == StdOp::SequencesSubSeq => {
                let p = a.prefixed()?;
                let bounds = match (as_length(m), as_length(n)) {
                    (Some((q, i)), Some((r, j)))
                        if same_prefix(&p.prefix, q) && same_prefix(&p.prefix, r) =>
                    {
                        Some((i, j))
                    }
                    _ => None,
                };
                let len = match usize_of(p.rest.len()) {
                    Ok(len) => len,
                    Err(f) => return Some(Err(f)),
                };
                Some(match bounds {
                    Some((i, j)) if i > j => rebuild(Vec::new()),
                    Some((i, j)) if i >= 1 && j <= len => {
                        let (Ok(i), Ok(j)) = (usize::try_from(i - 1), usize::try_from(j)) else {
                            return Some(overflow());
                        };
                        rebuild(p.rest[i..j].to_vec())
                    }
                    _ => Err(Fail::Undecided {
                        expr: e,
                        what: "SubSeq's bounds on a sequence whose prefix the VIEW drops",
                    }),
                })
            }
            [a, b] if s == StdOp::SequencesExtIsPrefix => {
                let (Some(p), Some(q)) = (a.prefixed(), b.prefixed()) else {
                    if a.prefixed().is_none() && b.prefixed().is_none() {
                        return None;
                    }
                    return Some(Err(Fail::Undecided {
                        expr: e,
                        what: "IsPrefix on a sequence whose prefix the VIEW drops",
                    }));
                };
                if !p.same_prefix(q) {
                    return Some(Err(Fail::Undecided {
                        expr: e,
                        what: "IsPrefix on sequences with different hidden prefixes",
                    }));
                }
                if p.rest.len() > q.rest.len() {
                    return Some(Ok(Abs::Known(Value::FALSE)));
                }
                for (x, y) in p.rest.iter().zip(&q.rest) {
                    match self.equal(x, y) {
                        Ok(Some(true)) => {}
                        Ok(Some(false)) => return Some(Ok(Abs::Known(Value::FALSE))),
                        Ok(None) => {
                            return Some(Err(Fail::Undecided {
                                expr: e,
                                what: "IsPrefix",
                            }));
                        }
                        Err(f) => return Some(Err(f)),
                    }
                }
                Some(Ok(Abs::Known(Value::TRUE)))
            }
            [set] if s == StdOp::SequencesExtLongestCommonPrefix => {
                let Abs::Hidden(Term(node)) = set else {
                    return None;
                };
                let Node::Op {
                    op: super::TermOp::Set,
                    args,
                } = &**node
                else {
                    return None;
                };
                let first = args.first()?.prefixed()?;
                let mut lcp: Vec<Abs> = first.rest.clone();
                for a in args {
                    let Some(p) = a.prefixed() else {
                        return Some(Err(Fail::Undecided {
                            expr: e,
                            what: "LongestCommonPrefix of sequences without one hidden prefix",
                        }));
                    };
                    if !p.same_prefix(first) {
                        return Some(Err(Fail::Undecided {
                            expr: e,
                            what: "LongestCommonPrefix of sequences without one hidden prefix",
                        }));
                    }
                    let mut keep = 0;
                    for (x, y) in lcp.iter().zip(&p.rest) {
                        match self.equal(x, y) {
                            Ok(Some(true)) => keep += 1,
                            Ok(Some(false)) => break,
                            Ok(None) => {
                                return Some(Err(Fail::Undecided {
                                    expr: e,
                                    what: "LongestCommonPrefix",
                                }));
                            }
                            Err(f) => return Some(Err(f)),
                        }
                    }
                    lcp.truncate(keep);
                }
                Some(Ok(prefixed(&first.prefix, lcp)))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefixes_of_one_group_are_the_same_and_of_two_groups_differ() {
        let a = Term(Arc::new(Node::Prefix { mask: 1, group: 0 }));
        let b = Term(Arc::new(Node::Prefix { mask: 1, group: 0 }));
        let c = Term(Arc::new(Node::Prefix { mask: 1, group: 1 }));
        assert!(same_prefix(&a, &b));
        assert!(!same_prefix(&a, &c));
        assert!(!same_prefix(&a, &Term::fresh()));
    }

    #[test]
    fn a_length_carries_its_prefix_and_offset() {
        let p = Term(Arc::new(Node::Prefix { mask: 2, group: 0 }));
        let n = length(&p, 3);
        let Some((q, k)) = as_length(&n) else {
            unreachable!("a length")
        };
        assert!(same_prefix(&p, q));
        assert_eq!(k, 3);
        assert!(as_length(&Abs::Known(Value::Int(3))).is_none());
    }
}
