//! Shifted states: evaluation for every prefix the common-prefix `VIEW`
//! drops (issue #1848).
//!
//! A *shifted* state stands for `σ_p(r)`: the concrete state `r` with an
//! opaque sequence `p` prepended to every value of one function-valued
//! variable `f`. Each `f[d]` is the hidden value `p \o r.f[d]`, and every
//! shifted value of one state shares its `p`. A length that depends on `p`
//! is a hidden linear form `c + k * Len(p)`, and a form with `k = 0` is an
//! ordinary known integer.
//!
//! [`Session::successors`], [`Session::eval`] and [`Session::enabled`] work
//! as for a masked state, and every rule below is an identity that holds
//! for every finite `p`:
//!
//! - `Len(p \o x) = Len(p) + Len(x)`; `+`, `-`, unary minus and
//!   multiplication by a known integer combine forms; `<`, `\leq`, `>` and
//!   `\geq` between two forms of one state with the same `k` compare their
//!   `c`. Every other integer operator on a form with `k ≠ 0` (`%`, `\div`,
//!   `^`, a product of two such forms, `..`) leaves the result hidden.
//! - `(p \o x) \o y = p \o (x \o y)` and `Append(p \o x, v) = p \o Append(x, v)`
//!   for known `y` and `v`.
//! - `(p \o x)[Len(p) + a] = x[a]` and
//!   `SubSeq(p \o x, Len(p) + a, Len(p) + b) = SubSeq(x, a, b)` for a known
//!   `a ≥ 1`. A position at or before `Len(p)` reads the prefix and is left
//!   hidden.
//! - `p \o x = p \o y` iff `x = y`, and `IsPrefix(p \o x, p \o y)` iff
//!   `IsPrefix(x, y)`.
//! - `p \o x ∈ Seq(S)` iff `x ∈ Seq(S)`, when the session's prefix
//!   alphabet lies in `S`; a partial function is in `[D -> T]` when its
//!   domain is `D` and each value is in `T`. Membership in any other set is
//!   left hidden: a shifted session never enumerates a set to decide it.
//!
//! Everything else computed from a shifted value is hidden, as over a
//! masked state, so a decision that needs it is
//! [`Fail::Undecided`]. A shifted value never reaches the concrete
//! evaluator, so no decision goes through its hash, fingerprint or order.
//!
//! A shifted session refuses any operator that reads outside the state:
//! `TLCGet` (of any key, the level included), the other impure operators
//! (`TLCSet`, `Print`, randomness) and I/O. Such a read can be free of `p`
//! and still differ between two states of one class. Under TLC's 32-bit
//! integers a form with `k ≠ 0` is refused, since along an unbounded prefix
//! the lengths overflow.
//!
//! [`Session::shift`] builds a shifted state from a concrete one, and
//! [`Session::unshift`] reads back the `t` of a successor `σ_p(t)`.

use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::Ordering;

use dive_ir::{ExprId, StdOp, StdSupport};
use dive_value::{Int, IntMode, Value};

use super::{
    AEnv, ASt, Abs, Fail, Masked, NEXT_TERM, Node, OpVal, R, Session, Term, close, watched,
};
use crate::Evaluator;
use crate::error::EvalError;

thread_local! {
    /// Whether a shifted session's call is running on this thread.
    static SHIFTED: Cell<bool> = const { Cell::new(false) };
}

/// Whether `op` reads or acts outside the state.
fn external(op: StdOp) -> bool {
    op == StdOp::TlcTLCGet
        || op.impure()
        || matches!(op.support(), StdSupport::Io | StdSupport::Introspection)
}

/// Called by the concrete evaluator for every standard operator it applies:
/// inside a shifted session's concrete evaluation, an operator that reads
/// outside the state counts as a read of missing data, so the session
/// evaluates the expression itself and refuses the operator.
pub(crate) fn note_external(op: StdOp) {
    if SHIFTED.with(Cell::get) && external(op) {
        super::note_missing();
    }
}

/// Restores the thread's shifted flag when a public call ends.
pub(super) struct Guard(bool);

impl Drop for Guard {
    fn drop(&mut self) {
        SHIFTED.with(|s| s.set(self.0));
    }
}

/// What a shifted session refuses: an operator that reads outside the state.
pub const EXTERNAL: &str =
    "an operator that reads outside the state (TLCGet, TLCSet, Print, randomness or I/O)";

/// What a shifted session refuses under TLC's integers.
pub const TLC_LENGTH: &str =
    "a length that depends on the dropped prefix under TLC's 32-bit integers";

impl Evaluator {
    /// A session for evaluating over shifted states ([`shift`](self)), whose
    /// prefixes are sequences over `alphabet`.
    #[must_use]
    pub fn shift_session(&self, alphabet: Vec<Value>) -> Session {
        let mut session = self.hidden_session();
        session.shift = Some(alphabet.into());
        session
    }
}

impl Session {
    /// The shifted state `σ_p(state)` for an opaque `p`, prepended to every
    /// value of the function-valued variable `var`.
    ///
    /// # Errors
    /// A session that is not shifted, a variable that is not a function with
    /// a nonempty domain, or a value of it that is not a sequence.
    pub fn shift(&self, state: &[Value], var: usize) -> Result<Masked, EvalError> {
        if self.shift.is_none() {
            return Err(EvalError::bug("shift on a masked session"));
        }
        let mask = NEXT_TERM.fetch_add(1, Ordering::Relaxed);
        let mut out: Vec<Option<Abs>> = state.iter().map(|v| Some(Abs::Known(v.clone()))).collect();
        let Some(Value::Fcn(f)) = state.get(var) else {
            return Err(EvalError::unsupported(
                "a shifted variable that is not a function",
            ));
        };
        if f.is_empty() {
            return Err(EvalError::unsupported(
                "a shifted variable with an empty domain",
            ));
        }
        let Some(mut partial) = Abs::Known(Value::Fcn(f.clone())).entries() else {
            return Err(EvalError::bug("the entries of a function"));
        };
        for (_, value) in &mut partial.entries {
            let Abs::Known(suffix) = value else {
                return Err(EvalError::bug("a known entry"));
            };
            if !is_sequence(suffix) {
                return Err(EvalError::unsupported(
                    "a shifted variable with a value that is not a sequence",
                ));
            }
            *value = shifted(mask, suffix.clone());
        }
        if let Some(slot) = out.get_mut(var) {
            *slot = Some(Abs::Fcn(Arc::new(partial)));
        }
        Ok(out.into())
    }

    /// The concrete `t` of a successor `m = σ_p(t)` of the shifted state
    /// `base`: every value of `var` in `m` is `p \o x` with `base`'s `p`,
    /// and every other variable is known. `None` when `m` is not of that
    /// form.
    #[must_use]
    pub fn unshift(&self, base: &Masked, m: &Masked, var: usize) -> Option<Vec<Value>> {
        let mask = mask_of(base.get(var)?.as_ref()?)?;
        let mut out = Vec::with_capacity(m.len());
        for (i, value) in m.iter().enumerate() {
            let value = value.as_ref()?;
            if i != var {
                out.push(value.known()?.clone());
                continue;
            }
            let Abs::Fcn(p) = value else {
                return None;
            };
            let mut entries = Vec::with_capacity(p.entries.len());
            for (k, v) in &p.entries {
                let Abs::Hidden(Term(node)) = v else {
                    return None;
                };
                let Node::Shifted { mask: m, suffix } = &**node else {
                    return None;
                };
                if *m != mask {
                    return None;
                }
                entries.push((k.clone(), Abs::Known(suffix.clone())));
            }
            match close(p.shape, entries, self.core.ctx).ok()? {
                Abs::Known(v) => out.push(v),
                _ => return None,
            }
        }
        Some(out)
    }

    /// Marks the thread as running this session's call, if it is shifted.
    pub(super) fn shift_guard(&self) -> Option<Guard> {
        self.shift
            .as_ref()
            .map(|_| Guard(SHIFTED.with(|s| s.replace(true))))
    }

    /// Refuses, in a shifted session, an operator that reads outside the
    /// state.
    pub(super) fn shift_external(&self, op: StdOp, e: ExprId) -> R<()> {
        if self.shift.is_some() && external(op) {
            return Err(Fail::Unsupported {
                expr: e,
                what: EXTERNAL,
            });
        }
        Ok(())
    }

    /// The linear form `c + k * Len(p)` of the state `mask`: a known integer
    /// when `k = 0`.
    fn lin(&self, mask: u64, c: Int, k: Int, e: ExprId) -> R<Abs> {
        if k == Int::from(0_i64) {
            return Ok(Abs::Known(Value::int(c)));
        }
        if self.core.ctx.int_mode == IntMode::Tlc {
            return Err(Fail::Unsupported {
                expr: e,
                what: TLC_LENGTH,
            });
        }
        Ok(Abs::Hidden(Term(Arc::new(Node::Lin { mask, c, k }))))
    }

    /// A standard operator `op` applied to known values, as the concrete
    /// evaluator applies it.
    fn concrete(&self, env: &AEnv, st: &ASt, op: StdOp, vals: &[Value], e: ExprId) -> R<Value> {
        let mut cenv = Self::concrete_env(env);
        let cst = Self::concrete_st(st);
        let (r, missing) = watched(|| {
            self.core
                .apply_op_values(&mut cenv, &cst, &OpVal::Std(op), vals, e)
        });
        if missing {
            return Err(Fail::Undecided {
                expr: e,
                what: "an operator over the dropped prefix",
            });
        }
        Ok(r?)
    }

    /// The shifted rules for a standard operator: `None` when none applies.
    #[allow(clippy::too_many_lines, reason = "one arm per rule")]
    pub(super) fn shift_std(
        &self,
        env: &AEnv,
        st: &ASt,
        op: StdOp,
        vals: &[Abs],
        e: ExprId,
    ) -> R<Option<Abs>> {
        if self.shift.is_none() {
            return Ok(None);
        }
        let mode = IntMode::Big;
        let int = |v: Value| -> R<Int> {
            v.as_int().ok_or_else(|| {
                Fail::Eval(EvalError::general("a sequence length is not an integer"))
            })
        };
        match (op, vals) {
            (StdOp::SequencesLen, [a]) => {
                let Some((mask, x)) = as_shifted(a) else {
                    return Ok(None);
                };
                let n = int(self.concrete(env, st, op, std::slice::from_ref(x), e)?)?;
                self.lin(mask, n, Int::from(1_i64), e).map(Some)
            }
            (StdOp::SequencesConcat | StdOp::SequencesAppend, [a, Abs::Known(y)]) => {
                let Some((mask, x)) = as_shifted(a) else {
                    return Ok(None);
                };
                let joined = self.concrete(env, st, op, &[x.clone(), y.clone()], e)?;
                Ok(Some(shifted(mask, joined)))
            }
            (StdOp::SequencesSubSeq, [a, m, n]) => {
                let Some((mask, x)) = as_shifted(a) else {
                    return Ok(None);
                };
                let (Some((mm, a0, ak)), Some((nm, b0, bk))) = (as_lin(m), as_lin(n)) else {
                    return Ok(None);
                };
                let one = Int::from(1_i64);
                if mm != mask || nm != mask || *ak != one || *bk != one || *a0 < one {
                    return Ok(None);
                }
                let sub = self.concrete(
                    env,
                    st,
                    op,
                    &[x.clone(), Value::int(a0.clone()), Value::int(b0.clone())],
                    e,
                )?;
                Ok(Some(Abs::Known(sub)))
            }
            (StdOp::SequencesExtIsPrefix, [a, b]) => {
                let (Some((m, x)), Some((n, y))) = (as_shifted(a), as_shifted(b)) else {
                    return Ok(None);
                };
                if m != n {
                    return Ok(None);
                }
                let prefix = self.concrete(env, st, op, &[x.clone(), y.clone()], e)?;
                Ok(Some(Abs::Known(prefix)))
            }
            (
                StdOp::IntegersPlus
                | StdOp::NaturalsPlus
                | StdOp::IntegersMinus
                | StdOp::NaturalsMinus,
                [a, b],
            ) => {
                let (Some((m, ac, ak)), Some((n, bc, bk))) = (linear(a), linear(b)) else {
                    return Ok(None);
                };
                let Some(mask) = one_mask(m, n) else {
                    return Ok(None);
                };
                let plus = matches!(op, StdOp::IntegersPlus | StdOp::NaturalsPlus);
                let (c, k) = if plus {
                    (ac.add(&bc, mode), ak.add(&bk, mode))
                } else {
                    (ac.sub(&bc, mode), ak.sub(&bk, mode))
                };
                let (c, k) = (c.map_err(EvalError::from)?, k.map_err(EvalError::from)?);
                self.lin(mask, c, k, e).map(Some)
            }
            (StdOp::IntegersNeg, [a]) => {
                let Some((mask, c, k)) = as_lin(a) else {
                    return Ok(None);
                };
                let c = c.neg(mode).map_err(EvalError::from)?;
                let k = k.neg(mode).map_err(EvalError::from)?;
                self.lin(mask, c, k, e).map(Some)
            }
            (StdOp::IntegersTimes | StdOp::NaturalsTimes, [a, b]) => {
                let (form, factor) = match (as_lin(a), as_lin(b)) {
                    (Some(form), None) => (form, b),
                    (None, Some(form)) => (form, a),
                    _ => return Ok(None),
                };
                let Some(n) = factor.known().and_then(Value::as_int) else {
                    return Ok(None);
                };
                let (mask, c, k) = form;
                let c = c.mul(&n, mode).map_err(EvalError::from)?;
                let k = k.mul(&n, mode).map_err(EvalError::from)?;
                self.lin(mask, c, k, e).map(Some)
            }
            (
                StdOp::IntegersLt
                | StdOp::NaturalsLt
                | StdOp::IntegersLeq
                | StdOp::NaturalsLeq
                | StdOp::IntegersGt
                | StdOp::NaturalsGt
                | StdOp::IntegersGeq
                | StdOp::NaturalsGeq,
                [a, b],
            ) => {
                let (Some((m, ac, ak)), Some((n, bc, bk))) = (as_lin(a), as_lin(b)) else {
                    return Ok(None);
                };
                if m != n || ak != bk {
                    return Ok(None);
                }
                let r = self.concrete(
                    env,
                    st,
                    op,
                    &[Value::int(ac.clone()), Value::int(bc.clone())],
                    e,
                )?;
                Ok(Some(Abs::Known(r)))
            }
            _ => Ok(None),
        }
    }

    /// Equality of two hidden values that the shifted rules decide.
    pub(super) fn shift_equal(&self, s: &Term, t: &Term) -> R<Option<bool>> {
        match (&*s.0, &*t.0) {
            (Node::Shifted { mask, suffix }, Node::Shifted { mask: m, suffix: x }) if mask == m => {
                Ok(Some(self.core.equals(suffix, x)?))
            }
            (
                Node::Lin { mask, c, k },
                Node::Lin {
                    mask: m,
                    c: d,
                    k: l,
                },
            ) if mask == m && k == l => Ok(Some(c == d)),
            _ => Ok(None),
        }
    }

    /// `f[a]` for a shifted `f` at the position `Len(p) + a`, `a ≥ 1`.
    pub(super) fn shift_apply(&self, f: &Abs, a: &Abs, _e: ExprId) -> R<Option<Abs>> {
        let (Some((mask, x)), Some((m, c, k))) = (as_shifted(f), as_lin(a)) else {
            return Ok(None);
        };
        let one = Int::from(1_i64);
        if mask != m || *k != one || *c < one {
            return Ok(None);
        }
        let Value::Fcn(fcn) = x else {
            return Err(Fail::Eval(EvalError::bug("a shifted suffix is a sequence")));
        };
        Ok(Some(Abs::Known(
            self.core.apply_fcn(fcn, &Value::int(c.clone()))?,
        )))
    }

    /// Membership that the shifted rules decide: `None` when they do not.
    pub(super) fn shift_member(&self, x: &Abs, set: &Value, e: ExprId) -> R<Option<bool>> {
        let Some(alphabet) = &self.shift else {
            return Ok(None);
        };
        let Value::Set(s) = set else {
            return Ok(None);
        };
        match x {
            Abs::Known(v) => Ok(Some(self.core.member(v, set)?)),
            Abs::Hidden(Term(node)) => {
                let Node::Shifted { suffix, .. } = &**node else {
                    return Ok(None);
                };
                if s.kind() != dive_value::SetKind::Seq {
                    return Ok(None);
                }
                let Some((_, base)) = s.components().into_iter().next() else {
                    return Ok(None);
                };
                // A letter outside the base, or one it cannot be compared
                // with, leaves the membership undecided.
                for a in alphabet.iter() {
                    if !matches!(self.core.member(a, &base), Ok(true)) {
                        return Ok(None);
                    }
                }
                Ok(Some(self.core.member(suffix, set)?))
            }
            Abs::Fcn(p) => {
                let Some((domain, range)) = s.as_fcn_set() else {
                    return Ok(None);
                };
                let Value::Set(d) = domain else {
                    return Ok(None);
                };
                // The keys are distinct, so the domain is `D` iff every key
                // is in `D` and `D` has as many elements. The size is read
                // only where it is already at hand, so a large `D` costs
                // nothing; a lazily built `D` is left undecided.
                if !matches!(
                    d.kind(),
                    dive_value::SetKind::Enum
                        | dive_value::SetKind::Raw
                        | dive_value::SetKind::Interval
                ) {
                    return Ok(None);
                }
                for (k, _) in &p.entries {
                    self.charge(e)?;
                    if !self.core.member(k, domain)? {
                        return Ok(Some(false));
                    }
                }
                let size = d.size(self.core.ctx).map_err(EvalError::from)?;
                if usize::try_from(size).ok() != Some(p.entries.len()) {
                    return Ok(Some(false));
                }
                let mut unknown = false;
                for (_, v) in &p.entries {
                    match self.shift_member(v, range, e)? {
                        Some(false) => return Ok(Some(false)),
                        Some(true) => {}
                        None => unknown = true,
                    }
                }
                Ok(if unknown { None } else { Some(true) })
            }
        }
    }
}

/// `p \o suffix` for the prefix of the state `mask`.
fn shifted(mask: u64, suffix: Value) -> Abs {
    Abs::Hidden(Term(Arc::new(Node::Shifted { mask, suffix })))
}

/// The state and suffix of a shifted value.
fn as_shifted(a: &Abs) -> Option<(u64, &Value)> {
    match a {
        Abs::Hidden(Term(node)) => match &**node {
            Node::Shifted { mask, suffix } => Some((*mask, suffix)),
            _ => None,
        },
        _ => None,
    }
}

/// The state, `c` and `k` of a linear form with `k ≠ 0`.
fn as_lin(a: &Abs) -> Option<(u64, &Int, &Int)> {
    match a {
        Abs::Hidden(Term(node)) => match &**node {
            Node::Lin { mask, c, k } => Some((*mask, c, k)),
            _ => None,
        },
        _ => None,
    }
}

/// A linear form or a known integer (`k = 0`, no state), owned.
fn linear(a: &Abs) -> Option<(Option<u64>, Int, Int)> {
    match a {
        Abs::Known(v) => Some((None, v.as_int()?, Int::from(0_i64))),
        _ => as_lin(a).map(|(m, c, k)| (Some(m), c.clone(), k.clone())),
    }
}

/// The one state two forms belong to, if they belong to at most one and
/// at least one of them is a form.
fn one_mask(m: Option<u64>, n: Option<u64>) -> Option<u64> {
    match (m, n) {
        (Some(m), Some(n)) if m == n => Some(m),
        (Some(m), None) | (None, Some(m)) => Some(m),
        _ => None,
    }
}

/// The state of a shifted variable's value.
fn mask_of(a: &Abs) -> Option<u64> {
    let Abs::Fcn(p) = a else {
        return None;
    };
    p.entries
        .iter()
        .find_map(|(_, v)| as_shifted(v).map(|(m, _)| m))
}

/// Whether `v` is a sequence: a tuple, the empty one included.
fn is_sequence(v: &Value) -> bool {
    match v {
        Value::Fcn(f) => f.is_empty() || f.as_tuple().is_some(),
        _ => false,
    }
}
