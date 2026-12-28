//! Lassos that close on a shifted state ([`crate::format::Shift`], issue
//! #1848).
//!
//! The word is `x_0 … x_n` with loop start `k`. Let `q` be the longest
//! common prefix of every sequence of the shifted variable in `x_k … x_n`,
//! and `u_j` the state `x_j` with `q` removed from each sequence. The last
//! state's successor is `x_{n+1} = σ_{q w}(u_k)`: `u_k` with `q \o w`
//! prepended to each sequence. The behavior is `x_0 … x_{k-1}` followed by
//! `σ_{q w^m}(u_k … u_n)` for `m = 0, 1, …`.
//!
//! [`Closing::prove`] proves, with the shift evaluator of dive-eval
//! (`Evaluator::shift_session`) over every prefix `p` built from the
//! letters of the word, that each loop step `σ_p(u_j) → σ_p(u_{j+1})` and
//! the closing step `σ_p(u_n) → σ_p(w \o u_k)` are Next steps, and that
//! every invariant, `CONSTRAINT`, `ACTION_CONSTRAINT` and action property
//! holds on them. While the temporal properties are evaluated on the word,
//! [`ShiftWord`] checks that each leaf (atom, action, `ENABLED`, subscript
//! comparison) at a loop position has the same value for every `p`. The
//! word's values then are the behavior's, pass after pass. Anything the
//! shift evaluator cannot decide refuses.

use std::sync::Arc;

use dive_eval::Scope;
use dive_eval::hidden::{Abs, Fail, Masked, Session};
use dive_ir::ExprId;
use dive_model::{Model, Pred};
use dive_value::Value;

use super::TemporalError;
use crate::State;

/// A lasso's shifted closing, proved shift-invariant on its loop.
pub struct ShiftWord {
    session: Session,
    back_to: usize,
    /// The last state's successor `x_{n+1}`.
    closing: State,
    /// For each loop position `j`: `σ_p(u_j)` and its successor in the word.
    pairs: Vec<(Masked, Masked)>,
}

/// Why a shifted closing does not describe a behavior.
pub enum ShiftError {
    /// The closing is malformed.
    Invalid(String),
    /// The validator cannot prove it.
    Unsupported(String),
    /// A bug the evaluator reports in itself.
    Fault(String),
}

impl From<ShiftError> for TemporalError {
    fn from(e: ShiftError) -> Self {
        match e {
            ShiftError::Invalid(why) => Self::Invalid(why),
            ShiftError::Unsupported(why) => Self::Unsupported(why),
            ShiftError::Fault(why) => Self::Fault(why),
        }
    }
}

fn unsupported(at: &str, why: impl std::fmt::Display) -> ShiftError {
    ShiftError::Unsupported(format!(
        "shifted lasso: {at} is not proved the same for every repetition of the prefix ({why})"
    ))
}

/// [`unsupported`] for a failed evaluation, or the bug it reports.
fn failed(at: &str, why: impl std::fmt::Display, fail: &Fail) -> ShiftError {
    match fail {
        Fail::Eval(error) if error.class() == dive_eval::ErrorClass::Bug => {
            ShiftError::Fault(format!("shifted lasso: {at}: {why}"))
        }
        _ => unsupported(at, why),
    }
}

/// The sequence `v` as a list, if it is one.
fn sequence(v: &Value) -> Option<Vec<Value>> {
    match v {
        Value::Fcn(f) if f.is_empty() => Some(Vec::new()),
        Value::Fcn(f) => f.as_tuple().map(<[Value]>::to_vec),
        _ => None,
    }
}

/// The logs of the shifted variable in `state`: its domain and sequences.
fn logs(state: &State, var: usize, at: usize) -> Result<Vec<(Value, Vec<Value>)>, ShiftError> {
    let invalid = || {
        ShiftError::Invalid(format!(
            "state {} (numbered from 1): the shifted variable is not a function of sequences",
            at + 1
        ))
    };
    let Some(Some(Value::Fcn(f))) = state.get(var) else {
        return Err(invalid());
    };
    if f.is_empty() {
        return Err(invalid());
    }
    f.iter()
        .map(|(k, v)| sequence(v).map(|s| (k, s)).ok_or_else(invalid))
        .collect()
}

/// `state` with the shifted variable's sequences replaced by `f` of each.
fn with_logs(
    model: &Model,
    state: &State,
    var: usize,
    logs: Vec<(Value, Vec<Value>)>,
) -> Result<State, ShiftError> {
    let ctx = model.evaluator.options().ctx;
    let pairs = logs
        .into_iter()
        .map(|(k, s)| Ok((k, Value::tuple(s))))
        .collect::<Result<Vec<_>, ShiftError>>()?;
    let f = Value::fcn(pairs, ctx).map_err(|e| ShiftError::Invalid(e.to_string()))?;
    let mut out: Vec<Option<Value>> = state.to_vec();
    if let Some(slot) = out.get_mut(var) {
        *slot = Some(f);
    }
    Ok(Arc::from(out))
}

/// A lasso's shifted closing, built but not yet proved.
pub struct Closing {
    back_to: usize,
    var: usize,
    /// `u_k … u_n`: the loop's states without their common prefix `q`.
    u: Vec<State>,
    /// `w \o u_k`: the closing state without `q`.
    u_end: State,
    /// `x_{n+1} = σ_{q w}(u_k)`.
    end: State,
    /// Every letter of every sequence in the word and its closing.
    alphabet: Vec<Value>,
}

impl Closing {
    /// The closing of `states` looping to `back_to`, with `prefix` inserted
    /// into the sequences of the variable `var`.
    ///
    /// # Errors
    /// A malformed closing.
    pub fn new(
        model: &Model,
        states: &[State],
        back_to: usize,
        var: usize,
        prefix: &Value,
    ) -> Result<Self, ShiftError> {
        let Some(last) = states.len().checked_sub(1).filter(|l| back_to <= *l) else {
            return Err(ShiftError::Invalid("invalid lasso back edge".into()));
        };
        let w = sequence(prefix)
            .ok_or_else(|| ShiftError::Invalid("the shift prefix is not a sequence".into()))?;
        let all: Vec<Vec<(Value, Vec<Value>)>> = (back_to..=last)
            .map(|j| logs(&states[j], var, j))
            .collect::<Result<_, _>>()?;
        // q: the longest common prefix of every loop sequence.
        let mut q: Option<Vec<Value>> = None;
        for (_, s) in all.iter().flatten() {
            q = Some(match q {
                None => s.clone(),
                Some(q) => q
                    .into_iter()
                    .zip(s.iter())
                    .take_while(|(a, b)| a == *b)
                    .map(|(a, _)| a)
                    .collect(),
            });
        }
        let q = q.unwrap_or_default();
        let cut = |logs: &[(Value, Vec<Value>)], head: &[Value]| -> Vec<(Value, Vec<Value>)> {
            logs.iter()
                .map(|(k, s)| {
                    let mut out = head.to_vec();
                    out.extend_from_slice(&s[q.len()..]);
                    (k.clone(), out)
                })
                .collect()
        };
        let mut u = Vec::with_capacity(all.len());
        for (j, l) in all.iter().enumerate() {
            u.push(with_logs(model, &states[back_to + j], var, cut(l, &[]))?);
        }
        let mut qw = q.clone();
        qw.extend_from_slice(&w);
        let first = all
            .first()
            .ok_or_else(|| ShiftError::Invalid("an empty loop".into()))?;
        let end = with_logs(model, &states[back_to], var, cut(first, &qw))?;
        let u_end = with_logs(model, &states[back_to], var, cut(first, &w))?;

        // The letters any repetition of the prefix is built from.
        let mut alphabet: Vec<Value> = Vec::new();
        for (j, s) in states[back_to..]
            .iter()
            .chain(std::iter::once(&end))
            .enumerate()
        {
            for (_, log) in logs(s, var, back_to + j)? {
                for x in log {
                    if !alphabet.contains(&x) {
                        alphabet.push(x);
                    }
                }
            }
        }
        Ok(Self {
            back_to,
            var,
            u,
            u_end,
            end,
            alphabet,
        })
    }

    /// The closing state `x_{n+1}`.
    #[must_use]
    pub fn state(&self) -> &State {
        &self.end
    }

    /// Proves the loop's steps and safety checks for every repetition of
    /// the prefix.
    ///
    /// # Errors
    /// A step or check the shift evaluator cannot prove.
    pub fn prove(self, model: &Model) -> Result<ShiftWord, ShiftError> {
        let Self {
            back_to,
            var,
            u,
            u_end,
            end,
            alphabet,
        } = self;
        let session = model.evaluator.shift_session(alphabet);
        let next = model
            .next
            .as_ref()
            .ok_or_else(|| ShiftError::Invalid("the model has no next-state relation".into()))?;
        let mut pairs = Vec::with_capacity(u.len());
        for (j, r) in u.iter().enumerate() {
            let at = back_to + j;
            let step = format!("the step from state {} (numbered from 1)", at + 1);
            let concrete: Vec<Value> = r.iter().flatten().cloned().collect();
            let target: &State = u.get(j + 1).unwrap_or(&u_end);
            let target: Vec<Value> = target.iter().flatten().cloned().collect();
            let sr = session.shift(&concrete, var).map_err(|e| {
                let e = Fail::from(e);
                failed(&step, &e, &e)
            })?;
            let successors = session
                .successors(&next.scope, next.expr, &sr)
                .map_err(|e| failed(&step, &e, &e))?;
            let after = successors
                .into_iter()
                .find(|t| {
                    session.unshift(&sr, t, var).is_some_and(|v| {
                        v.len() == target.len()
                            && v.iter()
                                .zip(&target)
                                .all(|(a, b)| model.evaluator.equal_values(a, b).unwrap_or(false))
                    })
                })
                .ok_or_else(|| unsupported(&step, "the shifted step is not a Next step"))?;
            let holds = |pred: &Pred, two: bool, what: &str| -> Result<(), ShiftError> {
                match session.eval(&pred.scope, pred.expr, &sr, two.then_some(&after)) {
                    Ok(Abs::Known(Value::Bool(true))) => Ok(()),
                    Ok(_) => Err(unsupported(&step, format!("{what} is undecided"))),
                    Err(e) => Err(failed(&step, format!("{what}: {e}"), &e)),
                }
            };
            for c in &model.invariants {
                holds(&c.pred, false, &format!("invariant {}", c.name))?;
            }
            for c in &model.constraints {
                holds(&c.pred, false, &format!("CONSTRAINT {}", c.name))?;
            }
            for c in &model.action_constraints {
                holds(&c.pred, true, &format!("ACTION_CONSTRAINT {}", c.name))?;
            }
            for c in &model.implied_actions {
                holds(&c.pred, true, &format!("action property {}", c.name))?;
            }
            pairs.push((sr, after));
        }
        Ok(ShiftWord {
            session,
            back_to,
            closing: end,
            pairs,
        })
    }
}

impl ShiftWord {
    /// The closing state `x_{n+1}`.
    #[must_use]
    pub fn closing(&self) -> &State {
        &self.closing
    }

    fn pair(&self, i: usize) -> Option<&(Masked, Masked)> {
        i.checked_sub(self.back_to).and_then(|j| self.pairs.get(j))
    }

    fn agree(at: &str, i: usize, got: Result<Abs, Fail>, want: bool) -> Result<(), TemporalError> {
        match got {
            Ok(Abs::Known(Value::Bool(b))) if b == want => Ok(()),
            Ok(Abs::Known(_)) => Err(TemporalError::Unsupported(format!(
                "shifted lasso: {at} at position {i} differs from its value on the word"
            ))),
            Ok(_) => Err(unsupported(&format!("{at} at position {i}"), "undecided").into()),
            Err(e) => Err(failed(&format!("{at} at position {i}"), &e, &e).into()),
        }
    }

    /// Checks that the action or atom `expr` on the step at position `i`
    /// has the value `want` for every repetition of the prefix.
    pub(super) fn action(
        &self,
        i: usize,
        scope: &Scope,
        expr: ExprId,
        want: bool,
    ) -> Result<(), TemporalError> {
        let Some((a, b)) = self.pair(i) else {
            return Ok(());
        };
        Self::agree(
            "a temporal atom",
            i,
            self.session.eval(scope, expr, a, Some(b)),
            want,
        )
    }

    /// Whether `action` is known to be `value` on the step from position
    /// `i` for every repetition of the prefix. Outside the loop, or when the
    /// shifted value is undecided or fails, it is not.
    pub(super) fn decides(&self, i: usize, scope: &Scope, action: ExprId, value: bool) -> bool {
        let Some((a, b)) = self.pair(i) else {
            return false;
        };
        matches!(
            self.session.eval(scope, action, a, Some(b)),
            Ok(Abs::Known(Value::Bool(v))) if v == value
        )
    }

    /// Checks `ENABLED` (of `<<A>>_sub` with `sub`) at position `i`.
    pub(super) fn enabled(
        &self,
        i: usize,
        pred: &Pred,
        sub: Option<ExprId>,
        want: bool,
    ) -> Result<(), TemporalError> {
        let Some((a, _)) = self.pair(i) else {
            return Ok(());
        };
        let got = self
            .session
            .enabled(&pred.scope, pred.expr, sub, a)
            .map(|b| Abs::Known(Value::Bool(b)));
        Self::agree("ENABLED", i, got, want)
    }

    /// Checks that the subscript `sub` is unchanged (`want`) on the step at
    /// position `i` for every repetition of the prefix.
    pub(super) fn unchanged(
        &self,
        i: usize,
        scope: &Scope,
        sub: ExprId,
        want: bool,
    ) -> Result<(), TemporalError> {
        let Some((a, b)) = self.pair(i) else {
            return Ok(());
        };
        let got = (|| -> Result<Abs, Fail> {
            let before = self.session.eval(scope, sub, a, None)?;
            let after = self.session.eval(scope, sub, b, None)?;
            Ok(match self.session.equal(&before, &after)? {
                Some(same) => Abs::Known(Value::Bool(same)),
                None => after,
            })
        })();
        Self::agree("a subscript comparison", i, got, want)
    }
}
