//! The interpreter: a port of TLC's `Tool.evalImpl`/`evalAppl`
//! (`tlc2/tool/impl/Tool.java:1795-2850` at tlaplus `94d0c50`) over the IR.
//!
//! Each arm cites the TLC opcode it ports. Evaluation order, laziness, the
//! points where TLC checks for booleans, and every error message follow TLC.

#![allow(
    clippy::many_single_char_names,
    clippy::unused_self,
    clippy::similar_names,
    reason = "short names follow the TLC code each arm ports; helpers stay methods of the shared state like their siblings"
)]

use std::borrow::Cow;
use std::sync::Arc;

use dive_ir::certain::PassesOn;
use dive_ir::{
    Arg, Bound, BuiltinOp, CaseArm, DefScope, Effects, Expr, ExprId, JunctionKind, LocalRef, OpRef,
    Pass, PrefixEquation, QuantKind,
};
use dive_value::{DeferredKind, Int, Set, Value, ops, tlc};

use crate::ConstBinding;
use crate::core::{Core, Lit, is_enumerable, is_reducible, kind_string};
use crate::enabled_scope::EnabledScope;
use crate::env::{Dyn, Env, Ev, OpVal, St, StateRef, Sv, Thunk, control};
use crate::error::{Ec, EvalError, Result};
use crate::lazy::{BoundVal, Except, Filter, LazyFcn, SetOp};
use crate::options::Comparisons;

/// What a quantifier binds per element: its slots and whether it is a tuple
/// pattern.
struct Binder {
    slots: Vec<usize>,
    tuple: bool,
}

/// One independently resettable context column. Intervals need only their
/// endpoints/current integer after the original cardinality admission, never a
/// materialized vector.
#[derive(Clone)]
enum ContextColumn {
    Stored { values: Arc<[Value]>, index: usize },
    Small { low: i64, high: i64, current: i64 },
    Big { low: Int, high: Int, current: Int },
}

/// Whether an operand has a Boolean value or gives one under every reading.
fn gives_boolean(operand: &Result<Ev>) -> bool {
    match operand {
        Ok(value) => matches!(value, Ev::V(Value::Bool(_))),
        Err(error) => error.is_boolean(),
    }
}

/// `ev` where a Boolean is asked for ([`crate::eq3::as_boolean`]).
fn as_boolean(ev: Ev) -> Ev {
    match ev {
        Ev::V(v) => Ev::V(crate::eq3::as_boolean(v)),
        ev @ Ev::F(_) => ev,
    }
}

/// Whether readings compare `value` ([`Core::settle_node`]).
fn is_scalar(value: &Value) -> bool {
    matches!(
        value,
        Value::Bool(_) | Value::Int(_) | Value::BigInt(_) | Value::Str(_) | Value::Model(_)
    )
}

/// Preserve bulk enumeration admission before using an incremental cursor.
fn admit_bulk_set(set: &Set, ctx: dive_value::Ctx) -> Result<()> {
    // Preserve Set::elements' size check BEFORE enumerate's separate bulk
    // ceiling, even though this cursor does not allocate the bulk column.
    let count = set.size(ctx)?;
    if count > dive_value::MAX_ENUMERATION {
        // Same order override, typed error and pretty-printing as
        // enumerate::enumerate -> too_large; no enumeration is requested.
        let ctx = dive_value::Ctx {
            order: set.order(),
            ..ctx
        };
        let value = Value::Set(set.clone());
        let printed = dive_value::print::describe(&value, ctx);
        return Err(dive_value::ValueError::new(
            dive_value::ErrorKind::TooLarge,
            format!(
                "The set\n{printed}\nhas {count} elements, more than dive enumerates ({}).",
                dive_value::MAX_ENUMERATION
            ),
        )
        .into());
    }
    Ok(())
}

/// One column per bound variable, or one for a tuple pattern.
fn push_binders(
    b: &Bound,
    column: ContextColumn,
    binders: &mut Vec<Binder>,
    columns: &mut Vec<ContextColumn>,
) {
    if b.tuple {
        binders.push(Binder {
            slots: b.vars.iter().map(|s| s.index()).collect(),
            tuple: true,
        });
        columns.push(column);
    } else {
        for v in &b.vars {
            binders.push(Binder {
                slots: vec![v.index()],
                tuple: false,
            });
            columns.push(column.clone());
        }
    }
}

impl ContextColumn {
    fn interval(set: &dive_value::Set, ctx: dive_value::Ctx) -> Result<Self> {
        admit_bulk_set(set, ctx)?;
        let (low, high) = set
            .as_interval()
            .ok_or_else(|| EvalError::bug("noninterval context cursor"))?;
        Ok(match (low.to_i64(), high.to_i64()) {
            (Some(low), Some(high)) => Self::Small {
                low,
                high,
                current: low,
            },
            _ => Self::Big {
                low: low.clone(),
                high: high.clone(),
                current: low.clone(),
            },
        })
    }

    fn is_empty(&self) -> bool {
        match self {
            Self::Stored { values, .. } => values.is_empty(),
            Self::Small { low, high, .. } => low > high,
            Self::Big { low, high, .. } => low > high,
        }
    }

    fn current(&self) -> Result<Cow<'_, Value>> {
        match self {
            Self::Stored { values, index } => values
                .get(*index)
                .map(Cow::Borrowed)
                .ok_or_else(|| EvalError::bug("context column has no current element")),
            Self::Small { current, .. } => Ok(Cow::Owned(Value::Int(*current))),
            Self::Big { current, .. } => Ok(Cow::Owned(Value::int(current.clone()))),
        }
    }

    /// Advances one column or resets it on carry, first variable fastest.
    fn advance(&mut self) -> Result<bool> {
        match self {
            Self::Stored { values, index } => {
                *index += 1;
                if *index < values.len() {
                    return Ok(true);
                }
                *index = 0;
            }
            Self::Small { low, high, current } => {
                // Never increment a last element, including i64::MAX.
                if *current < *high {
                    *current += 1;
                    return Ok(true);
                }
                *current = *low;
            }
            Self::Big { low, high, current } => {
                if *current < *high {
                    *current = current.add(&Int::ONE, dive_value::IntMode::Big)?;
                    return Ok(true);
                }
                *current = low.clone();
            }
        }
        Ok(false)
    }
}

/// Whether a reading that can hold was met under which a computation fails.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Fails {
    /// None was.
    #[default]
    No,
    /// A part of it may fail there: nothing proves that it cannot.
    Perhaps,
    /// It failed.
    Seen,
}

/// What the runs of a computation under each reading met.
#[derive(Default)]
struct Met {
    /// A reading that left some choices unexplored.
    incomplete: bool,
    /// A refusal.
    refused: bool,
    /// A failure.
    fails: Fails,
}

impl Core {
    // -----------------------------------------------------------------------------
    // Entry points
    // -----------------------------------------------------------------------------

    /// Evaluates `e`.
    ///
    /// Inlined into its callers, so that evaluating a node costs one call
    /// (to [`Self::eval_inner`]) rather than two.
    #[inline]
    pub(crate) fn eval(self: &Arc<Self>, env: &mut Env, st: &St, e: ExprId) -> Result<Ev> {
        self.eval_settled(env, st, e).map_err(|error| {
            if !crate::eq3::is_open(&error)
                || error.is_boolean()
                || !self.ir.node(e).effects.intersects(dive_ir::Effects::ACTS)
            {
                return error;
            }
            // One that gives a Boolean under every reading had its effects
            // once. Another one may be evaluated again, so nothing around it
            // decides past its effect.
            if self.acting_call(e) {
                error.failing()
            } else {
                error.unproven()
            }
        })
    }

    #[inline]
    fn eval_settled(self: &Arc<Self>, env: &mut Env, st: &St, e: ExprId) -> Result<Ev> {
        match self.eval_inner(env, st, e) {
            Ok(Ev::F(f)) if st.is(control::DIAGNOSTIC) => Ok(Ev::F(f.diagnostic_copy())),
            Ok(v) => Ok(v),
            // An operator with an effect (`PrintT`) shows its arguments,
            // so their open value is its result's; Core passes it on too.
            Err(err) if crate::eq3::is_open(&err) && self.impure_call(e) => {
                let err = err.of_part();
                Err(err.qualify_receiver(self.receiver_domain.as_ref()).at(e))
            }
            Err(err) if crate::eq3::is_open(&err) && crate::eq3::reading_active() => {
                let err = self.judged(env, st, e, err);
                Err(err.qualify_receiver(self.receiver_domain.as_ref()).at(e))
            }
            Err(err) if crate::eq3::is_open(&err) => self
                .settle_node(env, st, e, err)
                .map(Ev::V)
                .map_err(|err| err.qualify_receiver(self.receiver_domain.as_ref()).at(e)),
            Err(err) if err.is_unproven() && !self.impure_call(e) => {
                let run = || self.eval_scalar(&mut env.clone(), st, e);
                self.past_part(err, run)
                    .map(Ev::V)
                    .map_err(|err| err.qualify_receiver(self.receiver_domain.as_ref()).at(e))
            }
            Err(err) => Err(err.qualify_receiver(self.receiver_domain.as_ref()).at(e)),
        }
    }

    /// The library operator that `e` applies.
    fn called(&self, e: ExprId) -> Option<dive_ir::StdOp> {
        let Expr::Apply { callee, .. } = self.ir.expr(e) else {
            return None;
        };
        match callee {
            OpRef::Std(op) => Some(*op),
            OpRef::Def(d) => self.ir.def(self.redirect(*d)).std,
            _ => None,
        }
    }

    /// Whether `e` applies a library operator with an effect.
    fn impure_call(&self, e: ExprId) -> bool {
        self.called(e).is_some_and(dive_ir::StdOp::impure)
    }

    /// Whether `e` applies one that does more than read a register.
    fn acting_call(&self, e: ExprId) -> bool {
        self.called(e).is_some_and(dive_ir::StdOp::acts)
    }

    /// A node whose value depends on an equality TLA+ leaves open, settled
    /// under each reading ([`Self::settle_jointly`]). Only a scalar value is
    /// compared across readings; a compound one keeps the error. Where the
    /// node fails under a reading, as `IF 1 = "a" THEN 1 ELSE Head(<<>>)`
    /// does, the error stands for that failure, and nothing around the node
    /// decides past it. The same holds where a reading was not finished,
    /// unless no reading can make the node fail: its operands show it
    /// ([`Self::passes_on`]) or its form does ([`Self::certain_kind`]). Core
    /// settles the same nodes. Under a reading the same proof is asked for
    /// ([`Self::judged`]).
    fn settle_node(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        e: ExprId,
        error: EvalError,
    ) -> Result<Value> {
        if crate::eq3::reading_active() {
            return Err(error);
        }
        let proven = error.is_boolean() && self.passes_on(env, e);
        let mut compound = false;
        let mut boolean = true;
        // Whether a reading makes another value a Boolean.
        let mut identified = false;
        let (mut verdict, mut met) = self.under_readings(|| {
            let value = self.eval_scalar(&mut env.clone(), st, e)?;
            if !matches!(value, Value::Bool(_)) {
                let same = matches!(crate::eq3::as_boolean(value.clone()), Value::Bool(_));
                boolean &= same;
                identified |= same;
            }
            compound |= !is_scalar(&value);
            Ok(value)
        })?;
        if boolean && identified {
            let asked = self.under_readings(|| {
                let value = self.eval_scalar(&mut env.clone(), st, e)?;
                Ok(crate::eq3::as_boolean(value))
            })?;
            // Where a reading fails, the two values found stay two.
            if asked.1.fails == Fails::No && !asked.1.refused {
                (verdict, met) = asked;
            }
        }
        let settled = match verdict {
            dive_value::readings::Verdict::Error(Failure(e)) => Err(e),
            _ if compound => Err(error),
            verdict => self.concluded(error, false, verdict, &met),
        };
        settled.map_err(|error| {
            if !crate::eq3::is_open(&error) {
                return error.of_part();
            }
            let finished = met.fails == Fails::No && !met.refused && !met.incomplete;
            let kind = if proven {
                Some(true)
            } else if finished {
                Some(boolean)
            } else {
                self.certain_kind(env, st, e)
                    .map(|kind| kind == dive_ir::certain::Kind::Bool)
            };
            match kind {
                _ if met.fails == Fails::Seen => error.failing(),
                Some(boolean) => error.valued(boolean),
                None => error.unproven(),
            }
        })
    }

    /// Whether `e` gives a Boolean under every reading if the error of its
    /// open result says so ([`EvalError::boolean`]). An effect that an open
    /// operand may leave out is refused, and so the operand with it says
    /// nothing.
    fn passes_on(&self, env: &Env, e: ExprId) -> bool {
        match dive_ir::certain::passes_on(&self.ir, self, e) {
            PassesOn::No => false,
            PassesOn::Yes => true,
            PassesOn::Callee => {
                let Expr::Apply { callee, .. } = self.ir.expr(e) else {
                    return false;
                };
                matches!(
                    self.op_value(env, callee),
                    Ok(OpVal::Def { def, .. }) if self.ir.def(self.redirect(def)).std.is_none()
                )
            }
        }
    }

    /// The value of `e` as readings compare it: the empty tuple for a compound
    /// one.
    fn eval_scalar(self: &Arc<Self>, env: &mut Env, st: &St, e: ExprId) -> Result<Value> {
        Ok(match self.eval_inner(env, st, e)? {
            Ev::V(v) if is_scalar(&v) => v,
            _ => Value::tuple(Vec::new()),
        })
    }

    /// The error of the computation `run`, a part of which stopped with
    /// `error`. A possible failure of the part ([`EvalError::unproven`]) is
    /// that of the whole only if two readings give the whole two values. Else
    /// the whole may have a value, as `IF e THEN x > 5 ELSE FALSE` does where
    /// `x` is 0, and the answer is a refusal. Core answers the same.
    pub(crate) fn past_part(
        &self,
        error: EvalError,
        run: impl FnMut() -> Result<Value>,
    ) -> Result<Value> {
        if error.is_unproven()
            && crate::eq3::is_unspecified(&error)
            && !crate::eq3::reading_active()
        {
            // An effect that happened must not happen again.
            let _passed_over = dive_value::readings::PassedOver::new();
            let (verdict, _) = self.under_readings(run)?;
            if matches!(verdict, dive_value::readings::Verdict::Unspecified(..)) {
                return Err(error);
            }
        }
        Err(error.beside_others())
    }

    /// The error of `e`, which stays open under the reading being run. The
    /// reading stands for several, and `e` may fail in one of them unless it is
    /// proven that none can make it. Without the proof nothing around `e`
    /// decides past it, as in `("b" = 1 /\ "b" \in Nat /\ Fails(1)) \/ TRUE`
    /// where `"b"` is 1. Core judges the same.
    fn judged(self: &Arc<Self>, env: &Env, st: &St, e: ExprId, error: EvalError) -> EvalError {
        if error.is_boolean() && self.passes_on(env, e) {
            return error;
        }
        match self.certain_kind(env, st, e) {
            Some(kind) => error.valued(kind == dive_ir::certain::Kind::Bool),
            None => error.unproven(),
        }
    }

    /// Settles `error`, an open result of the computation `run`, by running
    /// it under every consistent reading of the equalities it meets (see
    /// [`dive_value::readings`]), with no cache written. One value under
    /// every reading is the result; one error under every reading is that
    /// error; two values under two readings shown realizable are the
    /// `unspecified-value` error naming both readings; anything else is the
    /// undecided refusal.
    ///
    /// # Errors
    /// The common error, `unspecified-value`, or the undecided refusal.
    pub(crate) fn settle_jointly(
        &self,
        error: EvalError,
        run: impl FnMut() -> Result<Value>,
    ) -> Result<Value> {
        if crate::eq3::reading_active() {
            return Err(error);
        }
        let (verdict, met) = self.under_readings(run)?;
        self.concluded(error, false, verdict, &met)
    }

    /// Runs `run` under every consistent reading of the equalities it meets.
    fn under_readings(
        &self,
        mut run: impl FnMut() -> Result<Value>,
    ) -> Result<(dive_value::readings::Verdict<Value, Failure>, Met)> {
        use dive_value::readings::{Leaf, Outcome};
        let mut met = Met::default();
        let mut stopped = None;
        let mut readings = 0_usize;
        // Whether readings are left after the last one.
        let mut more = false;
        let verdict = dive_value::readings::explore(|prefix| {
            crate::eq3::begin_reading(prefix);
            // One reading may be too short to ask for a stop, and all of
            // them together long. A few readings are ordinary short work.
            readings += 1;
            let go = if readings > 4 {
                self.stop_point()
            } else {
                Ok(())
            };
            let mut fails = Fails::No;
            let outcome = match go.and_then(|()| run()) {
                Ok(v) => Outcome::Value(v),
                Err(e) if e.interruption().is_some() => {
                    stopped = Some(e);
                    Outcome::Abort
                }
                Err(e) if crate::eq3::is_open(&e) => Outcome::Open,
                Err(e) if e.is_failing() => {
                    fails = Fails::Perhaps;
                    Outcome::Open
                }
                Err(e) => {
                    if e.is_eval() {
                        fails = Fails::Seen;
                    } else {
                        met.refused = true;
                    }
                    Outcome::Error(Failure(e))
                }
            };
            let (decisions, realizable, dead, partial, reading) = crate::eq3::end_reading(self.ctx);
            met.incomplete |= !dead && (partial || matches!(outcome, Outcome::Open));
            if !dead {
                met.fails = met.fails.max(fails);
            }
            more = dive_value::readings::next_prefix(&decisions).is_some();
            Leaf {
                outcome,
                decisions,
                realizable,
                dead,
                partial,
                reading,
            }
        });
        met.incomplete |= more;
        // The stop of the run is no answer under a reading.
        if let Some(stop) = stopped {
            return Err(stop);
        }
        Ok((verdict, met))
    }

    /// Whether the condition of the filter `node`, which failed with `error` on
    /// a value that may be missing from the domain, fails where that value is an
    /// element. It does not where the value can be one only by being equal to
    /// another one that the domain is listed from, as `"a"` in
    /// `{k \in ({"a", 1} \cap {"b", 1}) : k > 0}`, which then holds 1 alone. In
    /// `{"a", 1} \cap {2, 1}` it may equal 2, which is not in the first list.
    ///
    /// # Errors
    /// `error` where the filter fails under a reading; the undecided refusal
    /// where none was seen to fail and not every one was finished.
    pub(crate) fn fails_as_element(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        node: ExprId,
        error: EvalError,
    ) -> Result<()> {
        let (verdict, met) = self.under_readings(|| {
            self.eval_inner(&mut env.clone(), st, node)?;
            Ok(Value::TRUE)
        })?;
        match verdict {
            dive_value::readings::Verdict::Agreed(_) => Ok(()),
            _ if met.fails == Fails::Seen => Err(error),
            _ => Err(crate::eq3::undecided(
                "a filter whose condition fails on a value that may be missing from the domain",
            )
            .failing()),
        }
    }

    /// The result of an open computation whose first error was `error`, from
    /// its runs under each reading. With `failed`, they met a failure after
    /// `error`: a value under one reading and an error under another are then
    /// `error`, where the computation stops.
    fn concluded(
        &self,
        error: EvalError,
        failed: bool,
        verdict: dive_value::readings::Verdict<Value, Failure>,
        met: &Met,
    ) -> Result<Value> {
        use dive_value::readings::Verdict;
        match verdict {
            Verdict::Agreed(v) => Ok(v),
            Verdict::Error(Failure(e)) => Err(e),
            // The readings show the result depends; the comparison's own
            // `unspecified-value` names the cause and both of its outcomes.
            // Core answers the same.
            Verdict::Unspecified(..) if crate::eq3::is_unspecified(&error) => Err(error),
            Verdict::Unspecified((va, ra), (vb, rb)) => Err(crate::eq3::unspecified(&format!(
                "the result is {} if {ra} and {} if {rb}; TLA+ does not say which",
                crate::eq3::show(&va, self.ctx),
                crate::eq3::show(&vb, self.ctx)
            ))),
            Verdict::Mixed if failed && !met.refused && crate::eq3::is_unspecified(&error) => {
                Err(error)
            }
            Verdict::Mixed | Verdict::Undecided => Err(crate::eq3::undecided_after(&error)),
        }
    }

    /// The result of a conjunction whose conjunct failed with `e` after the
    /// conjuncts in `open`. `run` evaluates the conjunction. It is what every
    /// reading makes it, `FALSE` for a contradiction before the failure.
    /// If all readings give values but disagree, the result stays open.
    /// Otherwise it stops with the first open conjunct's error, where TLC
    /// stops (D-062), and nothing around it decides past that, as nothing
    /// decides past `e` alone. Core answers the same.
    pub(crate) fn settle_failure(
        &self,
        open: &mut crate::eq3::Open,
        e: EvalError,
        run: impl FnMut() -> Result<Value>,
    ) -> Result<Value> {
        let Some(first) = open.before_failure(&e) else {
            return self.past_part(e, run);
        };
        if crate::eq3::reading_active() {
            return Err(first.failing());
        }
        let (verdict, met) = self.under_readings(run)?;
        let open = matches!(verdict, dive_value::readings::Verdict::Unspecified(..))
            && !(met.incomplete || met.fails != Fails::No || met.refused);
        self.concluded(first, !open, verdict, &met)
            .map_err(|e| match met.fails {
                _ if open => e.of_part(),
                Fails::Seen => e.failing(),
                _ => e.unproven(),
            })
    }

    /// The result of a disjunction, an implication or a quantifier in which
    /// an operand failed with `e` after the operands in `open`. `run`
    /// evaluates the whole. The open ones may rule the failure out: a value it
    /// has under every reading is the result. If all readings give values
    /// but disagree, the result stays open. Otherwise `e` stands.
    fn settle_past(
        self: &Arc<Self>,
        open: &mut crate::eq3::Open,
        e: EvalError,
        mut run: impl FnMut() -> Result<Ev>,
    ) -> Result<Ev> {
        use dive_value::readings::Verdict;
        let Some(first) = open.before_failure(&e) else {
            return Err(e);
        };
        if crate::eq3::reading_active() {
            return Err(e);
        }
        let (verdict, met) = self.under_readings(|| self.force_fcn(run()?))?;
        match verdict {
            Verdict::Agreed(value) => Ok(Ev::V(value)),
            // If every reading gives a Boolean, an enclosing operand can
            // still decide the answer even when the Booleans differ.
            Verdict::Unspecified(..)
                if !met.incomplete && met.fails == Fails::No && !met.refused =>
            {
                self.concluded(first, false, verdict, &met).map(Ev::V)
            }
            _ => Err(e),
        }
    }

    /// Evaluates `e` and computes a lazy function's value (TLC's implicit
    /// `toFcnRcd`, as in `equals`, `compareTo` and printing).
    pub(crate) fn eval_v(self: &Arc<Self>, env: &mut Env, st: &St, e: ExprId) -> Result<Value> {
        let ev = self.eval(env, st, e)?;
        self.force_fcn(ev)
    }

    /// Evaluates a value that is stored inside a compound value (a set
    /// element, tuple component, record field or function value).
    pub(crate) fn eval_embed(self: &Arc<Self>, env: &mut Env, st: &St, e: ExprId) -> Result<Value> {
        let ev = self.eval(env, st, e)?;
        self.embed_component(ev)
    }

    /// [`Self::embed`] of a value stored inside a compound value. In the
    /// default profile a literal whose identity TLA+ leaves open, or a lazy
    /// set over one, stays unbuilt (ADR 0172 rule 1), as Core keeps it:
    /// membership, field access and sizes that do not depend on its identity
    /// still answer, and storing the state demands it.
    pub(crate) fn embed_component(self: &Arc<Self>, ev: Ev) -> Result<Value> {
        match ev {
            Ev::V(Value::Set(s)) if crate::tla_cmp::unbuilt_elements(&s).is_some() => {
                crate::tla_cmp::field_value(&s, self.ctx)
            }
            Ev::V(v @ Value::Set(_)) if crate::tla_cmp::holds_unbuilt(&v) => {
                crate::tla_cmp::note_holds_unbuilt();
                Ok(v)
            }
            ev => self.embed(ev),
        }
    }

    /// An axis of a lazy product, record set or function set: as
    /// [`Self::eval_embed`], except that an unbuilt literal (ADR 0172 rule 1)
    /// stays unbuilt, since membership and enumeration of the lazy set ask
    /// it only what they need (`{1, TRUE} \X {}` is empty).
    fn eval_axis(self: &Arc<Self>, env: &mut Env, st: &St, e: ExprId) -> Result<Value> {
        match self.eval(env, st, e)? {
            Ev::V(v) => {
                crate::tla_cmp::note_nested_unbuilt(&v);
                Ok(v)
            }
            ev @ Ev::F(_) => self.embed(ev),
        }
    }

    /// A record field: as [`Self::eval_embed`], except that a literal whose
    /// identity TLA+ leaves open stays unbuilt (ADR 0172 rule 1), so field
    /// access and membership still answer; sizing, comparing or storing it
    /// fails with the identity's error.
    fn eval_field(self: &Arc<Self>, env: &mut Env, st: &St, e: ExprId) -> Result<Value> {
        let ev = self.eval(env, st, e)?;
        self.embed_component(ev)
    }

    /// Evaluates a boolean, with TLC's message for a non-boolean.
    pub(crate) fn eval_bool(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        e: ExprId,
        msg: impl FnOnce(&Self, &'static str) -> EvalError,
    ) -> Result<bool> {
        let value = self.eval(env, st, e).map_err(EvalError::must_be_boolean)?;
        match as_boolean(value) {
            Ev::V(Value::Bool(b)) => Ok(b),
            other => Err(msg(self, self.kind_of(&other))),
        }
    }

    pub(crate) fn kind_of(&self, ev: &Ev) -> &'static str {
        match ev {
            Ev::V(v) => kind_string(v),
            Ev::F(_) => "a function of the form  [x \\in S |-> expr]",
        }
    }

    // -----------------------------------------------------------------------------
    // Lazy functions as values
    // -----------------------------------------------------------------------------

    /// `FcnLambdaValue.toFcnRcd`: computes the function.
    pub(crate) fn force_fcn(self: &Arc<Self>, ev: Ev) -> Result<Value> {
        match ev {
            Ev::V(v) => Ok(v),
            Ev::F(f) => self.materialize(&f),
        }
    }

    /// A value about to be stored inside another value. TLC keeps a lambda
    /// there; dive computes it when that is indistinguishable (the body is
    /// pure and every application succeeds), and refuses otherwise.
    pub(crate) fn embed(self: &Arc<Self>, ev: Ev) -> Result<Value> {
        match ev {
            // A value a state stores needs its identity, so an unbuilt
            // literal (ADR 0172 rule 1) is built here or fails with the
            // identity's error. A component keeps it: `embed_component`.
            Ev::V(Value::Set(s)) if crate::tla_cmp::unbuilt_elements(&s).is_some() => {
                crate::tla_cmp::built(&s, self.ctx)
            }
            // So is a function, record or product set over one, as Core
            // normalizes it there.
            Ev::V(v @ Value::Set(_)) if crate::tla_cmp::holds_unbuilt(&v) => {
                crate::tla_cmp::require_value_identity(&v, self.ctx)?;
                Ok(v)
            }
            Ev::V(v) => Ok(v),
            Ev::F(f) => {
                let body = self.ir.node(f.body);
                if body.effects.intersects(dive_ir::Effects::IMPURE) {
                    return Err(EvalError::unsupported(
                        "a lazily evaluated function (TLC's FcnLambdaValue) with side effects, stored inside another value",
                    ));
                }
                match self.materialize(&f) {
                    Ok(v) => Ok(v),
                    Err(e) if e.is_eval() => Err(EvalError::stored_function(
                        e.message().lines().next().unwrap_or(""),
                    )),
                    Err(e) => Err(e),
                }
            }
        }
    }

    pub(crate) fn materialize(self: &Arc<Self>, f: &Arc<LazyFcn>) -> Result<Value> {
        self.materialize_inner(f).map_err(|error| {
            error.in_value_method(crate::ValueMethod::FunctionMaterialize, f.node, f.source)
        })
    }

    fn materialize_inner(self: &Arc<Self>, f: &Arc<LazyFcn>) -> Result<Value> {
        let domain = self.expression_cache();
        if let Some(v) = f.materialized.get(domain) {
            return Ok(v);
        }
        for b in &f.bounds {
            if !is_enumerable(&b.domain) {
                return Err(EvalError::unsupported(format!(
                    "computing a function whose domain {} is not enumerable",
                    self.ppr(&b.domain)
                )));
            }
        }
        let _g = self.enter(f.node)?;
        let ctl = f.st.control;
        let st = f.st.with_control(ctl);
        let mut pairs: Vec<(Value, Value)> = Vec::new();
        let mut env = f.body_env();
        let mut result: Option<Value> = None;
        if f.arity() == 1 {
            let b = &f.bounds[0];
            let Value::Set(set) = &b.domain else {
                return Err(EvalError::bug("lazy function with a non-set domain"));
            };
            let elems = self.explore(set)?;
            for x in elems.iter() {
                self.loop_work()?;
                self.bind_one(&mut env, &b.slots, b.tuple, x, f.node)?;
                let v = self.eval_embed(&mut env, &st, f.body)?;
                pairs.push((x.clone(), v));
            }
            if set.as_interval().is_some() {
                result = Some(self.intv_fcn(set, pairs.iter().map(|(_, v)| v.clone()).collect())?);
            }
        } else {
            let groups = self.param_tuples(&f.bounds)?;
            for args in groups {
                self.loop_work()?;
                let mut k = 0;
                for b in &f.bounds {
                    if b.tuple {
                        self.bind_one(&mut env, &b.slots, true, &args[k], f.node)?;
                        k += 1;
                    } else {
                        for &s in &b.slots {
                            env.bind(s, Sv::Val(args[k].clone()));
                            k += 1;
                        }
                    }
                }
                let v = self.eval_embed(&mut env, &st, f.body)?;
                pairs.push((Value::tuple(args), v));
            }
        }
        let mut v = match result {
            Some(v) => v,
            None => self.fcn_of(pairs)?,
        };
        for ex in &f.excepts {
            let new = self.embed_component(ex.value.clone())?;
            v = self.take_except(&v, &ex.path[ex.idx..], new)?;
        }
        if !crate::eq3::reading_active() {
            f.materialized.set(domain, v.clone());
        }
        Ok(v)
    }

    /// The function with these pairs. TLC cannot order keys of different kinds;
    /// under TLA+ comparisons keys that are certainly distinct need no such
    /// order, as in Core.
    pub(crate) fn fcn_of(&self, pairs: Vec<(Value, Value)>) -> Result<Value> {
        if self.opts.comparisons == Comparisons::Tla {
            let keys: Vec<Value> = pairs.iter().map(|(k, _)| k.clone()).collect();
            if !Value::elements_comparable(&keys) && self.keys_differ(&keys)? {
                return Ok(Value::fcn_canonical(pairs, self.ctx)?);
            }
        }
        Ok(Value::fcn(pairs, self.ctx)?)
    }

    /// A function over an interval domain `lo..hi` (TLC's `FcnRcdValue` with
    /// `intv`).
    fn intv_fcn(&self, set: &dive_value::Set, vals: Vec<Value>) -> Result<Value> {
        let Some((lo, _)) = set.as_interval() else {
            return Err(EvalError::bug("not an interval"));
        };
        if *lo == Int::ONE || vals.is_empty() {
            return Ok(Value::tuple_fcn(vals));
        }
        let mut pairs = Vec::with_capacity(vals.len());
        let mut k = lo.clone();
        for v in vals {
            pairs.push((Value::int(k.clone()), v));
            k = k.add(&Int::ONE, dive_value::IntMode::Big)?;
        }
        Ok(Value::fcn(pairs, self.ctx)?)
    }

    /// `FcnParams.Enumerator`: the argument tuples of a multi-argument
    /// function, first argument varying fastest.
    fn param_tuples(self: &Arc<Self>, bounds: &[BoundVal]) -> Result<Vec<Vec<Value>>> {
        let mut columns: Vec<Arc<[Value]>> = Vec::new();
        for b in bounds {
            let Value::Set(set) = &b.domain else {
                return Err(EvalError::general(
                    "The domains of the parameters must be enumerable.",
                ));
            };
            let elems = self.explore(set)?;
            let n = if b.tuple { 1 } else { b.slots.len() };
            for _ in 0..n {
                columns.push(elems.clone());
            }
        }
        Ok(odometer(&columns))
    }

    // -----------------------------------------------------------------------------
    // The interpreter
    // -----------------------------------------------------------------------------

    #[allow(
        clippy::too_many_lines,
        reason = "one arm per construct, kept together like Tool.evalAppl"
    )]
    #[inline(never)]
    fn eval_inner(self: &Arc<Self>, env: &mut Env, st: &St, e: ExprId) -> Result<Ev> {
        let ir = &*self.ir;
        let node = ir.node(e);
        match &node.expr {
            Expr::Bool(_) | Expr::Num(_) | Expr::Str(_) | Expr::Decimal { .. } => {
                match &self.lits[e.index()] {
                    Lit::Val(v) => Ok(Ev::V(v.clone())),
                    Lit::Err(err) => Err(err.clone()),
                    Lit::None => Err(EvalError::bug("literal without a plan entry")),
                }
            }
            Expr::Var { var, primed } => {
                let name = &ir.decl(ir.vars()[var.index()]).name;
                if *primed || st.is(control::PRIMED) {
                    self.admit_primed(st.enabled.as_ref(), env, name, e)?;
                }
                let (s, msg_node) = if *primed { (&st.s1, e) } else { (&st.s0, e) };
                if let Some(v) = self.state_variable(s, name, Some(var.index()))? {
                    Ok(Ev::V(v.clone()))
                } else {
                    Err(self.undefined(name, msg_node))
                }
            }
            Expr::Const(c) => self.eval_const(env, st, *c, e),
            Expr::Local(lr) => match self.slot(env, *lr)? {
                // Values are read in place; only a binding that evaluates
                // (a thunk or an operator) is cloned out of the frame.
                Sv::Val(v) => Ok(Ev::V(v.clone())),
                Sv::Fcn(f) => Ok(Ev::F(f.clone())),
                sv => {
                    let sv = sv.clone();
                    self.force(env, &sv, st, e)
                }
            },
            Expr::SubstRef { decl, primed } => self.eval_subst_ref(env, st, *decl, *primed, e),
            Expr::Def(d) => self.eval_def_use(env, st, *d, e),
            Expr::Apply { callee, args } => self.eval_apply(env, st, callee, args, e),
            Expr::Builtin { op, args } => self.eval_builtin(env, st, *op, args, e),
            Expr::Junction {
                kind,
                bulleted,
                items,
            } => self.eval_junction(env, st, *kind, *bulleted, items, e),
            Expr::Not(a) => {
                // OPCODE_lnot
                let v = self.eval(env, st, *a)?;
                match as_boolean(v) {
                    Ev::V(Value::Bool(b)) => Ok(Ev::V(Value::Bool(!b))),
                    other => Err(EvalError::general(format!(
                        "Attempted to apply the operator ~ to a non-boolean\n({})\n{}",
                        self.kind_of(&other),
                        self.loc(e)
                    ))),
                }
            }
            Expr::Implies(a, b) => {
                // OPCODE_implies
                let mut open = crate::eq3::Open::default();
                let p = self.kleene_bool(env, st, *a, &mut open, |c, v| {
                    EvalError::general(format!(
                        "Attempted to evaluate an expression of form P => Q when P was\n{}.\n{}",
                        v,
                        c.loc(e)
                    ))
                })?;
                let Some(p) = p else {
                    // `U => TRUE` is TRUE.
                    let q = self.kleene_bool(env, st, *b, &mut open, |c, v| {
                        EvalError::general(format!(
                            "Attempted to evaluate an expression of form P => Q when Q was\n{}.\n{}",
                            v,
                            c.loc(e)
                        ))
                    });
                    let q = match q {
                        Ok(q) => q,
                        Err(error) => {
                            return self
                                .settle_past(&mut open, error, || self.eval_inner(env, st, e));
                        }
                    };
                    if q == Some(true) {
                        return Ok(Ev::V(Value::TRUE));
                    }
                    return Err(open.error().unwrap_or_else(|| {
                        EvalError::bug("an open implication without an error")
                    }));
                };
                if !p {
                    return Ok(Ev::V(Value::TRUE));
                }
                let q = self.eval_bool(env, st, *b, |c, v| {
                    EvalError::general(format!(
                        "Attempted to evaluate an expression of form P => Q when Q was\n{}.\n{}",
                        v,
                        c.loc(e)
                    ))
                })?;
                Ok(Ev::V(Value::Bool(q)))
            }
            Expr::Equiv(a, b) => {
                // OPCODE_equiv: both sides are evaluated first.
                let p = match self.eval(env, st, *a) {
                    // The other side may still fail.
                    Err(error) if error.is_boolean() => {
                        // An effect there would depend on what TLA+ leaves open.
                        let other = crate::eq3::in_open_branch(|| self.eval(env, st, *b));
                        return Err(error.boolean(gives_boolean(&other)));
                    }
                    p => p?,
                };
                let q = self.eval(env, st, *b)?;
                match (as_boolean(p), as_boolean(q)) {
                    (Ev::V(Value::Bool(p)), Ev::V(Value::Bool(q))) => {
                        Ok(Ev::V(Value::Bool(p == q)))
                    }
                    _ => Err(EvalError::general(format!(
                        "Attempted to evaluate an expression of form P <=> Q when P or Q was not a boolean.\n{}",
                        self.loc(e)
                    ))),
                }
            }
            Expr::If { cond, then, other } => {
                // OPCODE_ite
                let mut open = crate::eq3::Open::default();
                let c = self.kleene_bool(env, st, *cond, &mut open, |c, v| {
                    EvalError::general(format!(
                        "A non-boolean expression ({}) was used as the condition of an IF.\n{}",
                        v,
                        c.loc(e)
                    ))
                })?;
                match c {
                    Some(c) => self.eval(env, st, if c { *then } else { *other }),
                    None => self.open_if(env, st, *then, *other, open),
                }
            }
            Expr::Case { arms, other } => self.eval_case(env, st, arms, *other, e),
            Expr::Quant { kind, bounds, body } => match kind {
                QuantKind::Exists | QuantKind::Forall => {
                    self.eval_quant(env, st, *kind == QuantKind::Exists, bounds, *body, e)
                }
                QuantKind::Choose => self
                    .eval_choose(env, st, bounds, *body, e)
                    .map_err(EvalError::of_part),
            },
            Expr::SetFilter { bound, pred } => self.eval_filter(env, st, bound, *pred, e),
            Expr::SetMap { expr, bounds } => {
                // OPCODE_soa: eager, by the context enumerator.
                let mut vals = Vec::new();
                let mut room = dive_value::SetRoom::default();
                let mut push = |core: &Arc<Self>, env: &mut Env| {
                    room.push(&mut vals, core.eval_embed(env, st, *expr)?)?;
                    Ok(true)
                };
                if self.opts.comparisons == Comparisons::Tla {
                    // An unbuilt domain (ADR 0172 rule 1) binds its elements
                    // as written, and the image is left unbuilt when its
                    // identity is open, as in Core.
                    let built = self.for_each_quantified_context(env, st, bounds, e, &mut push);
                    if let Err(error) = built {
                        free_after_stop(vals, &error);
                        return Err(error);
                    }
                    return Ok(Ev::V(self.literal(vals)?));
                }
                if let Err(error) = self.for_each_context(env, st, bounds, e, &mut push) {
                    free_after_stop(vals, &error);
                    return Err(error);
                }
                Ok(Ev::V(Value::set_raw(vals, self.ctx)))
            }
            Expr::FcnCons { bounds, body } => self.eval_fcn_cons(env, st, bounds, *body, None, e),
            Expr::RecFcn { name, bounds, body } => {
                self.eval_fcn_cons(env, st, bounds, *body, Some(name.index()), e)
            }
            Expr::SetEnum(items) => {
                // OPCODE_se: an unnormalized set enumeration.
                let mut vals = Vec::with_capacity(items.len());
                for &i in items {
                    vals.push(self.eval_embed(env, st, i)?);
                }
                let value = if self.opts.comparisons == Comparisons::Tla {
                    self.literal(vals)?
                } else {
                    Value::set_raw(vals, self.ctx)
                };
                Ok(Ev::V(value))
            }
            Expr::Tuple(items) => {
                // OPCODE_tup
                let mut vals = Vec::with_capacity(items.len());
                for &i in items {
                    vals.push(self.eval_embed(env, st, i)?);
                }
                let value = match &self.receiver_domain {
                    Some(domain) => domain.tuple(vals, e.0, st.is(control::DIAGNOSTIC)),
                    None => Value::tuple(vals),
                };
                Ok(Ev::V(value))
            }
            Expr::Record(fields) => {
                // OPCODE_rc
                let names = self.field_atoms(e)?;
                let mut out = Vec::with_capacity(fields.len());
                for (f, a) in fields.iter().zip(names.iter()) {
                    out.push((a.clone(), self.eval_field(env, st, f.value)?));
                }
                let value = match &self.receiver_domain {
                    Some(domain) => {
                        domain.record(out, self.ctx, e.0, st.is(control::DIAGNOSTIC))?
                    }
                    None => Value::record(out, self.ctx)?,
                };
                Ok(Ev::V(value))
            }
            Expr::RecordSet(fields) => {
                // OPCODE_sor
                let names = self.field_atoms(e)?;
                let mut out = Vec::with_capacity(fields.len());
                for (f, a) in fields.iter().zip(names.iter()) {
                    out.push((a.clone(), self.eval_axis(env, st, f.value)?));
                }
                let mut axes: Vec<&mut Value> = out.iter_mut().map(|(_, v)| v).collect();
                crate::tla_cmp::settle_empty_axes(&mut axes, false, self.ctx)?;
                Ok(Ev::V(Value::record_set(out, self.ctx)?))
            }
            Expr::FcnSet { domain, range } => {
                // OPCODE_sof
                let mut d = self.eval_axis(env, st, *domain)?;
                let mut r = self.eval_axis(env, st, *range)?;
                crate::tla_cmp::settle_empty_axes(&mut [&mut d, &mut r], true, self.ctx)?;
                Ok(Ev::V(Value::fcn_set(d, r, self.ctx)))
            }
            Expr::Cartesian(items) => {
                // OPCODE_cp
                let mut sets = Vec::with_capacity(items.len());
                for &i in items {
                    sets.push(self.eval_axis(env, st, i)?);
                }
                let mut axes: Vec<&mut Value> = sets.iter_mut().collect();
                crate::tla_cmp::settle_empty_axes(&mut axes, false, self.ctx)?;
                Ok(Ev::V(Value::product(sets, self.ctx)))
            }
            Expr::FcnApply { fcn, arg } => {
                // OPCODE_fa: the function is evaluated with KeepLazy.
                let _g = self.enter(e)?;
                let f = self.eval(env, &st.keep_lazy(), *fcn)?;
                match f {
                    Ev::F(lf) => {
                        let a = self.eval_v(env, st, *arg)?;
                        self.apply_lazy(&lf, &a, st.control)
                            .map_err(|error| self.applied_argument(env, st, *fcn, &lf, error))
                    }
                    Ev::V(Value::Fcn(fv)) => {
                        let a = self.eval_v(env, st, *arg)?;
                        self.apply_fcn(&fv, &a).map(Ev::V)
                    }
                    Ev::V(other) => Err(EvalError::general(format!(
                        "A non-function ({}) was applied as a function.\n{}",
                        kind_string(&other),
                        self.loc(e)
                    ))),
                }
            }
            Expr::RecordSelect { record, .. } => {
                // OPCODE_rs
                let r = match self.eval(env, st, *record) {
                    Err(error)
                        if error.is_stored_function()
                            && !ir.node(e).effects.intersects(Effects::IMPURE)
                            && !self.impure_redirect() =>
                    {
                        return self.select_uncomputed(env, st, e, &[]);
                    }
                    r => r?,
                };
                let name = self.field_atoms(e)?[0].clone();
                self.select_field(r, &name, e, st.control)
            }
            Expr::Except { base, updates } => self.eval_except(env, st, *base, updates, e),
            Expr::ExceptAt if !self.opts.tlc_except_at => {
                let reference = ir.lexical_at(e).ok_or_else(|| {
                    EvalError::unsupported("unavailable lexical EXCEPT @ binding")
                })?;
                match self.slot(env, reference)? {
                    Sv::Val(value) => Ok(Ev::V(value.clone())),
                    _ => Err(EvalError::unsupported("unavailable lexical EXCEPT @ value")),
                }
            }
            Expr::ExceptAt => {
                if let Some(v) = &env.dynamic.at {
                    Ok(Ev::V(v.clone()))
                } else {
                    crate::hidden::note_missing();
                    Err(EvalError::bug("@ outside EXCEPT"))
                }
            }
            Expr::Let { defs, body } => {
                // Tool.evalImplLetInKind: each zero-arity definition becomes a
                // fresh LazyValue over the context that includes the previous ones.
                self.bind_values(env, st, defs)?;
                self.eval(env, st, *body)
            }
            Expr::Subst { bindings, body } => {
                // Tool.evalImplSubstInKind: every substitution is a LazyValue over
                // the outer context.
                let dynamic = self.substituted(env, st, bindings)?;
                let saved = std::mem::replace(&mut env.dynamic, dynamic);
                let r = self.eval(env, st, *body);
                env.dynamic = saved;
                r
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.eval(env, st, *body),
            Expr::Prime(a) => {
                // OPCODE_prime
                let st1 = St {
                    s0: st.s1.clone(),
                    s1: StateRef::Null,
                    control: St::primed_if_enabled(st.control),
                    enabled: st.enabled.clone(),
                };
                self.eval(env, &st1, *a)
            }
            Expr::Unchanged(a) => {
                // OPCODE_unchanged
                let v0 = self.eval_v(
                    env,
                    &St {
                        s0: st.s0.clone(),
                        s1: StateRef::Empty,
                        control: st.control,
                        enabled: st.enabled.clone(),
                    },
                    *a,
                )?;
                let v1 = self.eval_v(
                    env,
                    &St {
                        s0: st.s1.clone(),
                        s1: StateRef::Null,
                        control: St::primed_if_enabled(st.control),
                        enabled: st.enabled.clone(),
                    },
                    *a,
                )?;
                Ok(Ev::V(Value::Bool(self.equals(&v0, &v1)?)))
            }
            Expr::StepBox { action, sub } | Expr::StepAngle { action, sub } => {
                let angle = matches!(node.expr, Expr::StepAngle { .. });
                let form = if angle { "<A>_e" } else { "[A]_e" };
                let a = self.eval_bool(env, st, *action, |c, _| {
                    EvalError::general(format!(
                        "Attempted to evaluate an expression of form {form}, but A was not a boolean.\n{}",
                        c.loc(e)
                    ))
                })?;
                if angle && !a {
                    return Ok(Ev::V(Value::FALSE));
                }
                if !angle && a {
                    return Ok(Ev::V(Value::TRUE));
                }
                let same = self.same_step(env, st, *sub)?;
                Ok(Ev::V(Value::Bool(if angle { !same } else { same })))
            }
            Expr::Enabled(a) => self.eval_enabled_native(env, st, *a, e),
            Expr::Cdot(a, b) => self.eval_cdot(env, st, *a, *b, e),
            Expr::Always(_) => Err(self.temporal("[]A", e)),
            Expr::Eventually(_) => Err(self.temporal("<>A", e)),
            Expr::LeadsTo(..) => Err(self.temporal("a ~> b", e)),
            Expr::WhilePlus(..) => Err(self.temporal("a -+-> formula", e)),
            Expr::Wf { .. } => Err(self.temporal("WF", e)),
            Expr::Sf { .. } => Err(self.temporal("SF", e)),
            Expr::TemporalQuant { exists, .. } => {
                Err(self.temporal(if *exists { "\\EE" } else { "\\AA" }, e))
            }
            Expr::Unbound(name) => Err(self.undefined(name, e)),
            Expr::Unevaluable(_) => Err(EvalError::general(format!(
                "Attempted to evaluate an expression that cannot be evaluated.\n{}",
                self.loc(e)
            ))),
        }
    }

    fn temporal(&self, what: &str, e: ExprId) -> EvalError {
        EvalError::coded(
            Ec::FormulaInPredicate,
            format!(
                "TLC encountered a temporal formula ({what}) when evaluating a predicate or action.\n{}",
                self.loc(e)
            ),
        )
    }

    pub(crate) fn undefined(&self, name: &str, e: ExprId) -> EvalError {
        EvalError::unassigned(name, &self.undefined_location(e))
    }

    fn undefined_location(&self, e: ExprId) -> String {
        self.ir
            .prime_operand_origin(e)
            .map_or_else(|| self.loc(e), |origin| self.ir.location(&origin))
    }

    pub(crate) fn field_atoms(&self, e: ExprId) -> Result<&[dive_value::Atom]> {
        self.fields[e.index()]
            .as_deref()
            .ok_or_else(|| EvalError::bug("record node without interned fields"))
    }

    // -----------------------------------------------------------------------------
    // Names: slots, constants, substitutions, definitions
    // -----------------------------------------------------------------------------

    pub(crate) fn slot<'a>(&self, env: &'a Env, lr: LocalRef) -> Result<&'a Sv> {
        let sv = env
            .frame_up(lr.up)
            .and_then(|f| f.slots.get(lr.slot.index()))
            .ok_or_else(|| {
                crate::hidden::note_missing();
                EvalError::bug(format!("unbound slot {lr:?}"))
            })?;
        if matches!(sv, Sv::Unset) {
            // A slot a masked evaluation unset: its value is hidden.
            crate::hidden::note_missing();
        }
        Ok(sv.read_in(env.dynamic.cut.is_some()))
    }

    /// Forces what a name is bound to (`Tool.evalAppl`, the `LazyValue` branch).
    pub(crate) fn force(
        self: &Arc<Self>,
        env: &mut Env,
        sv: &Sv,
        st: &St,
        e: ExprId,
    ) -> Result<Ev> {
        match sv {
            Sv::Val(v) => Ok(Ev::V(v.clone())),
            Sv::AnalysisBound | Sv::AnalysisConstant => Err(EvalError::analysis_only()),
            Sv::Fcn(f) => Ok(Ev::F(f.clone())),
            Sv::Thunk(t) => {
                let _g = self.enter(e)?;
                if matches!(st.s1, StateRef::Null) {
                    // TLC does not use or fill the cache when s1 is null.
                    let st1 = St {
                        s0: st.s0.clone(),
                        s1: StateRef::Null,
                        control: st.control,
                        enabled: st.enabled.clone(),
                    };
                    return self.eval(&mut self.captured(st, &t.env), &st1, t.expr);
                }
                let domain = self.expression_cache();
                if let Some(v) = t.cached(st, domain) {
                    return Ok(v);
                }
                let v = self
                    .eval(&mut self.captured(st, &t.env), st, t.expr)
                    .map_err(|error| error.forcing(t.env.frame.def, t.expr))?;
                t.store(st, &v, domain);
                Ok(v)
            }
            Sv::Op(op) => {
                let op = op.clone();
                self.apply_op(&op, env, st, &[], e)
            }
            Sv::Unset => {
                crate::hidden::note_missing();
                Err(EvalError::bug("read of an unbound slot"))
            }
        }
    }

    fn eval_const(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        c: dive_ir::ConstId,
        e: ExprId,
    ) -> Result<Ev> {
        match self.consts.get(c.index()).and_then(Option::as_ref) {
            Some(ConstBinding::Value(v)) => Ok(Ev::V(v.clone())),
            Some(ConstBinding::Def(d)) => {
                // `C <- D`: TLC's lookup gives `D`'s node, and evaluating it
                // evaluates `D`'s body every time, whatever value `D` itself
                // was given at start-up (`SpecProcessor.java:276-316`).
                let d = self.redirect(*d);
                self.eval_def_body(env, st, d, e)
            }
            None => {
                let name = self
                    .ir
                    .consts()
                    .get(c.index())
                    .map_or("?", |d| self.ir.decl(*d).name.as_str());
                Err(self.undefined(name, e))
            }
        }
    }

    fn eval_subst_ref(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        decl: dive_ir::DeclId,
        primed: bool,
        e: ExprId,
    ) -> Result<Ev> {
        let d = self.ir.decl(decl);
        // `Tool.evalAppl` looks a name up with `cutoff = isPrimed(control)`;
        // under `ENABLED` that hides substitutions of variables made outside
        // it (`Context.branch`).
        let cutoff = d.variable && (st.is(control::PRIMED) || (primed && st.is(control::ENABLED)));
        let found = EnabledScope::inside(st.enabled.as_ref(), env)
            .dynamic
            .lookup_cut(decl, cutoff)
            .cloned();
        if found.is_none() && cutoff {
            self.admit_primed(st.enabled.as_ref(), env, &d.name, e)?;
        }
        if found.is_none() && cutoff && d.var.is_none() {
            // The lookup falls back to the declaration itself, and TLC reads
            // the state by the variable's name.
            let s = if primed { &st.s1 } else { &st.s0 };
            return match self.state_variable(s, &d.name, self.root_var_named(&d.name))? {
                Some(v) => Ok(Ev::V(v.clone())),
                None => Err(self.undefined(&d.name, e)),
            };
        }
        if let Some(sv) = found {
            if primed {
                // `x'` with `x <- e`: OPCODE_prime evaluates the substitute in the
                // successor state, with no successor (so the cache is bypassed).
                let st1 = St {
                    s0: st.s1.clone(),
                    s1: StateRef::Null,
                    control: St::primed_if_enabled(st.control),
                    enabled: st.enabled.clone(),
                };
                return self.force(env, &sv, &st1, e);
            }
            return self.force(env, &sv, st, e);
        }
        if let Some(var) = d.var {
            let s = if primed { &st.s1 } else { &st.s0 };
            return match self.state_variable(s, &d.name, Some(var.index()))? {
                Some(v) => Ok(Ev::V(v.clone())),
                None => Err(self.undefined(&d.name, e)),
            };
        }
        if let Some(c) = d.constant {
            if primed {
                return self.eval_const(
                    env,
                    &St {
                        s0: st.s1.clone(),
                        s1: StateRef::Null,
                        control: st.control,
                        enabled: st.enabled.clone(),
                    },
                    c,
                    e,
                );
            }
            return self.eval_const(env, st, c, e);
        }
        Err(self.undefined(&d.name, e))
    }

    /// The root variable TLC finds by `name` (`TLCState.lookup` by the
    /// `UniqueString`'s variable location).
    pub(crate) fn root_var_named(&self, name: &str) -> Option<usize> {
        self.ir
            .vars()
            .iter()
            .position(|&v| self.ir.decl(v).name == name)
    }

    pub(crate) fn redirect(&self, d: dive_ir::DefId) -> dive_ir::DefId {
        let mut d = d;
        for _ in 0..64 {
            match self.redirect_table.get(d.index()).copied().flatten() {
                Some(t) if t != d => d = t,
                _ => break,
            }
        }
        d
    }

    /// A use of a zero-arity definition.
    fn eval_def_use(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        d: dive_ir::DefId,
        e: ExprId,
    ) -> Result<Ev> {
        let r = self.redirect(d);
        if r != d {
            // `Op <- D`: `Op`'s tool object is `D`'s node, whose body TLC
            // evaluates at every use.
            return self.eval_def_body(env, st, r, e);
        }
        // Start-up replaces a configured value where TLC's does (`C <- D` on
        // a `D` with a module-scoped value, D-071), so its result comes first.
        if let Some(v) = self.startup[d.index()].get() {
            return Ok(Ev::V(v.clone()));
        }
        if let Some(v) = self.def_values.get(&d) {
            return Ok(Ev::V(v.clone()));
        }
        self.eval_def_body(env, st, d, e)
    }

    /// Evaluates a zero-arity definition's body (or its Java override),
    /// without the value the configuration or start-up gave the definition.
    fn eval_def_body(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        d: dive_ir::DefId,
        e: ExprId,
    ) -> Result<Ev> {
        self.application_stop()?;
        let def = self.ir.def(d);
        if let Some(op) = def.std {
            return self.eval_std(env, st, op, &[], e);
        }
        // TLC keeps a literal's value on its node, where a module-scoped value
        // replaces it, so the body itself reads that value.
        if matches!(self.ir.expr(def.body), Expr::Num(_) | Expr::Str(_))
            && let Some(v) = self.def_values.get(&d)
        {
            return Ok(Ev::V(v.clone()));
        }
        if self.cacheable(d) {
            if let Some(v) = self.def_cache[d.index()].get() {
                return Ok(Ev::V(v.clone()));
            }
            // TLC evaluates constant definitions once, at start-up, in an empty
            // context; only successes are kept.
            let _g = self.enter(e)?;
            let mut fresh = Env::new(d, def.depth, def.frame.len(), None, Dyn::default());
            match self.eval(&mut fresh, &St::constant(), def.body) {
                Ok(value) => {
                    // A speculative symmetry evaluation can stop at its work
                    // limit. Keep its intermediate values local to that attempt.
                    if let Ev::V(value) = &value
                        && self.permutation_work_limit().is_none()
                        && !crate::eq3::reading_active()
                    {
                        let _ = self.def_cache[d.index()].set(value.clone());
                    }
                    return Ok(value);
                }
                // A failed startup pre-evaluation leaves the original body
                // lazy in TLC. Retry through the actual call context below;
                // function selection may carry KEEP_LAZY and demand one entry.
                Err(error) if error.class() == crate::ErrorClass::Eval => {}
                Err(error) => return Err(error),
            }
        }
        self.call_def(env, st, d, None, &[], e)
    }

    /// Whether a definition's value can be computed once per run, as TLC's
    /// `SpecProcessor.processConstantDefns` does: zero arity, constant level,
    /// top level, and not from a module that is instantiated (whose
    /// definitions depend on the instance's substitutions). SANY's constant
    /// level alone is insufficient for native operators with dummy bodies.
    pub(crate) fn cacheable(&self, d: dive_ir::DefId) -> bool {
        let def = self.ir.def(d);
        def.params.is_empty()
            && def.level == dive_ir::Level::Constant
            && def.scope == DefScope::TopLevel
            && matches!(
                def.kind,
                dive_ir::DefKind::Operator | dive_ir::DefKind::Function
            )
            && !self.ir.module(def.module).instantiated
            && !def.effects.intersects(dive_ir::Effects::IMPURE)
            && (self.open_ok || !def.effects.intersects(dive_ir::Effects::OPEN))
            && *self.constant_cache_safe[d.index()].get_or_init(|| self.state_free(d, false, None))
    }

    /// A bounded, non-evaluating guard for the optional empty-state cache.
    /// Follow actual native arguments and configured targets rather than the
    /// native module's SANY parameter weights. Unknown lexical/dynamic inputs
    /// disable this cache; the binder's explicit startup processing is unchanged.
    /// With `params`, `d`'s own parameters are inputs too (the start-up call
    /// results, `crate::startup_calls`, bind them to the call's values).
    /// With `substs`, so is the value of every constant an instance
    /// substitutes that the body reads (an unprimed `SubstRef` of a
    /// declaration that is not a variable), and those declarations are
    /// collected there, each once.
    pub(crate) fn state_free(
        &self,
        d: dive_ir::DefId,
        params: bool,
        substs: Option<&mut Vec<dive_ir::DeclId>>,
    ) -> bool {
        self.state_free_root(d, None, params, substs)
    }

    /// A necessary condition for evaluating one node in the empty state.
    /// Its locals, callees and children still need to be checked.
    fn state_free_node(node: &dive_ir::Node) -> bool {
        node.level == dive_ir::Level::Constant
            && !node.effects.intersects(Effects::IMPURE)
            && !matches!(
                node.expr,
                Expr::Var { .. }
                    | Expr::SubstRef { .. }
                    | Expr::ExceptAt
                    | Expr::Unbound(_)
                    | Expr::Unevaluable(_)
            )
    }

    /// An argument selected within a definition may introduce its own
    /// LET values. Only slots bound inside that expression are local to
    /// the argument. The definition-wide cache keeps its original guard.
    fn state_free_root(
        &self,
        d: dive_ir::DefId,
        root: Option<ExprId>,
        params: bool,
        mut substs: Option<&mut Vec<dive_ir::DeclId>>,
    ) -> bool {
        const WORK: usize = 4096;
        // With `substs`, each item also carries the declarations substituted
        // around it within the walk (an index into `scopes`): a use of one of
        // those reads that substitution, not the call's dynamic context.
        // Substitutions are dynamically scoped, so a callee's body inherits
        // its call's.
        let mut scopes: Vec<Vec<dive_ir::DeclId>> = vec![Vec::new()];
        let mut todo = vec![(root.unwrap_or_else(|| self.ir.def(d).body), d, 0_usize)];
        let mut lets = std::collections::HashSet::new();
        let mut seen = std::collections::HashSet::new();
        let mut remaining = WORK;
        while let Some((e, frame, scope)) = todo.pop() {
            let Some(left) = remaining.checked_sub(1) else {
                return false;
            };
            remaining = left;
            if !seen.insert((e, frame, scope)) {
                continue;
            }
            let node = self.ir.node(e);
            if let Expr::SubstRef {
                decl,
                primed: false,
            } = node.expr
                && let Some(substs) = substs.as_deref_mut()
                && node.level == dive_ir::Level::Constant
            {
                if !self.substituted_input(decl, &scopes[scope], substs) {
                    return false;
                }
                continue;
            }
            if !Self::state_free_node(node) {
                return false;
            }
            // Keep the frame identity. Two definitions can use the same
            // slot number for completely different bindings.
            if root.is_some()
                && let Expr::Let { defs, .. } = &node.expr
            {
                let Some(left) = remaining.checked_sub(defs.len()) else {
                    return false;
                };
                remaining = left;
                for &id in defs {
                    let binding = self.ir.def(id);
                    if let DefScope::LetValue { slot, .. } = binding.scope {
                        lets.insert((frame, slot));
                        todo.push((binding.body, frame, scope));
                    }
                }
            }
            if let Expr::Local(local) = node.expr
                && !self.state_free_local(local, frame, params.then_some(d))
                && !(local.up == 0 && lets.contains(&(frame, local.slot)))
            {
                return false;
            }
            let direct = match node.expr {
                Expr::Def(d) => Some(OpRef::Def(d)),
                Expr::Const(c) => Some(OpRef::Const(c)),
                _ => None,
            };
            // Bound the temporary reference list before constructing it.
            match &node.expr {
                Expr::Apply { args, .. } if args.len() >= remaining => return false,
                Expr::Subst { bindings, .. } if bindings.len() >= remaining => return false,
                _ => {}
            }
            for op in node.expr.op_refs().into_iter().cloned().chain(direct) {
                let Some(left) = remaining.checked_sub(1) else {
                    return false;
                };
                remaining = left;
                match self.state_free_target(&op) {
                    Err(()) => return false,
                    Ok(Some(target)) => todo.push((self.ir.def(target).body, target, scope)),
                    Ok(None) => {}
                }
            }
            if substs.is_some()
                && let Expr::Subst { bindings, body } = &node.expr
            {
                // The substitutes are evaluated outside the substitution.
                for binding in bindings {
                    if let Arg::Expr { expr, .. } = binding.value {
                        todo.push((expr, frame, scope));
                    }
                }
                let inner = substituted_scope(&mut scopes, scope, bindings);
                todo.push((*body, frame, inner));
                continue;
            }
            if node
                .expr
                .try_for_each_child(|child| {
                    remaining = remaining.checked_sub(1).ok_or(())?;
                    todo.push((child, frame, scope));
                    Ok::<(), ()>(())
                })
                .is_err()
            {
                return false;
            }
        }
        true
    }

    /// The definition whose body [`Self::state_free`] walks for a reference
    /// to `op`: `None` when there is none to walk, `Err` when the reference
    /// is not state-free.
    fn state_free_target(&self, op: &OpRef) -> std::result::Result<Option<dive_ir::DefId>, ()> {
        let target = match op {
            OpRef::Def(d) => Some(*d),
            OpRef::Const(c) => match self.consts.get(c.index()).and_then(Option::as_ref) {
                Some(ConstBinding::Value(_)) => None,
                Some(ConstBinding::Def(d)) => Some(*d),
                None => return Err(()),
            },
            OpRef::Std(op) => {
                if op.impure() {
                    return Err(());
                }
                self.std_redirects.get(op).copied()
            }
            OpRef::Builtin(_) => None,
            OpRef::Param(_) | OpRef::Subst(_) | OpRef::Unbound(_) => return Err(()),
        };
        let Some(target) = target else {
            return Ok(None);
        };
        let target = self.redirect(target);
        if self.def_values.contains_key(&target) {
            return Ok(None);
        }
        let def = self.ir.def(target);
        if def.recursive || def.effects.intersects(dive_ir::Effects::IMPURE) {
            return Err(());
        }
        match def.std {
            Some(op) if op.impure() || self.std_redirects.contains_key(&op) => Err(()),
            Some(_) => Ok(None),
            None => Ok(Some(target)),
        }
    }

    /// Records the substituted constant `decl` that [`Self::state_free`]
    /// found used outside the substitutions in `scope` as an input of the
    /// call; `false` for a variable, which is not one.
    fn substituted_input(
        &self,
        decl: dive_ir::DeclId,
        scope: &[dive_ir::DeclId],
        substs: &mut Vec<dive_ir::DeclId>,
    ) -> bool {
        let info = self.ir.decl(decl);
        if info.variable || info.var.is_some() {
            return false;
        }
        if !scope.contains(&decl) && !substs.contains(&decl) {
            substs.push(decl);
        }
        true
    }

    /// Whether a local name in `frame`'s body is an input [`Self::state_free`]
    /// knows: a constructor binding, or a parameter of `own` (the definition
    /// whose parameters the caller binds to values).
    fn state_free_local(
        &self,
        local: dive_ir::LocalRef,
        frame: dive_ir::DefId,
        own: Option<dive_ir::DefId>,
    ) -> bool {
        local.up == 0
            && match self.ir.def(frame).frame.get(local.slot.index()) {
                Some(dive_ir::SlotInfo {
                    kind: dive_ir::SlotKind::Bound,
                    ..
                }) => true,
                Some(dive_ir::SlotInfo {
                    kind: dive_ir::SlotKind::Param,
                    ..
                }) => {
                    // A parameter of a top-level definition the walk reached
                    // through a call is bound to one of that call's
                    // arguments, which the walk visits in the caller's frame.
                    own == Some(frame)
                        || (own.is_some() && self.ir.def(frame).scope == DefScope::TopLevel)
                }
                _ => false,
            }
    }

    /// Calls a user definition: a new frame with the arguments bound
    /// (`getOpContext`: every expression argument is a `LazyValue`).
    pub(crate) fn call_def(
        self: &Arc<Self>,
        caller: &mut Env,
        st: &St,
        d: dive_ir::DefId,
        parent: Option<Arc<crate::env::Frame>>,
        args: &[Arg],
        e: ExprId,
    ) -> Result<Ev> {
        // A configured Boolean replaces an operator application as a value.
        // Neither its original body nor its arguments are demanded.
        if !args.is_empty()
            && let Some(value) = self.def_values.get(&d)
        {
            return Ok(Ev::V(value.clone()));
        }
        // A recursion can run for long without a loop of its own.
        if self.ir.def(d).recursive {
            self.loop_work()?;
        } else {
            self.application_stop()?;
        }
        if let Some(r) = self.startup_call(caller, st, d, args, e) {
            return r;
        }
        let mut callee = self.callee_env(caller, st, d, parent, args)?;
        let _g = self.enter(e)?;
        let def = self.ir.def(d);
        if st.control == control::CLEAR
            && matches!((&st.s0, &st.s1), (StateRef::Vals(_), StateRef::Vals(_)))
            && matches!(
                self.ir.expr(def.body),
                Expr::Junction {
                    kind: JunctionKind::Or,
                    ..
                }
            )
            && let Some(result) = self.tail_disjunction(&mut callee, st, d)
        {
            return result;
        }
        self.eval(&mut callee, st, def.body)
    }

    /// Test a pure action on an explicit step. A disjunction ending in
    /// a direct self call can keep checking its prefix in the next frame
    /// without retaining the caller on the Rust stack. A step with no finite witness
    /// remains bounded by the normal depth limit.
    fn tail_disjunction(
        self: &Arc<Self>,
        callee: &mut Env,
        st: &St,
        d: dive_ir::DefId,
    ) -> Option<Result<Ev>> {
        let def = self.ir.def(d);
        if def.scope != DefScope::TopLevel
            || def.params.is_empty()
            || def.params.iter().any(|param| param.arity != 0)
            || def.effects.intersects(Effects::IMPURE | Effects::OPEN)
            || callee.dynamic.subst.is_some()
        {
            return None;
        }
        let mut tail = def.body;
        // The final call may sit inside another disjunction on the right.
        let mut prefix = Vec::new();
        while let Expr::Junction {
            kind: JunctionKind::Or,
            items,
            bulleted,
        } = self.ir.expr(tail)
        {
            let (&last, terms) = items.split_last()?;
            let binary = (!bulleted && items.len() == 2).then_some(tail);
            prefix.extend(terms.iter().map(|&term| (term, binary)));
            tail = last;
        }
        let Expr::Apply {
            callee: OpRef::Def(target),
            args,
        } = self.ir.expr(tail)
        else {
            return None;
        };
        if self.redirect(*target) != d || prefix.is_empty() || self.impure_redirect() {
            return None;
        }
        let initial = callee.clone();
        Some((|| {
            let mut open = crate::eq3::Open::default();
            for depth in 0..self.opts.max_depth {
                for &(term, binary) in &prefix {
                    let message = |c: &Self, v| match binary {
                        Some(node) => EvalError::general(format!(
                            "Attempted to evaluate an expression of form P \\/ Q when P was\n{v}.\n{}",
                            c.loc(node)
                        )),
                        None => EvalError::general(format!(
                            "A non-boolean expression ({v}) was used as a formula in a disjunction.\n{}",
                            c.loc(term)
                        )),
                    };
                    let mut holds = self.kleene_bool(callee, st, term, &mut open, message);
                    // The same term may read several different late arguments.
                    for _ in 0..args.len() {
                        let Err(error) = &holds else { break };
                        if depth == 0 || error.depth_path().is_none() {
                            break;
                        }
                        self.resolve_delayed_demand(&initial, callee, st, args, error)?;
                        holds = self.kleene_bool(callee, st, term, &mut open, message);
                    }
                    if holds? == Some(true) {
                        return Ok(Ev::V(Value::Bool(true)));
                    }
                }
                *callee = self.callee_env(callee, st, d, None, args)?;
            }
            Err(EvalError::resource_limit("next-state action evaluation limit").at(tail))
        })())
    }

    /// Applying a lazy function may hit the depth guard *after* forcing
    /// its thunk returned. Track direct parameter reads and forwarding
    /// through helper parameters, verifying the very same cached lambda.
    fn applied_argument(
        &self,
        mut env: &Env,
        st: &St,
        mut expr: ExprId,
        f: &Arc<LazyFcn>,
        mut error: EvalError,
    ) -> EvalError {
        if error.depth_path().is_none() {
            return error;
        }
        for _ in 0..self.opts.max_depth {
            let Expr::Local(local) = self.ir.expr(expr) else {
                break;
            };
            let Some(Sv::Thunk(t)) = env
                .frame_up(local.up)
                .and_then(|frame| frame.slots.get(local.slot.index()))
            else {
                break;
            };
            if !matches!(t.cached(st, self.expression_cache()), Some(Ev::F(v)) if Arc::ptr_eq(f, &v))
            {
                break;
            }
            error = error.forcing(t.env.frame.def, t.expr);
            env = &t.env;
            expr = t.expr;
        }
        error
    }

    /// A closed function argument has already been read on the failed
    /// path. Only retry ordinary finite constructors as values, the same
    /// ones reducible at action splitting. Bound the number of cells per
    /// frame and never enumerate a deferred set.
    fn delayed_value(self: &Arc<Self>, t: &Arc<Thunk>, st: &St) -> Result<Option<Value>> {
        match self.force(&mut t.env.clone(), &Sv::Thunk(t.clone()), st, t.expr)? {
            Ev::V(v) => Ok(Some(v)),
            Ev::F(f) => {
                if f.rec_slot.is_none()
                    && f.excepts.is_empty()
                    && f.arity() == 1
                    && let [bound] = f.bounds.as_slice()
                    && is_reducible(&bound.domain)
                    && crate::startup_fixed::no_deferred_set(&bound.domain)
                    && let Value::Set(domain) = &bound.domain
                    && domain.size(self.ctx)? <= u64::from(self.opts.max_depth)
                {
                    return self.materialize(&f).map(Some);
                }
                Ok(None)
            }
        }
    }

    /// The first read of a late argument can demand hundreds of earlier
    /// frames. Only after a depth failure, evaluate the demanded arguments
    /// from oldest to newest in their original environments. This fills
    /// their ordinary per-step thunk caches without evaluating unused slots.
    fn resolve_delayed_demand(
        self: &Arc<Self>,
        initial: &Env,
        callee: &Env,
        st: &St,
        args: &[Arg],
        error: &EvalError,
    ) -> Result<()> {
        let d = initial.frame.def;
        // The original arguments must be closed on their own. The tail
        // expressions may also use those parameters, inductively.
        for (i, arg) in args.iter().enumerate() {
            let closed = match initial.frame.slots.get(i) {
                Some(Sv::Val(v)) => crate::startup_fixed::no_deferred_set(v),
                Some(Sv::Thunk(t)) => {
                    self.state_free_root(t.env.frame.def, Some(t.expr), false, None)
                }
                _ => false,
            };
            if !closed
                || !matches!(arg, Arg::Expr { expr, .. } if self.state_free_root(d, Some(*expr), true, None))
            {
                return Err(error.clone());
            }
        }
        let mut stack = Self::delayed_arguments(callee, args, error);
        if stack.is_empty() {
            return Err(error.clone());
        }
        // An older demand can itself exceed the depth guard. Bound total
        // retries, including non-linear dependencies.
        for _ in 0..self.opts.max_depth.saturating_mul(2) {
            let Some(t) = stack.last() else { return Ok(()) };
            match self.delayed_value(t, st) {
                Ok(Some(v)) if crate::startup_fixed::no_deferred_set(&v) => {
                    stack.pop();
                }
                Err(e) if e.depth_path().is_some() => {
                    let older = Self::delayed_arguments(&t.env, args, &e);
                    if older.is_empty() {
                        break;
                    }
                    stack.extend(older);
                }
                Err(e)
                    if e.interruption().is_some()
                        || e.class() == crate::ErrorClass::ResourceLimit =>
                {
                    return Err(e);
                }
                _ => break,
            }
        }
        Err(error.clone())
    }

    /// Follow only actual reads of this self-call's arguments. Ignore
    /// intervening LETs or calls to helpers, which have their own thunks.
    fn delayed_arguments(mut frame: &Env, args: &[Arg], error: &EvalError) -> Vec<Arc<Thunk>> {
        let mut chain = Vec::new();
        for &(d, expr) in error.depth_path().unwrap_or_default().iter().rev() {
            if d != frame.frame.def {
                continue;
            }
            let Some(slot) = args
                .iter()
                .position(|a| matches!(a, Arg::Expr { expr: id, .. } if *id == expr))
            else {
                continue;
            };
            let Some(Sv::Thunk(t)) = frame.frame.slots.get(slot) else {
                break;
            };
            if t.env.frame.def != d || t.expr != expr {
                break;
            }
            chain.push(t.clone());
            frame = &t.env;
        }
        chain
    }

    /// The environment a call of `d` evaluates its body in: a new frame with
    /// the arguments bound (`getOpContext`), in the caller's dynamic context.
    pub(crate) fn callee_env(
        self: &Arc<Self>,
        caller: &mut Env,
        st: &St,
        d: dive_ir::DefId,
        parent: Option<Arc<crate::env::Frame>>,
        args: &[Arg],
    ) -> Result<Env> {
        let def = self.ir.def(d);
        if args.len() != def.params.len() {
            return Err(EvalError::bug(format!(
                "{} applied to {} arguments, expects {}",
                def.name,
                args.len(),
                def.params.len()
            )));
        }
        let parent = match def.scope {
            DefScope::Local { .. } | DefScope::Inline { .. } => match parent {
                Some(p) => Some(p),
                None => Some(
                    caller
                        .frame_at_depth(def.depth.saturating_sub(1))
                        .cloned()
                        .ok_or_else(|| {
                            EvalError::bug(format!("no enclosing frame for {}", def.name))
                        })?,
                ),
            },
            _ => None,
        };
        let mut callee = Env::new(
            d,
            def.depth,
            def.frame.len(),
            parent,
            caller.dynamic.clone(),
        );
        for (i, a) in args.iter().enumerate() {
            let sv = self.arg_value(caller, st, a)?;
            callee.bind(i, sv);
        }
        Ok(callee)
    }

    /// What an argument binds a parameter to.
    pub(crate) fn arg_value(self: &Arc<Self>, caller: &mut Env, st: &St, a: &Arg) -> Result<Sv> {
        Ok(match a {
            Arg::Expr { expr, pass } => match pass {
                Pass::Lazy => match self.settled(caller, *expr) {
                    Some(v) => Sv::Val(v),
                    None => Sv::Thunk(Thunk::new(*expr, caller.clone(), true)),
                },
                Pass::Strict | Pass::Direct => {
                    Sv::from(self.eval(caller, st, *expr).map_err(EvalError::of_part)?)
                }
            },
            Arg::Op { op: o, .. } => Sv::op(self.op_argument(caller, o)?),
        })
    }

    /// The value of an argument that needs no `LazyValue`: a literal, or a
    /// name already bound to a value. Evaluating either cannot fail, has no
    /// effect and does not depend on the states, so binding the value
    /// directly is indistinguishable from TLC's lazy binding, and the call
    /// allocates no thunk for the argument.
    pub(crate) fn settled(&self, env: &Env, expr: ExprId) -> Option<Value> {
        match &self.ir.node(expr).expr {
            Expr::Bool(_) | Expr::Num(_) | Expr::Str(_) | Expr::Decimal { .. } => {
                match &self.lits[expr.index()] {
                    Lit::Val(v) => Some(v.clone()),
                    Lit::Err(_) | Lit::None => None,
                }
            }
            Expr::Local(lr) => match self.slot(env, *lr).ok()? {
                Sv::Val(v) => Some(v.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    /// The operator an operator argument denotes (`getVal` for an
    /// `OpArgNode`: looked up in the current context).
    pub(crate) fn op_value(&self, env: &Env, o: &OpRef) -> Result<OpVal> {
        Ok(match o {
            OpRef::Def(d) => {
                let d = self.redirect(*d);
                let def = self.ir.def(d);
                let parent = match def.scope {
                    DefScope::Local { .. } | DefScope::Inline { .. } => {
                        env.frame_at_depth(def.depth.saturating_sub(1)).cloned()
                    }
                    _ => None,
                };
                OpVal::Def {
                    def: d,
                    parent,
                    dynamic: None,
                }
            }
            OpRef::Param(lr) => match self.slot(env, *lr)? {
                Sv::Op(op) => (**op).clone(),
                _ => return Err(EvalError::bug("operator parameter bound to a value")),
            },
            OpRef::Std(op) => OpVal::Std(*op),
            OpRef::Builtin(op) => OpVal::Builtin(*op),
            OpRef::Const(c) => match self.consts.get(c.index()).and_then(Option::as_ref) {
                Some(ConstBinding::Def(d)) => OpVal::Def {
                    def: self.redirect(*d),
                    parent: None,
                    dynamic: None,
                },
                _ => OpVal::Const(*c),
            },
            OpRef::Subst(decl) => match env.dynamic.lookup(*decl) {
                Some(Sv::Op(op)) => (**op).clone(),
                Some(_) => {
                    return Err(EvalError::unsupported(
                        "an operator substituted by a non-operator expression",
                    ));
                }
                None => match self.ir.decl(*decl).constant {
                    Some(c) => self.op_value(env, &OpRef::Const(c))?,
                    None => OpVal::Unbound(self.ir.decl(*decl).name.as_str().into()),
                },
            },
            OpRef::Unbound(name) => OpVal::Unbound(name.as_ref().into()),
        })
    }

    fn eval_apply(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        callee: &OpRef,
        args: &[Arg],
        e: ExprId,
    ) -> Result<Ev> {
        match callee {
            OpRef::Def(d0) => {
                let d = self.redirect(*d0);
                // `Nat = {0}` on the root's own definition, where another copy
                // of `Nat` keeps the operator.
                if args.is_empty()
                    && let Some(value) = self.def_values.get(&d)
                {
                    return Ok(Ev::V(value.clone()));
                }
                if let Some(op) = self.ir.def(d).std {
                    return self.eval_std(env, st, op, args, e);
                }
                if args.is_empty() {
                    return self.eval_def_use(env, st, *d0, e);
                }
                self.call_def(env, st, d, None, args, e)
            }
            OpRef::Std(op) => self.eval_std(env, st, *op, args, e),
            _ => {
                let op = self.op_value(env, callee)?;
                self.apply_op(&op, env, st, args, e)
            }
        }
    }

    /// [`Self::op_value`] for an operator passed as an argument or
    /// substituted. Where it matters to an `ENABLED` whose module level the
    /// operator belongs to, it keeps its context.
    pub(crate) fn op_argument(&self, env: &Env, o: &OpRef) -> Result<OpVal> {
        let mut op = self.op_value(env, o)?;
        if self.isolates_enabled
            && matches!(o, OpRef::Def(_))
            && let OpVal::Def { def, dynamic, .. } = &mut op
            && crate::enabled_scope::reads_state(self.ir.def(*def).level)
        {
            *dynamic = Some(env.dynamic.clone());
        }
        Ok(op)
    }

    /// The context the body of an operator passed in `passed` is evaluated
    /// in, called from `caller`.
    pub(crate) fn op_dynamic(&self, st: &St, caller: &Dyn, passed: &Dyn) -> Dyn {
        let mut dynamic = passed.clone();
        if self.isolates_enabled {
            dynamic.at.clone_from(&caller.at);
            dynamic.change_slot.clone_from(&caller.change_slot);
        }
        if let Some(scope) = &st.enabled {
            scope.enter(&mut dynamic);
        }
        dynamic
    }

    /// A captured environment, inside the `ENABLED` being decided.
    pub(crate) fn captured(&self, st: &St, env: &Env) -> Env {
        EnabledScope::inside(st.enabled.as_ref(), env).into_owned()
    }

    /// Admits reading or assigning the primed variable `name` at `e` in the
    /// `ENABLED` `scope`, if one is being decided.
    pub(crate) fn admit_primed(
        self: &Arc<Self>,
        scope: Option<&Arc<EnabledScope>>,
        env: &Env,
        name: &str,
        e: ExprId,
    ) -> Result<()> {
        let Some(scope) = scope else {
            return Ok(());
        };
        let root = || self.root_variable(env, e);
        if scope.admit(name, &EnabledScope::inside(Some(scope), env).dynamic, root) {
            Ok(())
        } else {
            Err(self.mixed_primes(e))
        }
    }

    /// The answer `found` of the `ENABLED` `scope` over the action `e`, with
    /// the step it found, if it kept one. If it met primed variables of two
    /// module levels, "yes" is an answer only for a step that does not depend
    /// on whether two of them are one variable.
    pub(crate) fn settle_levels(
        &self,
        scope: Option<&Arc<EnabledScope>>,
        found: Result<bool>,
        step: Option<&crate::NamedState>,
        e: ExprId,
    ) -> Result<bool> {
        let Some(scope) = scope.filter(|scope| scope.is_mixed()) else {
            return found;
        };
        let same = |a: &Value, b: &Value| self.same_state(a, b).unwrap_or(false);
        match found {
            Ok(true) if !step.is_some_and(|step| scope.settled(|name| step.get(name), same)) => {
                Err(self.mixed_primes(e))
            }
            Err(error) if error.undefined_identifier().is_some() => Err(self.mixed_primes(e)),
            found => found,
        }
    }

    /// [`Self::settle_levels`] for what the specification writes as `ENABLED`.
    /// Where a primed variable of an instance stands for no variable of its
    /// own in the root module, as with `v <- 0`, TLC reads the instance's
    /// expression for it and dive searches its values (D-081). An error of
    /// that search may be dive's alone, so it is a refusal.
    pub(crate) fn settle_enabled(
        &self,
        scope: Option<&Arc<EnabledScope>>,
        found: Result<bool>,
        step: Option<&crate::NamedState>,
        e: ExprId,
    ) -> Result<bool> {
        let found = self.settle_levels(scope, found, step, e);
        if scope.is_none_or(|scope| scope.stands_for_root(|_| true)) {
            return found;
        }
        found.map_err(|error| {
            if error.is_of_specification() && !crate::eq3::is_open(&error) {
                error
            } else {
                error.refused_at(&self.loc(e))
            }
        })
    }

    fn mixed_primes(&self, e: ExprId) -> EvalError {
        EvalError::unsupported(format!(
            "ENABLED in an INSTANCE that renames variables, over primed variables of its own and of an argument from outside that INSTANCE ({})",
            self.loc(e)
        ))
    }

    /// Enters an `ENABLED` in `dynamic` (`Context.branch`).
    pub(crate) fn open_enabled(&self, dynamic: &mut Dyn) -> Result<Option<Arc<EnabledScope>>> {
        dynamic.branch();
        if !self.isolates_enabled {
            return Ok(None);
        }
        let scope = EnabledScope::open(&self.ir, dynamic);
        if self.configured_state && scope.renamed() {
            return Err(EvalError::unsupported(
                "ENABLED in an INSTANCE that renames variables, with a constant or operator the configuration binds to a definition that reads variables",
            ));
        }
        Ok(Some(scope))
    }

    /// Applies an operator value to arguments evaluated in `env`.
    pub(crate) fn apply_op(
        self: &Arc<Self>,
        op: &OpVal,
        env: &mut Env,
        st: &St,
        args: &[Arg],
        e: ExprId,
    ) -> Result<Ev> {
        match op {
            OpVal::Def {
                def,
                parent,
                dynamic,
            } => {
                if let Some(s) = self.ir.def(*def).std {
                    return self.eval_std(env, st, s, args, e);
                }
                match dynamic {
                    Some(d) => {
                        // As `call_def`: a configured Boolean replaces the
                        // application.
                        if !args.is_empty()
                            && let Some(value) = self.def_values.get(def)
                        {
                            return Ok(Ev::V(value.clone()));
                        }
                        // The arguments are the caller's.
                        let mut callee = self.callee_env(env, st, *def, parent.clone(), args)?;
                        callee.dynamic = self.op_dynamic(st, &env.dynamic, d);
                        let _g = self.enter(e)?;
                        self.eval(&mut callee, st, self.ir.def(*def).body)
                    }
                    None => self.call_def(env, st, *def, parent.clone(), args, e),
                }
            }
            OpVal::Std(s) => self.eval_std(env, st, *s, args, e),
            OpVal::Builtin(b) => {
                let mut exprs = Vec::with_capacity(args.len());
                for a in args {
                    match a {
                        Arg::Expr { expr, .. } => exprs.push(*expr),
                        Arg::Op { .. } => {
                            return Err(EvalError::unsupported(
                                "a built-in operator applied to an operator argument",
                            ));
                        }
                    }
                }
                self.eval_builtin(env, st, *b, &exprs, e)
            }
            OpVal::Const(c) => match self.consts.get(c.index()).and_then(Option::as_ref) {
                Some(ConstBinding::Def(d)) => {
                    self.call_def(env, st, self.redirect(*d), None, args, e)
                }
                Some(ConstBinding::Value(v)) if args.is_empty() => Ok(Ev::V(v.clone())),
                _ => {
                    let name = self
                        .ir
                        .consts()
                        .get(c.index())
                        .map_or("?", |d| self.ir.decl(*d).name.as_str());
                    Err(self.undefined(name, e))
                }
            },
            OpVal::Unbound(name) => Err(self.undefined(name, e)),
        }
    }

    // -----------------------------------------------------------------------------
    // Logic
    // -----------------------------------------------------------------------------

    /// Binds the zero-arity definitions of a `LET`, each over the context that
    /// includes the ones before it.
    #[inline]
    pub(crate) fn bind_values(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        defs: &[dive_ir::DefId],
    ) -> Result<()> {
        for &d in defs {
            let def = self.ir.def(d);
            if let DefScope::LetValue { slot, pass, .. } = def.scope {
                let sv = match pass {
                    Pass::Strict => {
                        Sv::from(self.eval(env, st, def.body).map_err(EvalError::of_part)?)
                    }
                    Pass::Lazy | Pass::Direct => Sv::Thunk(Thunk::new(def.body, env.clone(), true)),
                };
                env.bind(slot.index(), sv);
            }
        }
        Ok(())
    }

    /// The dynamic context of the body of an instance with `bindings`.
    #[inline]
    pub(crate) fn substituted(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        bindings: &[dive_ir::SubstBinding],
    ) -> Result<Dyn> {
        let outer = env.clone();
        let mut dynamic = env.dynamic.clone();
        for b in bindings {
            let val = match &b.value {
                Arg::Expr { expr, pass } => match pass {
                    Pass::Strict => Sv::from(
                        self.eval(&mut outer.clone(), st, *expr)
                            .map_err(EvalError::of_part)?,
                    ),
                    Pass::Lazy | Pass::Direct => Sv::Thunk(Thunk::new(*expr, outer.clone(), true)),
                },
                Arg::Op { op: o, .. } => Sv::op(self.op_argument(&outer, o)?),
            };
            dynamic.push(b.decl, val);
        }
        Ok(dynamic)
    }

    /// Whether `sub` has the same value in both states of the step `st`.
    #[inline]
    pub(crate) fn same_step(self: &Arc<Self>, env: &mut Env, st: &St, sub: ExprId) -> Result<bool> {
        let v0 = self.eval_v(
            env,
            &St {
                s0: st.s0.clone(),
                s1: StateRef::Empty,
                control: st.control,
                enabled: st.enabled.clone(),
            },
            sub,
        )?;
        let v1 = self.eval_v(
            env,
            &St {
                s0: st.s1.clone(),
                s1: StateRef::Null,
                control: St::primed_if_enabled(st.control),
                enabled: st.enabled.clone(),
            },
            sub,
        )?;
        self.same_state(&v0, &v1)
    }

    fn eval_junction(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        kind: JunctionKind,
        bulleted: bool,
        items: &[ExprId],
        e: ExprId,
    ) -> Result<Ev> {
        let mut open = crate::eq3::Open::default();
        match self.junction_operands(env, st, kind, bulleted, items, e, &mut open) {
            Err(error) if kind == JunctionKind::And => self
                .settle_failure(&mut open, error, || {
                    let mut open = crate::eq3::Open::default();
                    let result =
                        self.junction_operands(env, st, kind, bulleted, items, e, &mut open);
                    match result {
                        Ok(ev) => self.force_fcn(ev),
                        Err(error) => Err(open.before_failure(&error).unwrap_or(error)),
                    }
                })
                .map(Ev::V),
            Err(error) => self.settle_past(&mut open, error, || {
                let mut open = crate::eq3::Open::default();
                self.junction_operands(env, st, kind, bulleted, items, e, &mut open)
            }),
            result => result,
        }
    }

    /// The operands of [`Self::eval_junction`] in order. After a failure
    /// `open` holds the open operands before it.
    #[allow(
        clippy::too_many_arguments,
        reason = "a junction node's parts with the evaluation context"
    )]
    fn junction_operands(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        kind: JunctionKind,
        bulleted: bool,
        items: &[ExprId],
        e: ExprId,
        open: &mut crate::eq3::Open,
    ) -> Result<Ev> {
        let and = kind == JunctionKind::And;
        if bulleted || items.len() != 2 {
            // OPCODE_cl / OPCODE_dl
            let what = if and { "conjunction" } else { "disjunction" };
            for &i in items {
                let b = self.kleene_bool(env, st, i, open, |c, v| {
                    EvalError::general(format!(
                        "A non-boolean expression ({}) was used as a formula in a {what}.\n{}",
                        v,
                        c.loc(i)
                    ))
                })?;
                if b == Some(!and) {
                    return Ok(Ev::V(Value::Bool(!and)));
                }
            }
            return std::mem::take(open)
                .error()
                .map_or(Ok(Ev::V(Value::Bool(and))), Err);
        }
        // OPCODE_land / OPCODE_lor
        let sym = if and { "P /\\ Q" } else { "P \\/ Q" };
        let p = self.kleene_bool(env, st, items[0], open, |c, v| {
            EvalError::general(format!(
                "Attempted to evaluate an expression of form {sym} when P was\n{}.\n{}",
                v,
                c.loc(e)
            ))
        })?;
        if p == Some(!and) {
            return Ok(Ev::V(Value::Bool(!and)));
        }
        let q = self.kleene_bool(env, st, items[1], open, |c, v| {
            EvalError::general(format!(
                "Attempted to evaluate an expression of form {sym} when Q was\n{}.\n{}",
                v,
                c.loc(e)
            ))
        })?;
        match (p, q) {
            (_, Some(q)) if q != and => Ok(Ev::V(Value::Bool(q))),
            (Some(_), Some(q)) => Ok(Ev::V(Value::Bool(q))),
            _ => Err(std::mem::take(open)
                .error()
                .unwrap_or_else(|| EvalError::bug("an open junction without an error"))),
        }
    }

    /// [`Self::eval_bool`], strong-Kleene in the default profile (ADR 0172):
    /// `None` when the answer depends on an equality TLA+ leaves open, the
    /// error kept in `open`.
    fn kleene_bool(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        e: ExprId,
        open: &mut crate::eq3::Open,
        msg: impl FnOnce(&Self, &'static str) -> EvalError,
    ) -> Result<Option<bool>> {
        match self.eval_bool(env, st, e, msg) {
            Err(error)
                if self.opts.comparisons == Comparisons::Tla && crate::eq3::is_open(&error) =>
            {
                open.note(error);
                Ok(None)
            }
            other => other.map(Some),
        }
    }

    /// `IF c THEN a ELSE b` whose condition is open: the branches' common
    /// value when they are equal whatever TLA+ leaves open, else the
    /// condition's error.
    fn open_if(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        a: ExprId,
        b: ExprId,
        open: crate::eq3::Open,
    ) -> Result<Ev> {
        let cond = open
            .error()
            .unwrap_or_else(|| EvalError::bug("an open condition without an error"));
        let (x, y) = crate::eq3::in_open_branch(|| (self.eval(env, st, a), self.eval(env, st, b)));
        // An effect in a branch would depend on which branch TLA+ leaves
        // open: the refusal stands, before any effect ran. Core refuses the
        // same.
        for r in [&x, &y] {
            if let Err(error) = r
                && crate::eq3::is_effect_in_open_branch(error)
            {
                return Err(error.clone());
            }
        }
        let boolean = cond.is_boolean() && gives_boolean(&x) && gives_boolean(&y);
        let cond = cond.boolean(boolean);
        let value = |ev: Result<Ev>| self.force_fcn(ev?);
        let (Ok(x), Ok(y)) = (value(x), value(y)) else {
            return Err(cond);
        };
        if x == y {
            return Ok(Ev::V(x));
        }
        match crate::tla_cmp::equals(self, &x, &y) {
            Ok(true) => Ok(Ev::V(x)),
            Ok(false) => Err(cond),
            // Both the condition and the branches' equality are open: the
            // value depends on both, settled jointly when they relate
            // known scalars.
            Err(e) if crate::eq3::is_open(&e) => {
                let mut both = crate::eq3::Open::default();
                both.note(cond);
                both.note(e);
                Err(both
                    .error()
                    .unwrap_or_else(|| EvalError::bug("an open condition without an error")))
            }
            Err(_) => Err(crate::eq3::undecided(
                "an IF whose condition and branches compare values",
            )),
        }
    }

    fn eval_case(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        arms: &[CaseArm],
        other: Option<ExprId>,
        e: ExprId,
    ) -> Result<Ev> {
        // OPCODE_case
        for arm in arms {
            let g = arm.guard;
            let b = self
                .eval_bool(env, st, g, |c, v| {
                    EvalError::general(format!(
                        "A non-boolean expression ({}) was used as a condition of a CASE. {}",
                        v,
                        c.loc(g)
                    ))
                })
                .map_err(EvalError::of_part)?;
            if b {
                return self.eval(env, st, arm.value);
            }
        }
        match other {
            Some(o) => self.eval(env, st, o),
            None if let Some(operator) = self.ir.operator_of_table(e) => {
                Err(EvalError::general(format!(
                    "Attempted to apply the operator {operator} to arguments for which the configuration gives no value.\n{}",
                    self.loc(e)
                )))
            }
            None => Err(EvalError::general(format!(
                "Attempted to evaluate a CASE with no conditions true.\n{}",
                self.loc(e)
            ))),
        }
    }

    // -----------------------------------------------------------------------------
    // Binders
    // -----------------------------------------------------------------------------

    /// Binds one element to a group's variables (a tuple pattern
    /// destructures it).
    pub(crate) fn bind_one(
        &self,
        env: &mut Env,
        slots: &[usize],
        tuple: bool,
        x: &Value,
        e: ExprId,
    ) -> Result<()> {
        if !tuple {
            if let Some(&s) = slots.first() {
                env.bind(s, Sv::Val(x.clone()));
            }
            return Ok(());
        }
        let elems = match x {
            Value::Fcn(f) => f.as_tuple(),
            _ => None,
        };
        match elems {
            Some(t) if t.len() == slots.len() => {
                for (&s, v) in slots.iter().zip(t.iter()) {
                    env.bind(s, Sv::Val(v.clone()));
                }
                Ok(())
            }
            _ => Err(EvalError::unsupported(format!(
                "a tuple pattern bound to the non-matching value {} ({})",
                self.ppr(x),
                self.loc(e)
            ))),
        }
    }

    /// `Tool.contexts` and `ContextEnumerator`: evaluates every group's
    /// domain in order, then calls `body` for each binding, the first
    /// variable varying fastest. `body` returns `false` to stop.
    pub(crate) fn for_each_context(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        bounds: &[Bound],
        e: ExprId,
        body: &mut dyn FnMut(&Arc<Self>, &mut Env) -> Result<bool>,
    ) -> Result<()> {
        self.for_each_hinted_context(env, st, bounds, e, None, false, body)
            .map(|_| ())
    }

    /// [`Self::for_each_context`] for `\A` and `\E`, which bind the
    /// elements of an unbuilt set literal as written (ADR 0172 rule 1).
    pub(crate) fn for_each_quantified_context(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        bounds: &[Bound],
        e: ExprId,
        body: &mut dyn FnMut(&Arc<Self>, &mut Env) -> Result<bool>,
    ) -> Result<()> {
        self.for_each_hinted_context(env, st, bounds, e, None, true, body)
            .map(|_| ())
    }

    /// [`Self::for_each_context`], where an infinite domain ranges over the
    /// `hints` that are its members instead of failing. Returns the first
    /// such domain's non-enumerable error, which the caller reports unless a
    /// context decided the construct; without one, `None`.
    #[allow(
        clippy::too_many_arguments,
        reason = "one entry for every bounded construct's contexts"
    )]
    pub(crate) fn for_each_hinted_context(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        bounds: &[Bound],
        e: ExprId,
        hints: Option<&[Value]>,
        unbuilt: bool,
        body: &mut dyn FnMut(&Arc<Self>, &mut Env) -> Result<bool>,
    ) -> Result<Option<EvalError>> {
        let mut binders: Vec<Binder> = Vec::new();
        let mut columns: Vec<ContextColumn> = Vec::new();
        let mut hinted = None;
        for b in bounds {
            let Some(dom) = b.domain else {
                return Err(EvalError::bug("unbounded binder in a bounded construct"));
            };
            let set = self.eval_v(env, st, dom)?;
            let Value::Set(s) = &set else {
                return Err(self.non_enumerable_bound(&set, dom));
            };
            if let Some(hints) = hints
                && (!is_enumerable(&set) || s.is_infinite())
            {
                // Only members of the domain are tried; a hint that cannot
                // be compared with it is not one.
                let mut members = Vec::new();
                for hint in hints {
                    if crate::core::unless_stopped(self.member(hint, &set))?.unwrap_or(false) {
                        members.push(hint.clone());
                    }
                }
                hinted.get_or_insert_with(|| self.non_enumerable_bound(&set, dom));
                let column = ContextColumn::Stored {
                    values: members.into(),
                    index: 0,
                };
                push_binders(b, column, &mut binders, &mut columns);
                continue;
            }
            if unbuilt && let Some(elems) = crate::tla_cmp::unbuilt_elements(s) {
                // `\A`/`\E` over a literal whose identity TLA+ leaves open
                // binds its elements as written (ADR 0172 rule 1).
                let column = ContextColumn::Stored {
                    values: elems.to_vec().into(),
                    index: 0,
                };
                push_binders(b, column, &mut binders, &mut columns);
                continue;
            }
            if !is_enumerable(&set) {
                return Err(self.non_enumerable_bound(&set, dom));
            }
            // Tool.contexts constructs every domain enumerator before asking
            // for any context. Only primitive interval enumeration is streamed;
            // every other domain keeps its existing eager explore path/order.
            let restricted = self.guarded_subset(env, st, e, s)?;
            let s = restricted.as_ref().unwrap_or(s);
            let column = if s.as_interval().is_some() {
                ContextColumn::interval(s, self.ctx)?
            } else {
                let values = match self.explore(s) {
                    Err(error) if unbuilt => self.listed_as_written(s, error)?,
                    listed => listed?,
                };
                ContextColumn::Stored { values, index: 0 }
            };
            push_binders(b, column, &mut binders, &mut columns);
        }
        if columns.iter().any(ContextColumn::is_empty) {
            return Ok(hinted);
        }
        loop {
            self.loop_work()?;
            for (k, b) in binders.iter().enumerate() {
                let x = columns[k].current()?;
                if b.tuple {
                    match x.as_ref() {
                        Value::Fcn(f) if f.as_tuple().is_some_and(|t| t.len() == b.slots.len()) => {
                            self.bind_one(env, &b.slots, true, x.as_ref(), e)?;
                        }
                        _ => {
                            return Err(self.tuple_error(x.as_ref(), b.slots.len()));
                        }
                    }
                } else {
                    env.bind(b.slots[0], Sv::Val(x.into_owned()));
                }
            }
            if !body(self, env)? {
                return Ok(hinted);
            }
            // Advance the odometer, first position fastest.
            let mut k = 0;
            loop {
                if k == columns.len() {
                    return Ok(hinted);
                }
                if columns[k].advance()? {
                    break;
                }
                k += 1;
            }
        }
    }

    pub(crate) fn non_enumerable_bound(&self, v: &Value, dom: ExprId) -> EvalError {
        // `Value.getNonEnumerableErrorMsg`, overridden by `Naturals`,
        // `Integers` and `Sequences`.
        let p = self.ppr(v);
        let loc = self.loc(dom);
        let kind = match v {
            Value::Set(s) => Some(s.kind()),
            _ => None,
        };
        let infinite = |set: &str| {
            format!(
                "TLC encountered the non-enumerable quantifier bound\n{p}\n{loc}\nThe set {set} contains infinitely many elements. As a result, TLC cannot evaluate expressions that\nuniversally (\\A) or existentially (\\E) quantify over {p}, because this would require checking an\ninfinite number of cases. Note that TLC handles set membership like T \\subseteq {set} for any finite set T."
            )
        };
        EvalError::unenumerable(match kind {
            Some(dive_value::SetKind::Nat) => infinite("Nat"),
            Some(dive_value::SetKind::Int) => infinite("Int"),
            Some(dive_value::SetKind::Seq) => format!(
                "TLC encountered the non-enumerable quantifier bound\n{p}\n{loc}\nIn TLA+, Seq(S) represents the set of all finite sequences whose elements come from the set S. Even when S\nis a finite set, the number of possible sequences in Seq(S) is unbounded because sequences can have any\nfinite length (e.g., length 0, 1, 2, and so on). As a result, TLC cannot evaluate expressions that\nuniversally (\\A) or existentially (\\E) quantify over {p}, because this would require checking an\ninfinite number of cases. Note that for a finite set of sequences s, TLC handles s \\subseteq Seq(S).\nSee https://explain.tlapl.us/seq-unenumerable for additional details."
            ),
            _ => format!("TLC encountered a non-enumerable quantifier bound\n{p}.\n{loc}"),
        })
    }

    fn eval_quant(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        exists: bool,
        bounds: &[Bound],
        body: ExprId,
        e: ExprId,
    ) -> Result<Ev> {
        let mut open = crate::eq3::Open::default();
        match self.quant_over(env, st, exists, bounds, body, e, &mut open) {
            Err(error) => self.settle_past(&mut open, error, || {
                let mut open = crate::eq3::Open::default();
                self.quant_over(env, st, exists, bounds, body, e, &mut open)
            }),
            result => result,
        }
    }

    /// [`Self::eval_quant`]. After a failure `open` holds the open bindings
    /// before it.
    #[allow(
        clippy::too_many_arguments,
        reason = "a quantifier node's parts with the evaluation context"
    )]
    fn quant_over(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        exists: bool,
        bounds: &[Bound],
        body: ExprId,
        e: ExprId,
        open: &mut crate::eq3::Open,
    ) -> Result<Ev> {
        if bounds.iter().any(|b| b.domain.is_none()) {
            // OPCODE_ue / OPCODE_uf
            let (q, form) = if exists {
                ("\\E", "\\E x \\in S: P(x)")
            } else {
                ("\\A", "\\A x \\in S: P(x)")
            };
            return Err(EvalError::general(format!(
                "TLC attempted to evaluate an unbounded {q}.\nMake sure that the expression is of form {form}.\n{}",
                self.loc(e)
            )));
        }
        if let Some(result) = self
            .concrete_table_guard(env, st, exists, bounds, body, e)
            .map_err(EvalError::of_part)?
        {
            return Ok(Ev::V(Value::Bool(result)));
        }
        if let Some(result) = self
            .table_quantifier(env, st, exists, bounds, body)
            .map_err(EvalError::of_part)?
        {
            return Ok(Ev::V(Value::Bool(result)));
        }
        // OPCODE_be / OPCODE_bf
        let mut result = !exists;
        // In the default profile a body that depends on an equality TLA+
        // leaves open is U, and the quantifier is the strong-Kleene OR or
        // AND over its bindings (ADR 0172): a later determining binding
        // decides it, otherwise the first open one's error stands.
        let kleene = self.opts.comparisons == Comparisons::Tla;
        // A sampled trace's witnesses can prove a `\E` over an infinite
        // domain true (D-040); they never make it false.
        let witnesses = if exists {
            self.existential_witnesses()
        } else {
            None
        };
        let unproved = self.for_each_hinted_context(
            env,
            st,
            bounds,
            e,
            witnesses.as_deref(),
            true,
            &mut |core, env| {
                let b = match core.eval_bool(env, st, body, |c, _| EvalError::not_boolean(c.loc(e)))
                {
                    Err(error) if kleene && crate::eq3::is_open(&error) => {
                        open.note(error);
                        return Ok(true);
                    }
                    other => other?,
                };
                if b == exists {
                    result = exists;
                    return Ok(false);
                }
                Ok(true)
            },
        );
        let unproved = unproved.map_err(EvalError::of_part)?;
        if let Some(error) = unproved
            && result != exists
        {
            return Err(error.of_part());
        }
        if let Some(error) = std::mem::take(open).error()
            && result != exists
        {
            return Err(error);
        }
        Ok(Ev::V(Value::Bool(result)))
    }

    fn eval_choose(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        bounds: &[Bound],
        body: ExprId,
        e: ExprId,
    ) -> Result<Ev> {
        let Some(b) = bounds.first() else {
            return Err(EvalError::bug("CHOOSE without a bound"));
        };
        let Some(dom) = b.domain else {
            if self.opts.comparisons == Comparisons::Tla
                && let Some(equation) = self.ir.prefix_equation(bounds, body)
            {
                return self.eval_prefix_equation(env, st, equation);
            }
            // OPCODE_uc
            return Err(EvalError::general(format!(
                "TLC attempted to evaluate an unbounded CHOOSE.\nMake sure that the expression is of form CHOOSE x \\in S: P(x).\n{}",
                self.loc(e)
            )));
        };
        // OPCODE_bc: the set is normalized and walked in the run's value order.
        let set = self.eval_v(env, st, dom)?;
        let Value::Set(s) = &set else {
            return Err(self.choose_not_enumerable(e));
        };
        if !is_enumerable(&set) {
            return Err(self.choose_not_enumerable(e));
        }
        self.enum_guard(s)?;
        let slots: Vec<usize> = b.vars.iter().map(|s| s.index()).collect();
        let mut satisfies = |x: &Value| -> Result<bool> {
            self.loop_work()?;
            if b.tuple {
                let ok = matches!(x, Value::Fcn(f) if f.as_tuple().is_some_and(|t| t.len() == slots.len()));
                if !ok {
                    return Err(EvalError::general(format!(
                        "Attempted to compute the value of an expression of form\nCHOOSE <<x1, ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\n{}",
                        self.loc(e)
                    )));
                }
            }
            self.bind_one(env, &slots, b.tuple, x, e)?;
            self.eval_bool(env, st, body, |c, _| EvalError::not_boolean(c.loc(e)))
        };
        if crate::eq3::reading_active() && crate::eq3::identified_inside(&set) {
            // The canonical order of the elements depends on which
            // representative stands for an identified value: the choice is
            // determined only when exactly one element satisfies the body.
            let mut found = None;
            for x in s.elements(self.ctx)?.iter() {
                if satisfies(x)? {
                    if found.is_some() {
                        return Err(crate::eq3::undecided(
                            "a CHOOSE among several values whose order an assumed identification changes",
                        ));
                    }
                    found = Some(x.clone());
                }
            }
            return found.map(Ev::V).ok_or_else(|| {
                EvalError::general(format!(
                    "Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.\n{}",
                    self.loc(e)
                ))
            });
        }
        if let Some(base) = self.wide_integer_subset_base(s)? {
            let empty = Value::empty_set(self.ctx);
            if satisfies(&empty)? {
                return Ok(Ev::V(empty));
            }
            for element in base {
                let singleton = Value::set(vec![element], self.ctx)?;
                if satisfies(&singleton)? {
                    return Ok(Ev::V(singleton));
                }
            }
            return Err(EvalError::unsupported(
                "CHOOSE over a wide powerset needs candidates beyond the empty set and singletons",
            ));
        }
        let cursor = self.choose_stream(s)?;
        let elems = if cursor.is_some() {
            Arc::from([])
        } else {
            s.elements(self.ctx)?
        };
        let walk = cursor.into_iter().flatten().chain(elems.iter().cloned());
        if let Some(first) = self.first_in_order(s, walk, satisfies)? {
            return Ok(Ev::V(first));
        }
        Err(EvalError::general(format!(
            "Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.\n{}",
            self.loc(e)
        )))
    }

    /// The first of `elems`, the sorted elements of `set`, that `satisfies`.
    /// Where the set's order compares two kinds, the elements that satisfy it
    /// must have an order that does not.
    fn first_in_order(
        &self,
        set: &Set,
        elems: impl Iterator<Item = Value>,
        mut satisfies: impl FnMut(&Value) -> Result<bool>,
    ) -> Result<Option<Value>> {
        use dive_value::sortable::SortOrder;
        let mut found: Vec<Value> = Vec::new();
        for x in elems {
            if !satisfies(&x)? {
                continue;
            }
            match found.last() {
                None if self.opts.comparisons != Comparisons::Tla
                    || crate::mixed::of_set(set, self.ctx)? == SortOrder::Exists =>
                {
                    return Ok(Some(x));
                }
                None => found.push(x),
                Some(last) => {
                    let pair = [last.clone(), x];
                    if crate::mixed::of_elements(&pair, self.ctx)? == SortOrder::Missing {
                        return Err(crate::mixed::no_order());
                    }
                    let [_, x] = pair;
                    found.push(x);
                }
            }
        }
        crate::mixed::require(crate::mixed::of_elements(&found, self.ctx)?)?;
        Ok(found.into_iter().next())
    }

    /// In normalized powerset order the elements after the empty set are
    /// singletons in the base's order. Stream that base directly so an
    /// independent replay can establish the same witness on a large interval.
    fn wide_integer_subset_base(&self, set: &Set) -> Result<Option<dive_value::SetElementStream>> {
        if set.kind() != dive_value::SetKind::Subset
            || set.order() != self.ctx.order
            || set.has_cached_elements()
        {
            return Ok(None);
        }
        let components = set.components();
        let [(None, Value::Set(base))] = components.as_slice() else {
            return Ok(None);
        };
        if base.order() != self.ctx.order {
            return Ok(None);
        }
        let eligible = base.as_interval().is_some()
            || base.stored_elements().is_some_and(|values| {
                values.len() > 24 && values.iter().all(|item| matches!(item, Value::Int(_)))
            });
        if !eligible || base.size(self.ctx)? <= 24 {
            return Ok(None);
        }
        base.concrete_element_stream(self.ctx).map_err(Into::into)
    }

    /// Avoid retaining the entire function space when its component order is proven.
    fn choose_stream(&self, set: &Set) -> Result<Option<dive_value::SetElementStream>> {
        if set.order() != self.ctx.order || set.has_cached_elements() {
            return Ok(None);
        }
        let Some((Value::Set(domain), Value::Set(range))) = set.as_fcn_set() else {
            return Ok(None);
        };
        for component in [domain, range] {
            if component.kind() != dive_value::SetKind::Enum || component.order() != self.ctx.order
            {
                return Ok(None);
            }
            let Some(values) = component.stored_elements() else {
                return Ok(None);
            };
            if values.is_empty()
                || !values.iter().all(|value| {
                    matches!(
                        value,
                        Value::Bool(_)
                            | Value::Int(_)
                            | Value::BigInt(_)
                            | Value::Str(_)
                            | Value::Model(_)
                    )
                })
                || !Value::elements_comparable(values)
            {
                return Ok(None);
            }
        }
        admit_bulk_set(set, self.ctx)?;
        set.concrete_element_stream(self.ctx).map_err(Into::into)
    }

    fn choose_not_enumerable(&self, e: ExprId) -> EvalError {
        EvalError::general(format!(
            "Attempted to compute the value of an expression of\nform CHOOSE x \\in S: P, but S was not enumerable.\n{}",
            self.loc(e)
        ))
    }

    pub(crate) fn filtered_set(&self, values: Vec<Value>) -> Result<Value> {
        Ok(if self.opts.comparisons == Comparisons::Tla {
            Value::set_canonical(values, self.ctx)?
        } else {
            Value::set(values, self.ctx)?
        })
    }

    fn eval_prefix_equation(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        equation: PrefixEquation<'_>,
    ) -> Result<Ev> {
        let domain = equation
            .index
            .domain
            .ok_or_else(|| EvalError::bug("prefix function without a domain"))?;
        let [index] = equation.index.vars.as_ref() else {
            return Err(EvalError::bug("prefix function without an index"));
        };
        if !self.redirects.is_empty()
            || !self.std_redirects.is_empty()
            || self
                .consts
                .iter()
                .flatten()
                .any(|value| matches!(value, ConstBinding::Def(_)))
            || [domain, equation.entry].into_iter().any(|expr| {
                self.ir.node(expr).effects.intersects(
                    Effects::IMPURE
                        .union(Effects::USES_ENABLED)
                        .union(Effects::TEMPORAL),
                )
            })
        {
            return Err(EvalError::unsupported(
                "finite function equation with effects or configured operators",
            ));
        }
        let value = self.eval_v(env, st, domain)?;
        let Value::Set(set) = &value else {
            return Err(EvalError::unsupported(
                "finite function equation requires a set domain",
            ));
        };
        if !is_enumerable(&value) {
            return Err(EvalError::unsupported(
                "finite function equation requires an enumerable domain",
            ));
        }
        let keys = self.explore(set)?;
        if keys.iter().any(|key| !matches!(key, Value::Int(value) if (-(1_i64 << 60)..(1_i64 << 60)).contains(value)))
            || keys.windows(2).any(|pair| pair[0].cmp_with(&pair[1], self.ctx.order).is_ge())
        {
            return Err(EvalError::unsupported("finite function equation requires an ordered small-integer domain"));
        }
        let mut entries: Vec<(Value, Value)> = Vec::with_capacity(keys.len());
        let mut scoped = env.clone();
        for key in keys.iter() {
            self.loop_work()?;
            let prefix = Value::fcn(entries.last().cloned().into_iter().collect(), self.ctx)?;
            scoped.bind(equation.function.index(), Sv::Val(prefix));
            scoped.bind(index.index(), Sv::Val(key.clone()));
            let entry = self.eval_embed(&mut scoped, st, equation.entry)?;
            entries.push((key.clone(), entry));
        }
        Ok(Ev::V(Value::fcn(entries, self.ctx)?))
    }

    fn eval_filter(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        bound: &Bound,
        pred: ExprId,
        e: ExprId,
    ) -> Result<Ev> {
        // OPCODE_sso
        let Some(dom) = bound.domain else {
            return Err(EvalError::bug("set filter without a domain"));
        };
        let mut in_val = self.eval_v(env, st, dom)?;
        // A reading decides which of the written elements are one.
        if crate::eq3::reading_active()
            && let Value::Set(s) = &in_val
            && crate::tla_cmp::is_unbuilt(&in_val)
        {
            in_val = crate::tla_cmp::built(s, self.ctx)?;
        }
        let slots: Vec<usize> = bound.vars.iter().map(|s| s.index()).collect();
        if let Value::Set(s) = &in_val
            && let Some(elems) = crate::tla_cmp::unbuilt_elements(s)
        {
            // An unbuilt domain (ADR 0172 rule 1) is filtered as written, as
            // Core filters it. Where a predicate is open the filter stays
            // lazy: membership asks the domain and the predicate. A later
            // element whose predicate fails still stops the evaluation.
            let elems = elems.to_vec();
            let mut out = Vec::new();
            let mut open = false;
            for x in &elems {
                self.loop_work()?;
                self.bind_one(env, &slots, bound.tuple, x, e)?;
                match self.eval_bool(env, st, pred, |c, v| {
                    EvalError::general(format!(
                        "Attempted to evaluate an expression of form {{x \\in S : P(x)}} when P was {}.\n{}",
                        v,
                        c.loc(pred)
                    ))
                }) {
                    Ok(true) => out.push(x.clone()),
                    Ok(false) => {}
                    Err(error) if crate::eq3::is_open(&error) => {
                        open = true;
                    }
                    Err(error) => return Err(error),
                }
            }
            if !open {
                return Ok(Ev::V(crate::tla_cmp::literal_set(self, out)?));
            }
        } else if is_reducible(&in_val) {
            let Value::Set(s) = &in_val else {
                return Err(EvalError::bug("reducible non-set"));
            };
            let mut out = Vec::new();
            let mut room = dive_value::SetRoom::default();
            let mut open = false;
            let mut test = |x: &Value| -> Result<()> {
                self.loop_work()?;
                if bound.tuple && !matches!(x, Value::Fcn(f) if f.as_tuple().is_some()) {
                    return Err(EvalError::unsupported(format!(
                        "a set filter with a tuple pattern over a set containing the non-tuple {}",
                        self.ppr(x)
                    )));
                }
                self.bind_one(env, &slots, bound.tuple, x, e)?;
                let keep = self.eval_bool(env, st, pred, |c, v| {
                    EvalError::general(format!(
                        "Attempted to evaluate an expression of form {{x \\in S : P(x)}} when P was {}.\n{}",
                        v,
                        c.loc(pred)
                    ))
                });
                match keep {
                    Ok(true) => room.push(&mut out, x.clone())?,
                    Ok(false) => {}
                    // As for an unbuilt domain.
                    Err(error)
                        if self.opts.comparisons == Comparisons::Tla
                            && crate::eq3::is_open(&error) =>
                    {
                        open = true;
                    }
                    Err(error) => return Err(error),
                }
                Ok(())
            };
            self.each_explored(s, &mut test)?;
            // `new SetEnumValue(vals, inVal.isNormalized())`: enumerating a set
            // enumeration normalizes it, so the result is normalized.
            if !open {
                dive_value::SetRoom::finish(&out)?;
                return Ok(Ev::V(self.filtered_set(out)?));
            }
        } else if self.opts.comparisons == Comparisons::Tla {
            let checked = crate::filter_check::Checked {
                bound,
                set: &in_val,
                pred,
                node: e,
            };
            self.check_filter(env, st, &checked)?;
        }
        let f = Filter {
            core: self.clone(),
            node: e,
            slots,
            tuple: bound.tuple,
            in_val,
            pred,
            env: env.clone(),
            st: st.clone(),
        };
        Ok(Ev::V(Value::deferred(Arc::new(f), self.ctx)))
    }

    /// `SetPredValue.member`. A value for which the condition is FALSE is not in
    /// the filter, also where TLA+ leaves open whether it is in the domain, or
    /// where a typed model value there cannot be compared with it. Core
    /// answers the same.
    pub(crate) fn filter_member(self: &Arc<Self>, f: &Filter, elem: &Value) -> Result<bool> {
        match self.member(elem, &f.in_val) {
            Ok(true) => self.filter_holds(f, elem),
            Err(error)
                if self.opts.comparisons == Comparisons::Tla
                    && (crate::eq3::is_open(&error) || crate::eq3::is_typed(&error)) =>
            {
                match self.filter_holds(f, elem) {
                    Ok(false) => Ok(false),
                    Err(stop) if stop.interruption().is_some() => Err(stop),
                    _ => Err(error),
                }
            }
            absent => absent,
        }
    }

    /// The condition of `f` on `elem`, an element of its domain.
    fn filter_holds(self: &Arc<Self>, f: &Filter, elem: &Value) -> Result<bool> {
        let listed = self.listed_equal(elem, &f.in_val)?;
        let elem = listed.as_ref().unwrap_or(elem);
        let mut env = f.env.clone();
        if f.tuple {
            match elem {
                Value::Fcn(t) if t.as_tuple().is_some_and(|t| t.len() == f.slots.len()) => {
                    self.bind_one(&mut env, &f.slots, true, elem, f.node)?;
                }
                _ => {
                    return Err(EvalError::general(format!(
                        "Attempted to check if the value:\n{}\nis an element of a set of {}-tuples.",
                        self.ppr(elem),
                        f.slots.len()
                    )));
                }
            }
        } else {
            self.bind_one(&mut env, &f.slots, false, elem, f.node)?;
        }
        match self.eval(&mut env, &f.st, f.pred) {
            Ok(Ev::V(Value::Bool(b))) => Ok(b),
            Ok(_) => Err(EvalError::general(format!(
                "The evaluation of predicate {} yielded non-Boolean value.",
                self.loc(f.pred)
            ))),
            Err(e) if e.is_eval() && e.is_eval_exception() => Err(e.in_membership()),
            Err(e) => Err(e),
        }
    }

    /// The element of `domain` that the assumed reading makes equal to `elem`,
    /// when `elem` is not one as written: `"a"` is in `{1}` only as 1, and a
    /// condition on it is one on 1.
    fn listed_equal(self: &Arc<Self>, elem: &Value, domain: &Value) -> Result<Option<Value>> {
        let Value::Set(s) = domain else {
            return Ok(None);
        };
        let equal = crate::eq3::reading_equals(elem);
        if equal.is_empty() || !is_enumerable(domain) || has_infinite_part(domain) {
            return Ok(None);
        }
        let listed = match self.explore_unsized(s) {
            Err(error) if error.interruption().is_some() => return Err(error),
            Err(_) => return Ok(None),
            Ok(listed) => listed,
        };
        let holds = |x: &Value| listed.iter().any(|y| y.cmp_with(x, self.ctx.order).is_eq());
        Ok(if holds(elem) {
            None
        } else {
            equal.into_iter().find(holds)
        })
    }

    /// `SetPredValue.Enumerator`.
    pub(crate) fn filter_elements(self: &Arc<Self>, f: &Filter) -> Result<Vec<Value>> {
        let Value::Set(s) = &f.in_val else {
            return Err(self.filter_not_enumerable(f));
        };
        if !is_enumerable(&f.in_val) {
            return Err(self.filter_not_enumerable(f));
        }
        if let Some(domain) = self.large_domain(s)? {
            let visited = self.visited(s);
            let mut env = f.env.clone();
            let mut room = dive_value::SetRoom::default();
            let mut out = Vec::new();
            for x in domain {
                match self.filter_keeps(f, &mut env, &x) {
                    Ok(true) => room.push(&mut out, x)?,
                    Ok(false) => {}
                    // The core may answer without this element.
                    Err(e) if visited && out.len() > SHOWN && e.is_eval() => {
                        return Err(e.past_set_limit());
                    }
                    Err(e) => return Err(e),
                }
            }
            dive_value::SetRoom::finish(&out)?;
            return Ok(out);
        }
        let elems = self.explore_unsized(s)?;
        self.filter_elements_of(f, &elems)
    }

    /// Gives `test` the elements of a set that [`Self::explore`] lists, until
    /// one fails.
    fn each_explored(
        &self,
        s: &dive_value::Set,
        test: &mut dyn FnMut(&Value) -> Result<()>,
    ) -> Result<()> {
        match self.large_interval(s)? {
            Some(mut numbers) => numbers.try_for_each(|x| test(&x)),
            None => self.explore(s)?.iter().try_for_each(test),
        }
    }

    /// The numbers of an interval one at a time, when listing them first would
    /// cost more than a filter whose predicate fails on one of the first.
    /// `None` leaves a larger one, whose list may not fit, to
    /// [`Self::explore`].
    fn large_interval(&self, s: &dive_value::Set) -> Result<Option<dive_value::SetElementStream>> {
        const LARGE: u64 = 1 << 20;
        const LISTED: u64 = 1 << 26;
        let large = |n| (LARGE..=LISTED).contains(&n);
        if s.as_interval().is_none()
            || s.has_cached_elements()
            || !s.size(self.ctx).is_ok_and(large)
        {
            return Ok(None);
        }
        Ok(s.concrete_element_stream(self.ctx)?)
    }

    /// The elements of a filter's domain one at a time, in exploration
    /// order, when the domain is large enough that listing it first would
    /// cost more than the filter. `None` leaves the domain, and every error
    /// about it, to [`Self::explore_unsized`].
    fn large_domain(&self, s: &dive_value::Set) -> Result<Option<dive_value::SetElementStream>> {
        const LARGE: u64 = 1 << 20;
        if s.as_deferred().is_some()
            || self.opts.explore_order() != s.order()
            || self.enum_guard(s).is_err()
            || !s
                .size(self.ctx)
                .is_ok_and(|n| n > LARGE && n <= dive_value::MAX_ENUMERATION)
        {
            return Ok(None);
        }
        Ok(s.concrete_element_stream(self.ctx)?)
    }

    /// Whether a filter of `s` is visited instead of built, as in the core
    /// (`Machine::filtered_size` in `dive-core`): both must find the same
    /// errors of its predicate.
    fn visited(&self, s: &dive_value::Set) -> bool {
        const LISTED: u64 = 1 << 24;
        const NUMBERS: u64 = 1 << 28;
        if let Some(f) = deferred_as::<Filter>(s) {
            return !s.has_cached_elements()
                && matches!(&f.in_val, Value::Set(domain) if self.visited(domain));
        }
        let most = if s.as_interval().is_some() {
            NUMBERS
        } else {
            LISTED
        };
        s.as_deferred().is_none()
            && self.opts.explore_order() == s.order()
            && self.enum_guard(s).is_ok()
            && s.enumeration_bound(self.ctx).is_some_and(|n| n > most)
    }

    /// Whether `test` holds for every element of the filter `s` of a
    /// [`Self::visited`] set. A failed test does not end the visit before
    /// [`SHOWN`] elements are kept: TLC evaluates the predicate on all of
    /// them. `None` when the domain is too large to go through.
    fn visit_filter(
        &self,
        s: &dive_value::Set,
        test: &mut dyn FnMut(&Value) -> Result<bool>,
    ) -> Result<Option<bool>> {
        if let Some(f) = deferred_as::<Filter>(s) {
            let Value::Set(domain) = &f.in_val else {
                return Ok(None);
            };
            let mut env = f.env.clone();
            let (mut all, mut kept) = (true, 0);
            let visited = self.visit_filter(domain, &mut |x| {
                if f.core.filter_keeps(f, &mut env, x)? {
                    kept += 1;
                    all = all && test(x)?;
                }
                Ok(all || kept <= SHOWN)
            })?;
            return Ok(visited.map(|_| all));
        }
        let Some(elements) = s.concrete_element_stream(self.ctx)? else {
            return Ok(None);
        };
        let size = s.enumeration_bound(self.ctx).unwrap_or(u64::MAX);
        let most = if size <= dive_value::MAX_ENUMERATION {
            u64::MAX
        } else {
            // Values this large are compared by how they are written.
            if CORE_SEARCHED.take() == Some(Value::Set(s.clone())) {
                return Ok(None);
            }
            self.opts.search_limit
        };
        for (i, x) in (0_u64..).zip(elements) {
            if i == most {
                return Ok(None);
            }
            if !test(&x)? {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// `a = b` when one is a filter of a [`Self::visited`] set and the other
    /// lists its elements. `None` for other values.
    fn equals_visited(&self, a: &Value, b: &Value) -> Result<Option<bool>> {
        let large = |v: &Value| match v {
            Value::Set(s) if s.as_deferred().is_some() && self.visited(s) => Some(s.clone()),
            _ => None,
        };
        let (filter, other) = match (large(a), large(b)) {
            (Some(filter), None) => (filter, b),
            (None, Some(filter)) => (filter, a),
            _ => return Ok(None),
        };
        let Value::Set(listed) = other else {
            return Ok(None);
        };
        if !matches!(
            listed.kind(),
            dive_value::SetKind::Enum | dive_value::SetKind::Raw
        ) {
            return Ok(None);
        }
        let size = listed.elements(self.ctx)?.len();
        let (mut found, mut open) = (0, false);
        let all = self.visit_filter(&filter, &mut |x| {
            if found == size {
                return Ok(false);
            }
            found += 1;
            match self.member(x, other) {
                Err(e) if crate::eq3::is_open(&e) => {
                    open = true;
                    Ok(false)
                }
                held => held,
            }
        })?;
        Ok(all.filter(|_| !open).map(|all| all && found == size))
    }

    /// The elements of `elems` the filter keeps, in order.
    pub(crate) fn filter_elements_of(
        self: &Arc<Self>,
        f: &Filter,
        elems: &[Value],
    ) -> Result<Vec<Value>> {
        if !is_enumerable(&f.in_val) {
            return Err(self.filter_not_enumerable(f));
        }
        let mut env = f.env.clone();
        let mut room = dive_value::SetRoom::default();
        let mut out = Vec::new();
        for x in elems {
            if self.filter_keeps(f, &mut env, x)? {
                room.push(&mut out, x.clone())?;
            }
        }
        dive_value::SetRoom::finish(&out)?;
        Ok(out)
    }

    /// The original per-element `SetPredValue` binding/evaluation boundary.
    pub(crate) fn filter_keeps(
        self: &Arc<Self>,
        f: &Filter,
        env: &mut Env,
        x: &Value,
    ) -> Result<bool> {
        self.loop_work()?;
        if f.tuple {
            match x {
                Value::Fcn(t) if t.as_tuple().is_some_and(|t| t.len() == f.slots.len()) => {
                    self.bind_one(env, &f.slots, true, x, f.node)?;
                }
                _ => {
                    return Err(EvalError::general(format!(
                        "Attempted to check if the value:\n{}\nis an element of a set of {}-tuples.",
                        self.ppr(x),
                        f.slots.len()
                    )));
                }
            }
        } else {
            self.bind_one(env, &f.slots, false, x, f.node)?;
        }
        match self.eval(env, &f.st, f.pred)? {
            Ev::V(Value::Bool(value)) => Ok(value),
            _ => Err(EvalError::general(format!(
                "The evaluation of predicate {} yielded non-Boolean value.",
                self.loc(f.pred)
            ))),
        }
    }

    fn filter_not_enumerable(&self, f: &Filter) -> EvalError {
        EvalError::unenumerable(format!(
            "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
            self.ppr(&f.in_val)
        ))
    }

    fn eval_fcn_cons(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        bounds: &[Bound],
        body: ExprId,
        rec_slot: Option<usize>,
        e: ExprId,
    ) -> Result<Ev> {
        // OPCODE_fc / OPCODE_nrfs / OPCODE_rfs
        let mut vals = Vec::with_capacity(bounds.len());
        let mut reducible = true;
        for b in bounds {
            let Some(dom) = b.domain else {
                return Err(EvalError::bug("function constructor without a domain"));
            };
            let d = self.eval_v(env, st, dom)?;
            reducible &= is_reducible(&d);
            vals.push(BoundVal {
                slots: b.vars.iter().map(|s| s.index()).collect(),
                tuple: b.tuple,
                domain: d,
            });
        }
        let mut control = st.control;
        if rec_slot.is_some() {
            control |= control::KEEP_LAZY;
            reducible = false;
        }
        let f = Arc::new(LazyFcn {
            core: self.clone(),
            node: e,
            source: st.is(control::DIAGNOSTIC).then_some(e),
            bounds: vals,
            body,
            env: env.clone(),
            st: st.clone().with_control(control),
            rec_slot,
            defined: None,
            excepts: Vec::new(),
            materialized: crate::lazy::Materialized::default(),
            applied: crate::lazy::Applied::default(),
        });
        if reducible && !st.is(control::KEEP_LAZY) {
            return self.materialize(&f).map(Ev::V);
        }
        Ok(Ev::F(f))
    }

    // -----------------------------------------------------------------------------
    // Functions and records
    // -----------------------------------------------------------------------------

    /// `FcnLambdaValue.apply`.
    #[allow(
        clippy::too_many_lines,
        reason = "one port of FcnLambdaValue.apply, kept together for comparison"
    )]
    pub(crate) fn apply_lazy(
        self: &Arc<Self>,
        f: &Arc<LazyFcn>,
        arg: &Value,
        control: u8,
    ) -> Result<Ev> {
        if let Some(v) = f.materialized.get(self.expression_cache()) {
            let Value::Fcn(fv) = &v else {
                return Err(EvalError::bug(
                    "materialized lazy function is not a function",
                ));
            };
            return self.apply_fcn(fv, arg).map(Ev::V);
        }
        // The pending EXCEPTs, latest first.
        let mut rest: Vec<Except> = Vec::new();
        let mut result: Option<Ev> = None;
        for ex in f.excepts.iter().rev() {
            if self.equals(ex.current(), arg)? {
                if ex.is_last() {
                    result = Some(ex.value.clone());
                    break;
                }
                rest.push(ex.advanced());
            }
        }
        let domain = self.expression_cache();
        let kept = if result.is_none() {
            f.applied.kept(f, arg)
        } else {
            None
        };
        if let Some(kept) = kept {
            result = kept.get(domain, arg, control);
        }
        let res = if let Some(r) = result {
            r
        } else {
            self.application_stop()?;
            if f.rec_slot.is_some() {
                self.loop_work()?;
            }
            {
                let mut env = f.body_env();
                if f.arity() == 1 {
                    let b = &f.bounds[0];
                    if !self.member(arg, &b.domain)? {
                        return Err(EvalError::general(format!(
                            "In applying the function\n{},\nthe first argument is:\n{}\nwhich is not in its domain.\n",
                            self.lazy_string(f),
                            self.ppr(arg)
                        )));
                    }
                    if b.tuple {
                        match arg {
                            Value::Fcn(t) if t.as_tuple().is_some() => {
                                let n = t.as_tuple().map_or(0, <[Value]>::len);
                                if n != b.slots.len() {
                                    return Err(EvalError::unsupported(
                                        "applying a function with a tuple parameter to a tuple of the wrong length",
                                    ));
                                }
                                self.bind_one(&mut env, &b.slots, true, arg, f.node)?;
                            }
                            _ => {
                                return Err(EvalError::general(format!(
                                    "In applying the function\n{},\nthe first argument is:\n{}\nwhich does not match its formal parameter.\n",
                                    self.lazy_string(f),
                                    self.ppr(arg)
                                )));
                            }
                        }
                    } else {
                        env.bind(b.slots[0], Sv::Val(arg.clone()));
                    }
                } else {
                    let Some(elems) = (match arg {
                        Value::Fcn(t) => t.as_tuple(),
                        _ => None,
                    }) else {
                        return Err(EvalError::general(format!(
                            "In applying the function\n{},\nthe argument list is:\n{}\nwhich does not match its formal parameter.\n",
                            self.lazy_string(f),
                            self.ppr(arg)
                        )));
                    };
                    if elems.len() != f.arity() {
                        return Err(EvalError::unsupported(
                            "applying a function to an argument tuple of the wrong length",
                        ));
                    }
                    let mut k = 0;
                    for b in &f.bounds {
                        if b.tuple {
                            if !self.member(&elems[k], &b.domain)? {
                                return Err(EvalError::general(format!(
                                    "In applying the function\n{},\nthe argument number {} is:\n{}\nwhich is not in its domain.\n",
                                    self.lazy_string(f),
                                    k + 1,
                                    self.ppr(&elems[k])
                                )));
                            }
                            self.bind_one(&mut env, &b.slots, true, &elems[k], f.node)?;
                            k += 1;
                        } else {
                            for &s in &b.slots {
                                if !self.member(&elems[k], &b.domain)? {
                                    return Err(EvalError::unsupported(
                                        "applying a multi-argument lazy function outside its domain (TLC's message prints the domain)",
                                    ));
                                }
                                env.bind(s, Sv::Val(elems[k].clone()));
                                k += 1;
                            }
                        }
                    }
                }
                let st = f.st.with_control(control);
                let _g = self.enter(f.node)?;
                let element = self.eval(&mut env, &st, f.body)?;
                if let Some(kept) = kept {
                    kept.set(domain, arg, control, &element);
                }
                element
            }
        };
        if rest.is_empty() {
            return Ok(res);
        }
        // `res.takeExcept(excepts2)`, oldest first.
        rest.reverse();
        let mut v = res;
        for ex in rest {
            v = self.take_except_ev(v, &ex.path[ex.idx..], ex.value.clone())?;
        }
        Ok(v)
    }

    /// TLC's string for a lambda in messages (`FcnLambdaValue.toString` with
    /// `TLCGlobals.expand`): its computed value if that succeeds.
    fn lazy_string(self: &Arc<Self>, f: &Arc<LazyFcn>) -> String {
        if let Ok(v) = self.materialize(f) {
            self.ppr(&v)
        } else {
            {
                // `FcnLambdaValue.toString` when `toFcnRcd` fails:
                // `[x \in S |-> <expression loc>]` (`FcnParams.toString`).
                let def = self.ir.def(f.env.frame.def);
                let name = |slot: usize| def.frame.get(slot).map_or("?", |s| s.name.as_str());
                let params: Vec<String> = f
                    .bounds
                    .iter()
                    .map(|b| {
                        let ids = if b.tuple {
                            format!(
                                "<<{}>>",
                                b.slots
                                    .iter()
                                    .map(|&s| name(s))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            )
                        } else {
                            b.slots.first().map_or("?", |&s| name(s)).to_owned()
                        };
                        format!(
                            "{ids} \\in {}",
                            dive_value::print::to_tlc_string_lenient(&b.domain, self.ctx)
                        )
                    })
                    .collect();
                format!(
                    "[{} |-> <expression {}>]",
                    params.join(", "),
                    self.loc(f.body)
                )
            }
        }
    }

    /// `FunctionValue.apply` for a computed function, with TLC's errors.
    pub(crate) fn apply_fcn(&self, f: &dive_value::Fcn, arg: &Value) -> Result<Value> {
        if crate::eq3::reading_active()
            && f.apply(arg).is_none()
            && let Some(key) = crate::eq3::reading_key(f, arg, self.ctx)?
            && let Some(v) = f.apply(&key)
        {
            return Ok(v.clone());
        }
        let fv = Value::Fcn(f.clone());
        if let Some(t) = f.as_tuple() {
            if f.is_tuple_literal() {
                // TupleValue.apply
                let Value::Int(i) = arg else {
                    return Err(EvalError::general(format!(
                        "Attempted to access tuple at a non integral index: {}",
                        self.ppr(arg)
                    )));
                };
                return usize::try_from(*i)
                    .ok()
                    .filter(|&i| i >= 1 && i <= t.len())
                    .map(|i| t[i - 1].clone())
                    .ok_or_else(|| {
                        EvalError::general(format!(
                            "Attempted to access index {i} of tuple\n{}\nwhich is out of bounds.",
                            self.ppr(&fv)
                        ))
                    });
            }
            // FcnRcdValue with an interval domain.
            let Value::Int(i) = arg else {
                return Err(EvalError::general(format!(
                    "Attempted to apply function with integer domain to the non-integer argument {}",
                    self.ppr(arg)
                )));
            };
            return usize::try_from(*i)
                .ok()
                .filter(|&i| i >= 1 && i <= t.len())
                .map(|i| t[i - 1].clone())
                .ok_or_else(|| self.not_in_domain(&fv, arg));
        }
        if f.is_record_literal() && !self.open_field(arg) {
            // RecordValue.apply
            let Value::Str(name) = arg else {
                return Err(EvalError::general(format!(
                    "Attempted to access record by a non-string argument: {}",
                    self.ppr(arg)
                )));
            };
            return f.apply(arg).cloned().ok_or_else(|| {
                EvalError::general(format!(
                    "Attempted to access nonexistent field '{}' of record\n{}",
                    name.as_str(),
                    self.ppr(&fv)
                ))
            });
        }
        // FcnRcdValue.select: a linear search with TLC's equality.
        match self.fcn_select(f, arg)? {
            Some(v) => Ok(v),
            None => Err(self.not_in_domain(&fv, arg)),
        }
    }

    /// `FcnRcdValue.select` (array domain): `None` when `arg` is not in the
    /// domain; TLC's equality errors for incomparable arguments.
    fn fcn_select(&self, f: &dive_value::Fcn, arg: &Value) -> Result<Option<Value>> {
        match self.fcn_select_checked(f, arg) {
            // A key equal to `arg` decides where every two keys certainly
            // differ, whatever their kinds, as in Core.
            Err(error)
                if error.interruption().is_none() && self.opts.comparisons == Comparisons::Tla =>
            {
                let keys: Vec<Value> = f.iter().map(|(k, _)| k).collect();
                if let Some(v) = f.apply(arg) {
                    return if self.keys_differ(&keys)? {
                        Ok(Some(v.clone()))
                    } else {
                        Err(error)
                    };
                }
                // `arg` is no key where it certainly differs from every key.
                // Where TLA+ leaves open whether it is one, the error says
                // so, as in Core, and the value is taken in every reading.
                // For a function on consecutive integers Core keeps TLC's
                // error.
                let indexed = consecutive(&keys);
                for key in &keys {
                    match self.equals(key, arg) {
                        Ok(false) => {}
                        Err(stop)
                            if stop.interruption().is_some()
                                || (crate::eq3::is_open(&stop) && !indexed) =>
                        {
                            return Err(stop);
                        }
                        _ => return Err(error),
                    }
                }
                Ok(None)
            }
            answer => answer,
        }
    }

    /// Whether `=` decides if `arg` is a field name of a record, and not its
    /// kind as in TLC: a value that is neither a string nor a model value
    /// (D-062).
    fn open_field(&self, arg: &Value) -> bool {
        self.opts.comparisons == Comparisons::Tla && !matches!(arg, Value::Str(_) | Value::Model(_))
    }

    /// Whether every two of these keys certainly differ. The only error is a
    /// stop of the run.
    fn keys_differ(&self, keys: &[Value]) -> Result<bool> {
        match crate::eq3::check_identity(keys, self.ctx, &|| self.loop_work()) {
            Ok(kept) => Ok(kept.is_none_or(|kept| kept.len() == keys.len())),
            Err(error) if error.interruption().is_some() => Err(error),
            Err(_) => Ok(false),
        }
    }

    fn fcn_select_checked(&self, f: &dive_value::Fcn, arg: &Value) -> Result<Option<Value>> {
        // TLC compares `arg` with the domain elements with its checked
        // equality (`selectLinearSearch`), which may fail. Rust `==` is not
        // used: it may change TLC's view of nested unnormalized sets.
        if matches!(arg, Value::Bool(_) | Value::Int(_) | Value::Str(_))
            && let Some(v) = f.apply(arg)
        {
            return Ok(Some(v.clone()));
        }
        match f.checked_domain_index(arg) {
            dive_value::DomainLookup::Found(index) => {
                let Some((_, value)) = f.entry_cow(index) else {
                    return Err(EvalError::bug("function domain index has no range value"));
                };
                return Ok(Some(value.clone()));
            }
            dive_value::DomainLookup::Missing => return Ok(None),
            dive_value::DomainLookup::Unknown => {}
        }
        let checked = |domain: &Value, value: &Value| -> Result<Option<Value>> {
            match tlc::equals(domain, arg, self.ctx) {
                Ok(true) => Ok(Some(value.clone())),
                Ok(false) => Ok(None),
                Err(err) if matches!(err.kind(), dive_value::ErrorKind::Interrupted { .. }) => {
                    Err(err.into())
                }
                Err(_) if f.len() >= 32 => Err(EvalError::unsupported(
                    "applying a function of 32 or more arguments to a value TLC cannot compare with its domain (TLC's error depends on whether it has normalized the function)",
                )),
                Err(err) => Err(err.into()),
            }
        };
        if f.order() == crate::core::TLC_ORDER {
            for i in 0..f.len() {
                if let Some((domain, value)) = f.entry_cow(i)
                    && let Some(value) = checked(&domain, value)?
                {
                    return Ok(Some(value));
                }
            }
        } else if let Some(indices) = f.tlc_domain_indices() {
            for &i in indices {
                if let Some((domain, value)) = f.entry_cow(i)
                    && let Some(value) = checked(&domain, value)?
                {
                    return Ok(Some(value));
                }
            }
        } else {
            // Unknown/provider-backed domains retain the old forcing and sort
            // boundary; a cached index is not a normalization certificate.
            let mut pairs: Vec<(Value, &Value)> = f.iter().collect();
            pairs.sort_by(|a, b| a.0.cmp_with(&b.0, crate::core::TLC_ORDER));
            for (domain, value) in pairs {
                if let Some(value) = checked(&domain, value)? {
                    return Ok(Some(value));
                }
            }
        }
        Ok(None)
    }

    fn not_in_domain(&self, fv: &Value, arg: &Value) -> EvalError {
        EvalError::general(format!(
            "Attempted to apply function:\n{}\nto argument {}, which is not in the domain of the function.",
            self.ppr(fv),
            self.ppr(arg)
        ))
    }

    /// `FunctionValue.select`: `None` when `arg` is not in the domain.
    fn select(self: &Arc<Self>, f: &Ev, arg: &Value) -> Result<Option<Ev>> {
        match f {
            Ev::F(lf) => self.select_lazy(lf, arg),
            Ev::V(Value::Fcn(fv)) => {
                // The entry that the assumed reading makes `arg` name, as in
                // `take_except` and `apply_fcn`.
                if crate::eq3::reading_active()
                    && fv.apply(arg).is_none()
                    && let Some(key) = crate::eq3::reading_key(fv, arg, self.ctx)?
                {
                    return Ok(fv.apply(&key).cloned().map(Ev::V));
                }
                // No key is in an empty domain, whatever its kind. TLC stops
                // where the function is a tuple or its domain an interval
                // (D-078).
                if fv.is_empty() {
                    return Ok(None);
                }
                if let Some(t) = fv.as_tuple() {
                    // A trace may update a tuple at an untyped model
                    // value. No position has that key (D-070).
                    if self.opts.comparisons == Comparisons::Tla
                        && matches!(arg, Value::Model(m) if m.mv_type().is_none())
                    {
                        return Ok(None);
                    }
                    let Value::Int(i) = arg else {
                        return Err(EvalError::general(if fv.is_tuple_literal() {
                            format!(
                                "Attempted to access tuple at a non integral index: {}",
                                self.ppr(arg)
                            )
                        } else {
                            format!(
                                "Attempted to apply function with integer domain to the non-integer argument {}",
                                self.ppr(arg)
                            )
                        }));
                    };
                    return Ok(usize::try_from(*i)
                        .ok()
                        .filter(|&i| i >= 1 && i <= t.len())
                        .map(|i| Ev::V(t[i - 1].clone())));
                }
                // TLA+ strings are tuples of characters (D-068). A tuple
                // of a different length from every field name cannot
                // select a field. This also applies to a function with
                // an explicit string domain, before TLC's checked lookup.
                if self.opts.comparisons == Comparisons::Tla
                    && let Value::Fcn(key) = arg
                    && let Some(tuple) = key.as_tuple()
                    && let Some(fields) = fv.as_record()
                    && fields
                        .iter()
                        .all(|(name, _)| name.as_str().chars().count() != tuple.len())
                {
                    return Ok(None);
                }
                if fv.is_record_literal() && !self.open_field(arg) {
                    // D-070 in both Core profiles. An untyped model value
                    // cannot name a field. Skip this update, including its RHS.
                    if matches!(arg, Value::Model(m) if m.mv_type().is_none()) {
                        return Ok(None);
                    }
                    if !matches!(arg, Value::Str(_)) {
                        return Err(EvalError::general(format!(
                            "Attempted to access record by a non-string argument: {}",
                            self.ppr(arg)
                        )));
                    }
                    return Ok(fv.apply(arg).cloned().map(Ev::V));
                }
                Ok(self.fcn_select(fv, arg)?.map(Ev::V))
            }
            Ev::V(other) => Err(EvalError::general(format!(
                "Attempted to apply EXCEPT construct to the value {}.",
                self.ppr(other)
            ))),
        }
    }

    /// `FcnLambdaValue.select`.
    pub(crate) fn select_lazy(
        self: &Arc<Self>,
        f: &Arc<LazyFcn>,
        arg: &Value,
    ) -> Result<Option<Ev>> {
        if let Some(v) = f.materialized.get(self.expression_cache()) {
            return self.select(&Ev::V(v), arg);
        }
        let mut rest: Vec<Except> = Vec::new();
        for ex in f.excepts.iter().rev() {
            if self.equals(ex.current(), arg)? {
                if ex.is_last() {
                    let mut v = ex.value.clone();
                    rest.reverse();
                    for r in rest {
                        v = self.take_except_ev(v, &r.path[r.idx..], r.value.clone())?;
                    }
                    return Ok(Some(v));
                }
                rest.push(ex.advanced());
            }
        }
        let Some(mut env) = self.entry_env(f, arg)? else {
            return Ok(None);
        };
        let _g = self.enter(f.node)?;
        let mut v = self.eval(&mut env, &f.st, f.body)?;
        rest.reverse();
        for r in rest {
            v = self.take_except_ev(v, &r.path[r.idx..], r.value.clone())?;
        }
        Ok(Some(v))
    }

    /// The environment of `f`'s body at the entry `arg`, or `None` outside
    /// the domain. A function of several arguments is applied to their tuple.
    fn entry_env(self: &Arc<Self>, f: &Arc<LazyFcn>, arg: &Value) -> Result<Option<Env>> {
        let arguments = match arg {
            _ if f.arity() == 1 => std::slice::from_ref(arg),
            Value::Fcn(t) => match t.as_tuple() {
                Some(items) if items.len() == f.arity() => items,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let mut env = f.body_env();
        let mut arguments = arguments.iter();
        for b in &f.bounds {
            let groups = if b.tuple { 1 } else { b.slots.len() };
            for (j, x) in arguments.by_ref().take(groups).enumerate() {
                if !self.member(x, &b.domain)? {
                    return Ok(None);
                }
                if b.tuple {
                    self.bind_one(&mut env, &b.slots, true, x, f.node)?;
                } else {
                    env.bind(b.slots[j], Sv::Val(x.clone()));
                }
            }
        }
        Ok(Some(env))
    }

    /// The fields `path` (innermost last) of `e`, without computing the
    /// functions its record constructors store. TLC keeps a function there as
    /// a `FcnLambdaValue`: building the record evaluates every field in order
    /// but no function body, and the selected function is applied lazily.
    /// Used once building the whole record as a value was refused, which
    /// happens only where TLC keeps functions lazy, under an application.
    fn select_uncomputed(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        e: ExprId,
        path: &[dive_value::Atom],
    ) -> Result<Ev> {
        let _g = self.enter(e)?;
        if let Some((name, rest)) = path.split_last() {
            match self.ir.expr(e) {
                Expr::Record(fields) => {
                    let names = self.field_atoms(e)?;
                    if names.contains(name) {
                        let mut selected = None;
                        for (field, atom) in fields.iter().zip(names.iter()) {
                            if atom == name {
                                selected =
                                    Some(self.select_uncomputed(env, st, field.value, rest)?);
                            } else {
                                self.construct_uncomputed(env, st, field.value)?;
                            }
                        }
                        return selected.ok_or_else(|| EvalError::bug("a record lost its field"));
                    }
                }
                Expr::Label { body, .. } | Expr::Selected(body) => {
                    return self.select_uncomputed(env, st, *body, path);
                }
                Expr::Let { defs, body } => {
                    let inner = self.bind_let_uncached(env, defs);
                    return self.select_uncomputed(&inner, st, *body, path);
                }
                Expr::Local(local) => {
                    if let Sv::Thunk(t) = self.slot(env, *local)? {
                        let env = self.captured(st, &t.env);
                        return self.select_uncomputed(&env, st, t.expr, path);
                    }
                }
                Expr::Def(d) => {
                    if let Some((inner, body)) = self.def_follow(env, *d) {
                        return self.select_uncomputed(&inner, st, body, path);
                    }
                }
                _ => {}
            }
        }
        if let Expr::RecordSelect { record, .. } = self.ir.expr(e) {
            let mut path = path.to_vec();
            path.push(self.field_atoms(e)?[0].clone());
            return self.select_uncomputed(env, st, *record, &path);
        }
        let mut value = self.eval(&mut env.clone(), st, e)?;
        for name in path.iter().rev() {
            value = self.select_field(value, name, e, st.control)?;
        }
        Ok(value)
    }

    /// Evaluates a component no one selected, as its constructor does: for
    /// its errors, leaving a function uncomputed.
    pub(crate) fn construct_uncomputed(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        e: ExprId,
    ) -> Result<()> {
        let _g = self.enter(e)?;
        match self.ir.expr(e) {
            Expr::Record(fields) => fields
                .iter()
                .try_for_each(|field| self.construct_uncomputed(env, st, field.value)),
            Expr::Tuple(items) => items
                .iter()
                .try_for_each(|&item| self.construct_uncomputed(env, st, item)),
            _ => match self.eval(&mut env.clone(), st, e)? {
                Ev::F(_) => Ok(()),
                value @ Ev::V(_) => self.embed_component(value).map(drop),
            },
        }
    }

    fn select_field(
        self: &Arc<Self>,
        r: Ev,
        name: &dive_value::Atom,
        e: ExprId,
        caller_control: u8,
    ) -> Result<Ev> {
        let sval = Value::Str(name.clone());
        match r {
            Ev::V(Value::Fcn(f)) if f.is_record_literal() => {
                f.apply(&sval).cloned().map(Ev::V).ok_or_else(|| {
                    EvalError::general(format!(
                        "Attempted to select nonexistent field {} from the record\n{}\n{}",
                        self.ppr(&sval),
                        self.ppr(&Value::Fcn(f.clone())),
                        self.loc(e)
                    ))
                })
            }
            Ev::V(Value::Fcn(f)) => {
                // `rval.toFcnRcd()`: a tuple becomes a function with an interval
                // domain.
                let f = match f.as_tuple() {
                    Some(t) if f.is_tuple_literal() => match Value::tuple_fcn(t.to_vec()) {
                        Value::Fcn(g) => g,
                        _ => f,
                    },
                    _ => f,
                };
                self.apply_fcn(&f, &sval).map(Ev::V)
            }
            // Field projection keeps its existing CLEAR convention for TLC's
            // prime/init flags. Startup availability belongs to the current
            // force, rather than the function's captured creation context.
            Ev::F(f) => self.apply_lazy(&f, &sval, caller_control & control::PRECOMPUTE),
            Ev::V(other) => Err(EvalError::general(format!(
                "Attempted to select field {} from a non-record value {}\n{}",
                self.ppr(&Value::Str(name.clone())),
                self.ppr(&other),
                self.loc(e)
            ))),
        }
    }

    fn eval_except(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        base: ExprId,
        updates: &[dive_ir::ExceptUpdate],
        _e: ExprId,
    ) -> Result<Ev> {
        // OPCODE_exc
        let mut result = self.eval(env, st, base)?;
        for u in updates {
            let mut path = Vec::with_capacity(u.path.len());
            for &p in &u.path {
                path.push(self.eval_v(env, st, p)?);
            }
            // `result.select(lhs)`
            let mut at = Some(result.clone());
            for p in &path {
                let Some(cur) = at else { break };
                at = match &cur {
                    Ev::V(Value::Fcn(_)) | Ev::F(_) => self.select(&cur, p)?,
                    Ev::V(other) => {
                        return Err(EvalError::general(format!(
                            "Attempted to apply EXCEPT construct to the value {}.",
                            self.ppr(other)
                        )));
                    }
                };
            }
            match at {
                None => {
                    self.warn(&format!(
                        "The EXCEPT was applied to non-existing fields of the value at\n{}",
                        self.loc(base)
                    ));
                }
                Some(at) => {
                    let at = self.embed(at)?;
                    let rhs = if self.opts.tlc_except_at {
                        let saved = env.dynamic.at.replace(at);
                        let rhs = self.eval(env, st, u.value);
                        env.dynamic.at = saved;
                        rhs?
                    } else if let Some(slot) = u.at_slot {
                        let mut inner = env.clone();
                        inner.bind(slot.index(), Sv::Val(at));
                        self.eval(&mut inner, st, u.value)?
                    } else {
                        self.eval(env, st, u.value)?
                    };
                    result = self.take_except_ev(result, &path, rhs)?;
                }
            }
        }
        Ok(result)
    }

    /// Prints a warning, with the text TLC prints without `-tool`.
    /// As `MP.printWarning`, only while warnings are on, and each distinct
    /// message once per run.
    pub(crate) fn warn(&self, text: &str) {
        if !self.opts.warnings {
            return;
        }
        self.print_warning(format!("Warning: {text}"));
    }

    /// `takeExcept` along a path whose every step exists.
    pub(crate) fn take_except_ev(
        self: &Arc<Self>,
        base: Ev,
        path: &[Value],
        new: Ev,
    ) -> Result<Ev> {
        if path.is_empty() {
            return Ok(new);
        }
        match base {
            Ev::F(f) => {
                if let Some(v) = f.materialized.get(self.expression_cache()) {
                    return self.take_except_ev(Ev::V(v), path, new);
                }
                Ok(Ev::F(f.with_except(Except {
                    path: path.into(),
                    idx: 0,
                    value: new,
                })))
            }
            Ev::V(v) => {
                let new = self.embed_component(new)?;
                self.take_except(&v, path, new).map(Ev::V)
            }
        }
    }

    /// `Value.takeExcept` for computed values.
    #[allow(clippy::too_many_lines, reason = "one arm per function representation")]
    pub(crate) fn take_except(&self, v: &Value, path: &[Value], new: Value) -> Result<Value> {
        let Some((first, rest)) = path.split_first() else {
            return Ok(new);
        };
        let Value::Fcn(f) = v else {
            return Err(EvalError::general(format!(
                "Attempted to apply EXCEPT construct to the value {}.",
                self.ppr(v)
            )));
        };
        if crate::eq3::reading_active()
            && f.apply(first).is_none()
            && let Some(key) = crate::eq3::reading_key(f, first, self.ctx)?
        {
            let mut path = path.to_vec();
            path[0] = key;
            return self.take_except(v, &path, new);
        }
        if let Some(t) = f.as_tuple() {
            let Some(i) = first
                .as_int()
                .and_then(|i| i.to_i64())
                .and_then(|i| usize::try_from(i).ok())
            else {
                return Ok(v.clone());
            };
            if i == 0 || i > t.len() {
                return Ok(v.clone());
            }
            let mut elems = t.to_vec();
            elems[i - 1] = self.take_except(&t[i - 1], rest, new)?;
            return Ok(if f.is_tuple_literal() {
                Value::tuple(elems)
            } else {
                Value::tuple_fcn(elems)
            });
        }
        if let Some(fields) = f.as_record() {
            let Value::Str(name) = first else {
                return Ok(v.clone());
            };
            let mut out = Vec::with_capacity(fields.len());
            let mut found = false;
            for (a, x) in fields {
                if a == name {
                    found = true;
                    out.push((a.clone(), self.take_except(x, rest, new.clone())?));
                } else {
                    out.push((a.clone(), x.clone()));
                }
            }
            if !found {
                return Ok(v.clone());
            }
            if f.is_record_literal() {
                return Ok(Value::record(out, self.ctx)?);
            }
            return Ok(Value::fcn(
                out.into_iter().map(|(a, x)| (Value::Str(a), x)).collect(),
                self.ctx,
            )?);
        }
        let index = match f.checked_domain_index(first) {
            dive_value::DomainLookup::Found(index) => Some(index),
            dive_value::DomainLookup::Missing => None,
            dive_value::DomainLookup::Unknown => {
                let mut found = None;
                for i in 0..f.len() {
                    if let Some((domain, _)) = f.entry_cow(i)
                        && self.equals(&domain, first)?
                    {
                        found = Some(i);
                        break;
                    }
                }
                found
            }
        };
        let Some(index) = index else {
            return Ok(v.clone());
        };
        let Some((_, old)) = f.entry_cow(index) else {
            return Err(EvalError::bug("function domain index has no range value"));
        };
        let replacement = self.take_except(old, rest, new)?;
        match f.with_value_at(index, replacement, self.ctx) {
            Ok(updated) => Ok(Value::Fcn(updated)),
            Err(replacement) => {
                let pairs = f
                    .iter()
                    .enumerate()
                    .map(|(i, (domain, value))| {
                        (
                            domain,
                            if i == index {
                                replacement.clone()
                            } else {
                                value.clone()
                            },
                        )
                    })
                    .collect();
                self.fcn_of(pairs)
            }
        }
    }

    // -----------------------------------------------------------------------------
    // Built-in operators
    // -----------------------------------------------------------------------------

    /// Whether two stored values are one state's: [`Self::equals`], except
    /// that under `--comparisons=tla` two values whose equality TLA+ leaves
    /// open are two states, as they are stored (ADR 0172 rule 3). Temporal
    /// subscripts compare so; Core's `SameState` node agrees.
    pub(crate) fn same_state(&self, a: &Value, b: &Value) -> Result<bool> {
        match self.equals(a, b) {
            Err(e)
                if self.opts.comparisons == Comparisons::Tla && crate::eq3::is_unspecified(&e) =>
            {
                Ok(false)
            }
            r => r,
        }
    }

    /// TLC's `Value.equals`, or TLA+'s answer under `--comparisons=tla`.
    pub(crate) fn equals(&self, a: &Value, b: &Value) -> Result<bool> {
        let equal = match (self.equals_visited(a, b).transpose(), self.opts.comparisons) {
            (Some(visited), _) => visited,
            (None, Comparisons::Tlc) => tlc::equals(a, b, self.ctx).map_err(EvalError::from),
            (None, Comparisons::Tla) => crate::tla_cmp::equals(self, a, b),
        };
        self.compared(&[a, b], equal)
    }

    /// TLC's `set.member(elem)`, or TLA+'s answer under `--comparisons=tla`.
    pub(crate) fn member(&self, elem: &Value, set: &Value) -> Result<bool> {
        // An interval and `SUBSET S` fail on a typed model value without saying
        // so. Any other error comes back when the elements are listed.
        let typed = matches!(elem, Value::Model(m) if m.mv_type().is_some());
        let fails = |error: &EvalError| {
            let eval = error.is_eval() && !crate::eq3::is_open(error);
            crate::eq3::is_typed(error) || typed && eval
        };
        match self.opts.comparisons {
            Comparisons::Tlc => Ok(tlc::member(elem, set, self.ctx)?),
            Comparisons::Tla => match crate::tla_cmp::member(self, elem, set) {
                Err(error) if fails(&error) => self.member_of_listed(elem, set, error),
                answer => answer,
            },
        }
    }

    /// Whether `elem` is in `set`, where a typed model value stood beside a
    /// value that it cannot be compared with: `error`. A lazy set may not hold
    /// that value, as `{k \in ({"a"} \ {1}) : "a" = 1}` does not, and a reading
    /// may make `elem` equal to another element. So `elem` is compared with the
    /// elements, under each reading of what TLA+ leaves open. `error` stands
    /// unless all of them give one answer. Core answers the same.
    fn member_of_listed(&self, elem: &Value, set: &Value, error: EvalError) -> Result<bool> {
        let Value::Set(s) = set else {
            return Err(error);
        };
        let built = s.as_deferred().is_none() && !crate::eq3::reading_active();
        if built || !is_enumerable(set) || has_infinite_part(set) {
            return Err(error);
        }
        let search = || -> Result<bool> {
            let mut failed = None;
            for x in self.explore_unsized(s)?.iter() {
                self.stop_point()?;
                match self.equals(elem, x) {
                    Ok(true) => return Ok(true),
                    Ok(false) => {}
                    Err(stop) if stop.interruption().is_some() => return Err(stop),
                    Err(e) => failed = failed.or(Some(e)),
                }
            }
            failed.map_or(Ok(false), Err)
        };
        if crate::eq3::reading_active() {
            return search().map_err(|e| {
                let keep = e.interruption().is_some() || crate::eq3::is_open(&e);
                if keep { e } else { error }
            });
        }
        match self.under_readings(|| search().map(Value::Bool))?.0 {
            dive_value::readings::Verdict::Agreed(Value::Bool(found)) => Ok(found),
            _ => Err(error),
        }
    }

    /// A built-in set operator applied to values its operands already
    /// evaluated to, as [`Self::eval_builtin`] applies it; `None` for an
    /// operator this does not cover. `UNION {S}` under TLA+ comparisons is
    /// not covered: it depends on how the operand is written.
    pub(crate) fn builtin_on_values(
        self: &Arc<Self>,
        op: BuiltinOp,
        vals: &[Value],
        e: ExprId,
    ) -> Option<Result<Value>> {
        Some(match (op, vals) {
            (BuiltinOp::Subseteq, [a, b]) => {
                if is_enumerable(a) {
                    self.subseteq(a, b).map(Value::Bool)
                } else {
                    Err(EvalError::general(format!(
                        "Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.\n{}",
                        self.loc(e)
                    )))
                }
            }
            (BuiltinOp::PowerSet, [a]) => Ok(Value::subset(a.clone(), self.ctx)),
            (BuiltinOp::BigUnion, [a]) => {
                if self.opts.comparisons == Comparisons::Tla
                    && let Some(Expr::Builtin { args, .. }) = Some(self.ir.expr(e))
                    && let Some(operand) = args.first()
                    && let Expr::SetEnum(items) = self.ir.expr(*operand)
                    && items.len() == 1
                {
                    return None;
                }
                self.big_union(a.clone())
            }
            (BuiltinOp::Times, sets) => Ok(Value::product(sets.to_vec(), self.ctx)),
            _ => return None,
        })
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one arm per built-in, as in Tool.evalAppl"
    )]
    pub(crate) fn eval_builtin(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: BuiltinOp,
        args: &[ExprId],
        e: ExprId,
    ) -> Result<Ev> {
        let arg = |k: usize| {
            args.get(k)
                .copied()
                .ok_or_else(|| EvalError::bug("missing operand"))
        };
        Ok(Ev::V(match op {
            BuiltinOp::Eq | BuiltinOp::Neq => {
                if let Some(equal) = self.concrete_update_equal(env, st, arg(0)?, arg(1)?)? {
                    return Ok(Ev::V(Value::Bool(equal == (op == BuiltinOp::Eq))));
                }
                // OPCODE_eq / OPCODE_noteq
                let (l, r) = (arg(0)?, arg(1)?);
                let compared = (|| {
                    let a = self.eval_v(env, st, l)?;
                    let b = self.eval_v(env, st, r)?;
                    self.equals(&a, &b)
                })();
                let eq = match compared {
                    Err(error)
                        if error.interruption().is_none()
                            && self.opts.comparisons == Comparisons::Tla
                            && self.ir.same_pure_expression(l, r) =>
                    {
                        // `e = e` holds by Leibniz whatever the value, even
                        // one TLA+ leaves unspecified; an error that is no
                        // unspecified value stands. Core's `eval_eq` is the
                        // same.
                        match self.eval_v(env, st, l) {
                            Ok(_) => true,
                            Err(e) if crate::eq3::is_open(&e) => true,
                            Err(e) => return Err(e),
                        }
                    }
                    r => r?,
                };
                Value::Bool(if op == BuiltinOp::Eq { eq } else { !eq })
            }
            BuiltinOp::In | BuiltinOp::NotIn => {
                // OPCODE_in / OPCODE_notin
                let a = self.eval_v(env, st, arg(0)?)?;
                if self.opts.comparisons == Comparisons::Tla
                    && let Expr::SetEnum(items) = &self.ir.node(arg(1)?).expr
                {
                    // Without building the set (ADR 0172 rule 1):
                    // `TRUE \in {1, TRUE}` holds whatever `TRUE = 1` means.
                    let mut vals = Vec::with_capacity(items.len());
                    for &i in items {
                        vals.push(self.eval_embed(env, st, i)?);
                    }
                    let set = self.literal(vals)?;
                    let m = self.member(&a, &set)?;
                    return Ok(Ev::V(Value::Bool(if op == BuiltinOp::In { m } else { !m })));
                }
                let s = self.eval_v(env, st, arg(1)?)?;
                let m = self.member(&a, &s)?;
                Value::Bool(if op == BuiltinOp::In { m } else { !m })
            }
            BuiltinOp::Subseteq => {
                // OPCODE_subseteq
                let a = self.eval_v(env, st, arg(0)?)?;
                let b = self.eval_v(env, st, arg(1)?)?;
                if !is_enumerable(&a) {
                    return Err(EvalError::general(format!(
                        "Attempted to evaluate an expression of form S \\subseteq T, but S was not enumerable.\n{}",
                        self.loc(e)
                    )));
                }
                Value::Bool(self.subseteq(&a, &b)?)
            }
            BuiltinOp::Cup | BuiltinOp::Cap | BuiltinOp::SetMinus => {
                let a = self.eval_v(env, st, arg(0)?)?;
                let b = self.eval_v(env, st, arg(1)?)?;
                self.set_op(op, a, b)?
            }
            BuiltinOp::PowerSet => {
                // OPCODE_subset
                let a = self.eval_v(env, st, arg(0)?)?;
                Value::subset(a, self.ctx)
            }
            BuiltinOp::BigUnion => {
                // OPCODE_union
                let operand = arg(0)?;
                if self.opts.comparisons == Comparisons::Tla
                    && let Expr::SetEnum(items) = self.ir.expr(operand)
                    && let [single] = items.as_ref()
                {
                    // UNION {S} needs S as an operator domain, not the
                    // materialized identity of a collection containing S.
                    let value = self.eval_embed(env, st, *single)?;
                    if let Value::Set(set) = &value {
                        return Ok(Ev::V(
                            if matches!(
                                set.kind(),
                                dive_value::SetKind::Enum | dive_value::SetKind::Raw
                            ) {
                                value.materialized_identity(self.ctx)?
                            } else {
                                value
                            },
                        ));
                    }
                    return Ok(Ev::V(
                        self.big_union(Value::set_raw(vec![value], self.ctx))?,
                    ));
                }
                let a = self.eval_v(env, st, operand)?;
                self.big_union(a)?
            }
            BuiltinOp::Domain => {
                // OPCODE_domain
                match self.eval(env, st, arg(0)?)? {
                    Ev::F(f) => self.lazy_domain(&f),
                    Ev::V(Value::Fcn(f)) => self.domain(&f)?,
                    Ev::V(Value::Str(s))
                        if self.opts.comparisons == Comparisons::Tla && s.as_str().is_empty() =>
                    {
                        Value::empty_set(self.ctx)
                    }
                    Ev::V(other) => {
                        return Err(EvalError::general(format!(
                            "Attempted to apply the operator DOMAIN to a non-function\n({})\n{}",
                            kind_string(&other),
                            self.loc(e)
                        )));
                    }
                }
            }
            BuiltinOp::Times => {
                let mut sets = Vec::with_capacity(args.len());
                for &a in args {
                    sets.push(self.eval_axis(env, st, a)?);
                }
                let mut axes: Vec<&mut Value> = sets.iter_mut().collect();
                crate::tla_cmp::settle_empty_axes(&mut axes, false, self.ctx)?;
                Value::product(sets, self.ctx)
            }
            BuiltinOp::Boolean => Value::boolean_set(self.ctx),
            BuiltinOp::String => Value::string_set(self.ctx),
            BuiltinOp::Not => return self.eval_inner_not(env, st, arg(0)?, e),
            BuiltinOp::And | BuiltinOp::Or => {
                let kind = if op == BuiltinOp::And {
                    JunctionKind::And
                } else {
                    JunctionKind::Or
                };
                return self.eval_junction(env, st, kind, false, args, e);
            }
            BuiltinOp::Implies | BuiltinOp::Equiv => {
                return Err(EvalError::unsupported(
                    "=> or <=> passed as an operator argument",
                ));
            }
            BuiltinOp::Prime => {
                let st1 = St {
                    s0: st.s1.clone(),
                    s1: StateRef::Null,
                    control: St::primed_if_enabled(st.control),
                    enabled: st.enabled.clone(),
                };
                return self.eval(env, &st1, arg(0)?);
            }
            BuiltinOp::Unchanged => {
                let a = arg(0)?;
                let v0 = self.eval_v(
                    env,
                    &St {
                        s0: st.s0.clone(),
                        s1: StateRef::Empty,
                        control: st.control,
                        enabled: st.enabled.clone(),
                    },
                    a,
                )?;
                let v1 = self.eval_v(
                    env,
                    &St {
                        s0: st.s1.clone(),
                        s1: StateRef::Null,
                        control: St::primed_if_enabled(st.control),
                        enabled: st.enabled.clone(),
                    },
                    a,
                )?;
                Value::Bool(self.equals(&v0, &v1)?)
            }
            BuiltinOp::Enabled => return self.eval_enabled_native(env, st, arg(0)?, e),
            BuiltinOp::Cdot => {
                if self.opts.action_composition != crate::options::ActionComposition::Off {
                    return Err(EvalError::unsupported(format!(
                        "the built-in operator \\cdot passed as an operator argument ({})",
                        self.loc(e)
                    )));
                }
                return Err(EvalError::general(format!(
                    "The current version of TLC does not support action composition.  An incomplete implementation can be enabled via the tlc2.tool.impl.Tool.cdot=true java property.\n{}",
                    self.loc(e)
                )));
            }
            BuiltinOp::Always => return Err(self.temporal("[]A", e)),
            BuiltinOp::Eventually => return Err(self.temporal("<>A", e)),
            BuiltinOp::LeadsTo => return Err(self.temporal("a ~> b", e)),
            BuiltinOp::WhilePlus => return Err(self.temporal("a -+-> formula", e)),
        }))
    }

    fn eval_inner_not(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        a: ExprId,
        e: ExprId,
    ) -> Result<Ev> {
        let v = self.eval(env, st, a)?;
        match v {
            Ev::V(Value::Bool(b)) => Ok(Ev::V(Value::Bool(!b))),
            other => Err(EvalError::general(format!(
                "Attempted to apply the operator ~ to a non-boolean\n({})\n{}",
                self.kind_of(&other),
                self.loc(e)
            ))),
        }
    }

    /// `Enumerable.isSubsetEq` (`EnumerableValue.isSubsetEq`): every element
    /// of `a` is a member of `b`.
    fn subseteq(self: &Arc<Self>, a: &Value, b: &Value) -> Result<bool> {
        let Value::Set(s) = a else {
            return Err(EvalError::bug("subseteq of a non-set"));
        };
        // Canonical semantics decide an interval against an interval, `Nat`
        // or `Int` from its ends, as Core does, so a huge interval needs no
        // enumeration; TLC's comparisons enumerate it.
        if self.opts.comparisons == Comparisons::Tla
            && let Value::Set(t) = b
            && let Some(r) = s.interval_subseteq(t)
        {
            return Ok(r);
        }
        if self.opts.comparisons == Comparisons::Tla {
            // An unbuilt literal's written elements, each a Kleene operand
            // (ADR 0172): one outside `b` decides FALSE.
            let mut open = crate::eq3::Open::default();
            let mut inside = |x: &Value| match self.member(x, b) {
                Err(error) if crate::eq3::is_open(&error) => {
                    open.note(error);
                    Ok(true)
                }
                held => held,
            };
            let all = if let Some(elems) = crate::tla_cmp::unbuilt_elements(s) {
                self.all_hold(elems, &mut inside)?
            } else if let Some(all) = self.visit_large(s, 0, &mut inside)? {
                all
            } else {
                self.all_hold(&self.explore(s)?, &mut inside)?
            };
            return match open.error() {
                Some(error) if all => Err(error),
                _ => Ok(all),
            };
        }
        let mut inside = |x: &Value| self.member(x, b);
        if let Some(all) = self.visit_large(s, 0, &mut inside)? {
            return Ok(all);
        }
        self.all_hold(&self.explore(s)?, &mut inside)
    }

    /// Whether `test` holds for every one of `elems`, tested in order.
    fn all_hold(
        &self,
        elems: &[Value],
        test: &mut dyn FnMut(&Value) -> Result<bool>,
    ) -> Result<bool> {
        for x in elems {
            self.loop_work()?;
            if !test(x)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `test` holds for every element of `s`, visited one at a time
    /// up to the first for which it does not, as `\subseteq` does. `None`, before any test, when
    /// `s` is not [`Self::streamed`].
    fn visit_large(
        self: &Arc<Self>,
        s: &dive_value::Set,
        depth: u8,
        test: &mut dyn FnMut(&Value) -> Result<bool>,
    ) -> Result<Option<bool>> {
        if !self.streamed(s, depth) {
            return Ok(None);
        }
        if let Some(f) = deferred_as::<crate::lazy::Filter>(s) {
            let Value::Set(domain) = &f.in_val else {
                return Ok(None);
            };
            let mut env = f.env.clone();
            return self.visit_large(domain, depth + 1, &mut |x| {
                Ok(!f.core.filter_keeps(f, &mut env, x)? || test(x)?)
            });
        }
        if let Some(parts) = union_parts(s) {
            for part in &parts {
                let all = match self.visit_large(part, depth + 1, test)? {
                    Some(all) => all,
                    None => self.all_hold(&self.explore(part)?, test)?,
                };
                if !all {
                    return Ok(Some(false));
                }
            }
            return Ok(Some(true));
        }
        let Some(elements) = s.concrete_element_stream(self.ctx)? else {
            return Ok(None);
        };
        for x in elements {
            self.loop_work()?;
            if !test(&x)? {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// Whether `s` is a set of more than 2^16 functions, records, tuples or
    /// subsets, a filter of one, or a union with one, as it is written. The
    /// core visits the same sets one element at a time (`Machine::streams`
    /// in `dive-core`), so both find the same element first.
    fn streamed(&self, s: &dive_value::Set, depth: u8) -> bool {
        const LARGE: u64 = 1 << 16;
        if depth >= 64 || s.has_cached_elements() {
            return false;
        }
        if let Some(f) = deferred_as::<crate::lazy::Filter>(s) {
            return matches!(&f.in_val, Value::Set(domain) if self.streamed(domain, depth + 1));
        }
        if let Some(parts) = union_parts(s) {
            // TLC builds every set of a `UNION` first, so a filter among them
            // fails although an element of another set decides.
            if self.opts.comparisons != Comparisons::Tla
                && deferred_as::<SetOp>(s).is_some_and(|op| op.kind == DeferredKind::Union)
                && parts.iter().any(|part| part.as_deferred().is_some())
            {
                return false;
            }
            return parts.iter().any(|part| self.streamed(part, depth + 1));
        }
        matches!(
            s.kind(),
            dive_value::SetKind::FcnSet
                | dive_value::SetKind::RcdSet
                | dive_value::SetKind::Product
                | dive_value::SetKind::Subset
        ) && self.opts.explore_order() == s.order()
            && self.enum_guard(s).is_ok()
            && s.size(self.ctx)
                .is_ok_and(|n| n > LARGE && n <= dive_value::MAX_ENUMERATION)
    }

    /// `\cup`, `\cap` and `\` as TLC chooses between its eager
    /// (`Reducible`) and lazy forms.
    pub(crate) fn set_op(self: &Arc<Self>, op: BuiltinOp, a: Value, b: Value) -> Result<Value> {
        let lazy = |kind, a, b| {
            Value::deferred(
                Arc::new(SetOp {
                    core: self.clone(),
                    kind,
                    a,
                    b,
                }),
                self.ctx,
            )
        };
        if self.opts.comparisons == Comparisons::Tla
            && (crate::tla_cmp::is_unbuilt(&a) || crate::tla_cmp::is_unbuilt(&b))
        {
            return self.set_op_written(op, a, b, &lazy);
        }
        // Where an element's membership is open the result stays lazy, as Core
        // leaves it: whoever asks for an element then asks both operands. Under a
        // reading an open membership is one that the reading does not settle.
        let kept =
            |from: &Value, other: &Value, keep, kind| match self.kernel_filter(from, other, keep) {
                Err(error) if crate::eq3::is_open(&error) && !crate::eq3::reading_active() => {
                    Ok(lazy(kind, a.clone(), b.clone()))
                }
                result => result,
            };
        Ok(match op {
            BuiltinOp::Cup => {
                if is_reducible(&a) {
                    self.cup(a, b, &lazy)?
                } else if is_reducible(&b) {
                    self.cup(b, a, &lazy)?
                } else {
                    lazy(DeferredKind::Cup, a, b)
                }
            }
            BuiltinOp::Cap if self.opts.comparisons == Comparisons::Tla && is_reducible(&a) => {
                kept(&a, &b, true, DeferredKind::Cap)?
            }
            // Under a reading an element is the one of the listed left side, as
            // in Core: a value of `{2}` in `SUBSET {1}` is `{}` or `{1}`.
            BuiltinOp::Cap
                if crate::eq3::reading_active()
                    && is_enumerable(&a)
                    && !has_infinite_part(&a)
                    && matches!(&a, Value::Set(s) if s.size(self.ctx).is_ok_and(|n| n <= 1 << 16)) =>
            {
                self.kernel_filter(&a, &b, true)?
            }
            BuiltinOp::Cap if self.opts.comparisons == Comparisons::Tla && is_reducible(&b) => {
                kept(&b, &a, true, DeferredKind::Cap)?
            }
            BuiltinOp::SetMinus
                if self.opts.comparisons == Comparisons::Tla && is_reducible(&a) =>
            {
                kept(&a, &b, false, DeferredKind::Diff)?
            }
            BuiltinOp::Cap => {
                if is_reducible(&a) {
                    let both = crate::tla_cmp::polled_scan(self, |proceed| {
                        ops::intersect_controlled(&a, &b, self.ctx, proceed)
                    });
                    self.compared(&[&a, &b], both)?
                } else if is_reducible(&b) {
                    let both = crate::tla_cmp::polled_scan(self, |proceed| {
                        ops::intersect_controlled(&b, &a, self.ctx, proceed)
                    });
                    self.compared(&[&a, &b], both)?
                } else {
                    self.no_set_asked(&a, &b)?;
                    self.no_set_asked(&b, &a)?;
                    lazy(DeferredKind::Cap, a, b)
                }
            }
            _ => {
                if is_reducible(&a) {
                    let rest = crate::tla_cmp::polled_scan(self, |proceed| {
                        ops::difference_controlled(&a, &b, self.ctx, proceed)
                    });
                    self.compared(&[&a, &b], rest)?
                } else {
                    self.no_set_asked(&a, &b)?;
                    lazy(DeferredKind::Diff, a, b)
                }
            }
        })
    }

    /// The error of `\cap` or `\` where TLC lists the side `left`, left lazy for
    /// an open membership, and asks the other side for its elements, when that
    /// is a `UNION` with a member that is no set. Core gives it too.
    fn no_set_asked(self: &Arc<Self>, left: &Value, right: &Value) -> Result<()> {
        if self.opts.comparisons == Comparisons::Tla
            && let Value::Set(s) = right
            && let Some((DeferredKind::Union, Value::Set(members), _)) = crate::lazy::set_op(s)
            && crate::filter_check::is_listed(left)
        {
            for member in self.explore(members)?.iter() {
                if !matches!(member, Value::Set(_)) {
                    self.member(&Value::empty_set(self.ctx), member)?;
                }
            }
        }
        Ok(())
    }

    /// [`Self::set_op`] with an unbuilt literal (ADR 0172 rule 1) among its
    /// operands, read as written, as Core reads it: a union of enumerable
    /// sets is the enumeration of both operands' elements, and `\cap` and
    /// `\` keep the elements of an enumerable operand by their membership in
    /// the other. The result is built when its identity is settled, else
    /// left unbuilt. Other operands stay lazy.
    fn set_op_written(
        &self,
        op: BuiltinOp,
        a: Value,
        b: Value,
        lazy: &dyn Fn(DeferredKind, Value, Value) -> Value,
    ) -> Result<Value> {
        let written = |v: &Value| crate::tla_cmp::written_elements(v);
        // Where an element's membership is open the result stays lazy:
        // membership asks both operands, as Core then asks the expression.
        let settled = |result: Result<Value>, kind, a: Value, b: Value| match result {
            Err(error) if crate::eq3::is_open(&error) => Ok(lazy(kind, a, b)),
            other => other,
        };
        match op {
            BuiltinOp::Cup => match (written(&a), written(&b)) {
                (Some(mut x), Some(y)) => {
                    x.extend(y);
                    crate::tla_cmp::literal_set(self, x)
                }
                _ => Ok(lazy(DeferredKind::Cup, a, b)),
            },
            BuiltinOp::Cap if written(&a).is_some() => {
                settled(self.kernel_filter(&a, &b, true), DeferredKind::Cap, a, b)
            }
            BuiltinOp::Cap if written(&b).is_some() => {
                settled(self.kernel_filter(&b, &a, true), DeferredKind::Cap, a, b)
            }
            BuiltinOp::Cap => Ok(lazy(DeferredKind::Cap, a, b)),
            _ if written(&a).is_some() => {
                settled(self.kernel_filter(&a, &b, false), DeferredKind::Diff, a, b)
            }
            _ => Ok(lazy(DeferredKind::Diff, a, b)),
        }
    }

    /// The elements of the reducible or unbuilt `a` that are (`keep` true)
    /// or are not in `b`, each membership through the comparison kernel
    /// (ADR 0172), an unbuilt `a`'s as written (rule 1). The result is left
    /// unbuilt when its identity is open.
    fn kernel_filter(&self, a: &Value, b: &Value, keep: bool) -> Result<Value> {
        let Value::Set(set) = a else {
            return Err(EvalError::bug("reducible non-set operand"));
        };
        let mut out = Vec::new();
        let mut test = |e: Value| -> Result<()> {
            self.loop_work()?;
            if self.member(&e, b)? == keep {
                out.push(e);
            }
            Ok(())
        };
        if let Some(elems) = crate::tla_cmp::written_elements(a) {
            elems.into_iter().try_for_each(&mut test)?;
        } else if let Some(elems) = set.concrete_element_stream(self.ctx)? {
            // An open membership may end this at the first element.
            elems.into_iter().try_for_each(&mut test)?;
        } else {
            let elems = set.elements(self.ctx)?;
            if elems.len() >= 1024 {
                self.stop_point()?;
            }
            elems.iter().cloned().try_for_each(&mut test)?;
        }
        crate::tla_cmp::literal_set(self, out)
    }

    /// `SetEnumValue.cup` / `IntervalValue.cup` with a `Reducible` receiver.
    fn cup(
        &self,
        a: Value,
        b: Value,
        lazy: &dyn Fn(DeferredKind, Value, Value) -> Value,
    ) -> Result<Value> {
        if self.opts.comparisons == Comparisons::Tla && is_reducible(&a) && is_reducible(&b) {
            let mut values = Vec::new();
            for value in [&a, &b] {
                let Value::Set(set) = value else {
                    return Err(EvalError::bug("reducible non-set union operand"));
                };
                if let Some(raw) = set.raw_elements() {
                    values.extend_from_slice(raw);
                } else {
                    values.extend(set.elements(self.ctx)?.iter().cloned());
                }
            }
            // Left unbuilt when its identity is open (ADR 0172 rule 1).
            return crate::tla_cmp::literal_set(self, values);
        }
        let empty = match &a {
            Value::Set(s) => match s.raw_elements() {
                Some(raw) => raw.is_empty(),
                None => s.size(self.ctx)? == 0,
            },
            _ => false,
        };
        if empty {
            return Ok(b);
        }
        if is_reducible(&b) {
            let union = crate::tla_cmp::polled_scan(self, |proceed| {
                ops::union_controlled(&a, &b, self.ctx, proceed)
            });
            return self.compared(&[&a, &b], union);
        }
        Ok(lazy(DeferredKind::Cup, a, b))
    }

    /// `UnionValue.union`.
    fn big_union(self: &Arc<Self>, a: Value) -> Result<Value> {
        if self.opts.comparisons == Comparisons::Tla
            && let Some(members) = crate::tla_cmp::written_elements(&a)
            && (crate::tla_cmp::is_unbuilt(&a) || members.iter().any(crate::tla_cmp::is_unbuilt))
        {
            // An unbuilt literal (ADR 0172 rule 1) among the sets is read as
            // written, as Core reads it.
            let mut out = Vec::new();
            let mut whole = true;
            for m in &members {
                match crate::tla_cmp::written_elements(m) {
                    Some(elems) => out.extend(elems),
                    None => whole = false,
                }
            }
            if whole {
                return crate::tla_cmp::literal_set(self, out);
            }
        }
        let combinable = |v: &Value| matches!(v, Value::Set(s) if matches!(s.kind(), dive_value::SetKind::Enum | dive_value::SetKind::Raw));
        if let Value::Set(s) = &a
            && combinable(&a)
        {
            let elems: Vec<Value> = match s.raw_elements() {
                Some(r) => r.to_vec(),
                None => s.elements(self.ctx)?.to_vec(),
            };
            if elems.iter().all(combinable) {
                if self.opts.comparisons == Comparisons::Tla {
                    let mut out = Vec::new();
                    for inner in &elems {
                        let Value::Set(set) = inner else { continue };
                        if let Some(raw) = set.raw_elements() {
                            out.extend_from_slice(raw);
                        } else {
                            out.extend(set.elements(self.ctx)?.iter().cloned());
                        }
                    }
                    return crate::tla_cmp::literal_set(self, out);
                }
                let ctx = self.ctx;
                let out = crate::tla_cmp::polled_scan(self, |proceed| {
                    let mut out: Vec<Value> = Vec::new();
                    for inner in &elems {
                        let Value::Set(is) = inner else { continue };
                        let ie = match is.raw_elements() {
                            Some(r) => r.to_vec(),
                            None => is.elements_controlled(ctx, proceed)?.to_vec(),
                        };
                        for x in ie {
                            // `result.member(elem)` on the unnormalized result: a
                            // linear scan with TLC's equality.
                            let mut found = false;
                            'scan: for part in out.chunks(64) {
                                if !proceed() {
                                    return Err(dive_value::ConstructionError::Interrupted);
                                }
                                for y in part {
                                    if tlc::equals(y, &x, ctx)? {
                                        found = true;
                                        break 'scan;
                                    }
                                }
                            }
                            if !found {
                                out.push(x);
                            }
                        }
                    }
                    Ok(out)
                })?;
                return Ok(Value::set_raw(out, self.ctx));
            }
        }
        Ok(Value::deferred(
            Arc::new(SetOp {
                core: self.clone(),
                kind: DeferredKind::Union,
                a,
                b: Value::FALSE,
            }),
            self.ctx,
        ))
    }

    /// `UnionValue.member`.
    pub(crate) fn union_member(self: &Arc<Self>, set: &Value, elem: &Value) -> Result<bool> {
        let Value::Set(s) = set else {
            return Err(EvalError::general(format!(
                "Attempted to check if:\n {}\nis an element of the non-enumerable set:\n {}",
                self.ppr(elem),
                self.ppr(set)
            )));
        };
        if !is_enumerable(set) {
            return Err(EvalError::general(format!(
                "Attempted to check if:\n {}\nis an element of the non-enumerable set:\n {}",
                self.ppr(elem),
                self.ppr(set)
            )));
        }
        for inner in self.explore(s)?.iter() {
            if self.member(elem, inner)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The elements of a lazy `\cup`, `\cap`, `\` or `UNION`.
    pub(crate) fn setop_elements(self: &Arc<Self>, op: &SetOp) -> Result<Vec<Value>> {
        let enumerate = |v: &Value| -> Result<Arc<[Value]>> {
            match v {
                Value::Set(s) => self.explore_unsized(s),
                _ => Err(EvalError::bug("enumerating a non-set")),
            }
        };
        match op.kind {
            DeferredKind::Cup => {
                if !is_enumerable(&op.a) || !is_enumerable(&op.b) {
                    return Err(EvalError::general(format!(
                        "Attempted to enumerate S \\cup T when S:\n{}\nand T:\n{}\nare not both enumerable",
                        self.ppr(&op.a),
                        self.ppr(&op.b)
                    )));
                }
                let mut room = dive_value::SetRoom::default();
                let mut out = Vec::new();
                for v in [&op.a, &op.b] {
                    for x in enumerate(v)?.iter() {
                        room.push(&mut out, x.clone())?;
                    }
                }
                dive_value::SetRoom::finish(&out)?;
                self.identified(out)
            }
            DeferredKind::Cap => {
                // The finite side is listed, whichever it is. TLC lists the
                // left one also where that fails.
                let right = self.opts.comparisons == Comparisons::Tla
                    && has_infinite_part(&op.a)
                    && !has_infinite_part(&op.b);
                let (src, other) = if is_enumerable(&op.a) && !right {
                    (&op.a, &op.b)
                } else if is_enumerable(&op.b) {
                    (&op.b, &op.a)
                } else {
                    return Err(EvalError::general(format!(
                        "Attempted to enumerate S \\cap T when neither S:\n{}\nnor T:\n{}\nis enumerable",
                        self.ppr(&op.a),
                        self.ppr(&op.b)
                    )));
                };
                let mut out = Vec::new();
                for x in enumerate(src)?.iter() {
                    self.loop_work()?;
                    if self.member(x, other)? {
                        out.push(x.clone());
                    }
                }
                Ok(out)
            }
            DeferredKind::Diff => {
                if !is_enumerable(&op.a) {
                    return Err(EvalError::unenumerable(format!(
                        "Attempted to enumerate S \\ T when S:\n{}\nis not enumerable.",
                        self.ppr(&op.a)
                    )));
                }
                let mut out = Vec::new();
                for x in enumerate(&op.a)?.iter() {
                    self.loop_work()?;
                    if !self.member(x, &op.b)? {
                        out.push(x.clone());
                    }
                }
                Ok(out)
            }
            DeferredKind::Union => {
                if !is_enumerable(&op.a) {
                    // Print the operand, not the union: printing the union
                    // enumerates it, which raises this error again.
                    return Err(EvalError::general(format!(
                        "Attempted to enumerate the nonenumerable set:\nUNION {}",
                        self.ppr(&op.a)
                    )));
                }
                let mut room = dive_value::SetRoom::default();
                let mut out = Vec::new();
                for inner in enumerate(&op.a)?.iter() {
                    if !is_enumerable(inner) {
                        return Err(EvalError::general(
                            "Attempted to enumerate UNION(s), but some element of s is nonenumerable.",
                        ));
                    }
                    for x in enumerate(inner)?.iter() {
                        room.push(&mut out, x.clone())?;
                    }
                }
                dive_value::SetRoom::finish(&out)?;
                self.identified(out)
            }
            DeferredKind::Filter | DeferredKind::Map => {
                Err(EvalError::bug("set operator of the wrong kind"))
            }
        }
    }

    /// The elements of the lazy `set` as Core lists them for a quantifier or
    /// `x' \in S` (ADR 0172 rule 1), after listing it failed with `error`: in
    /// `SUBSET {1} \cup {0}` TLA+ leaves open whether `0 = {}`, and both are
    /// tried. Any other error stands.
    pub(crate) fn listed_as_written(
        self: &Arc<Self>,
        set: &dive_value::Set,
        error: EvalError,
    ) -> Result<Arc<[Value]>> {
        if self.opts.comparisons != Comparisons::Tla
            || crate::eq3::reading_active()
            || !crate::eq3::is_open(&error)
        {
            return Err(error);
        }
        let part = |v: &Value| -> Result<Arc<[Value]>> {
            if let Some(elements) = crate::tla_cmp::written_elements(v) {
                return Ok(elements.into());
            }
            let Value::Set(s) = v else {
                return Err(EvalError::bug("enumerating a non-set"));
            };
            self.explore_unsized(s)
                .or_else(|error| self.listed_as_written(s, error))
        };
        let mut out = Vec::new();
        let mut room = dive_value::SetRoom::default();
        if let Some(filter) = deferred_as::<Filter>(set) {
            let mut env = filter.env.clone();
            for x in part(&filter.in_val)?.iter() {
                if self.filter_keeps(filter, &mut env, x)? {
                    room.push(&mut out, x.clone())?;
                }
            }
        } else if let Some(op) = deferred_as::<SetOp>(set) {
            let (from, other, keep) = match op.kind {
                DeferredKind::Cup => {
                    for x in part(&op.a)?.iter().chain(part(&op.b)?.iter()) {
                        room.push(&mut out, x.clone())?;
                    }
                    return self.written_list(out);
                }
                DeferredKind::Union => {
                    for member in part(&op.a)?.iter() {
                        for x in part(member)?.iter() {
                            room.push(&mut out, x.clone())?;
                        }
                    }
                    return self.written_list(out);
                }
                DeferredKind::Cap if has_infinite_part(&op.a) => (&op.b, &op.a, true),
                DeferredKind::Cap => (&op.a, &op.b, true),
                DeferredKind::Diff => (&op.a, &op.b, false),
                DeferredKind::Filter | DeferredKind::Map => return Err(error),
            };
            for x in part(from)?.iter() {
                self.loop_work()?;
                if self.member(x, other)? == keep {
                    room.push(&mut out, x.clone())?;
                }
            }
        } else {
            return Err(error);
        }
        self.written_list(out)
    }

    /// The set literal of `values`. A lazy set among them is listed as written
    /// where comparing it with the others leaves open which of its elements are
    /// equal, as Core holds it: `{SUBSET {1} \cup {0}, {2}}`.
    fn literal(self: &Arc<Self>, values: Vec<Value>) -> Result<Value> {
        let lazy = |v: &Value| matches!(v, Value::Set(s) if s.as_deferred().is_some());
        if crate::eq3::reading_active()
            || !values
                .iter()
                .any(|v| lazy(v) && !crate::tla_cmp::is_unbuilt(v))
        {
            return crate::tla_cmp::literal_set(self, values);
        }
        let error = match crate::tla_cmp::literal_set(self, values.clone()) {
            Err(error) if crate::eq3::is_open(&error) => error,
            result => return result,
        };
        let mut listed = Vec::with_capacity(values.len());
        for value in values {
            listed.push(match &value {
                Value::Set(s)
                    if lazy(&value)
                        && !crate::tla_cmp::is_unbuilt(&value)
                        && is_enumerable(&value)
                        && !has_infinite_part(&value) =>
                {
                    match self.explore_unsized(s) {
                        Err(open) if crate::eq3::is_open(&open) => {
                            let elements = self.listed_as_written(s, open)?;
                            crate::tla_cmp::note_holds_unbuilt();
                            crate::tla_cmp::literal_set(self, elements.to_vec())?
                        }
                        Err(other) => return Err(other),
                        Ok(_) => value,
                    }
                }
                _ => value,
            });
        }
        if listed.iter().any(crate::tla_cmp::is_unbuilt) {
            crate::tla_cmp::literal_set(self, listed)
        } else {
            Err(error)
        }
    }

    /// `elements` in the order and number of a set written with them.
    fn written_list(&self, elements: Vec<Value>) -> Result<Arc<[Value]>> {
        dive_value::SetRoom::finish(&elements)?;
        let set = crate::tla_cmp::literal_set(self, elements)?;
        crate::tla_cmp::written_elements(&set)
            .map(Into::into)
            .ok_or_else(|| EvalError::bug("a set literal without elements"))
    }

    /// The elements of a union, whose identity under TLA+ comparisons
    /// (ADR 0172) is checked as a literal's is: `[{1} -> {0}] \cup
    /// [{TRUE} -> {0}]` has one element or two.
    fn identified(&self, out: Vec<Value>) -> Result<Vec<Value>> {
        if self.opts.comparisons != Comparisons::Tla {
            return Ok(out);
        }
        match crate::tla_cmp::checked_set(self, out)? {
            Value::Set(s) => Ok(s.elements(self.ctx)?.to_vec()),
            _ => Err(EvalError::bug("a checked set is not a set")),
        }
    }

    /// `FunctionValue.getDomain` for a computed function.
    fn domain(&self, f: &dive_value::Fcn) -> Result<Value> {
        if let Some(t) = f.as_tuple() {
            return Ok(Value::interval(Int::ONE, Int::from(t.len()), self.ctx));
        }
        let keys = f.iter().map(|(d, _)| d).collect();
        Ok(if self.opts.comparisons == Comparisons::Tla {
            Value::set_canonical(keys, self.ctx)?
        } else {
            Value::set(keys, self.ctx)?
        })
    }

    /// `FcnLambdaValue.getDomain`.
    fn lazy_domain(&self, f: &Arc<LazyFcn>) -> Value {
        if let Some(Value::Fcn(m)) = f.materialized.get(self.expression_cache())
            && let Ok(d) = self.domain(&m)
        {
            return d;
        }
        if f.arity() == 1 {
            return f.bounds[0].domain.clone();
        }
        let mut sets = Vec::new();
        for b in &f.bounds {
            let n = if b.tuple { 1 } else { b.slots.len() };
            for _ in 0..n {
                sets.push(b.domain.clone());
            }
        }
        Value::product(sets, self.ctx)
    }
}

/// All combinations of the columns, the first column varying fastest.
pub(crate) fn odometer(columns: &[Arc<[Value]>]) -> Vec<Vec<Value>> {
    let mut out = Vec::new();
    if columns.iter().any(|c| c.is_empty()) {
        return out;
    }
    let mut idx = vec![0usize; columns.len()];
    loop {
        out.push(
            idx.iter()
                .zip(columns)
                .map(|(&i, c)| c[i].clone())
                .collect(),
        );
        let mut k = 0;
        loop {
            if k == columns.len() {
                return out;
            }
            idx[k] += 1;
            if idx[k] < columns[k].len() {
                break;
            }
            idx[k] = 0;
            k += 1;
        }
    }
}

/// Whether `keys` are integers, each one more than the one before it.
fn consecutive(keys: &[Value]) -> bool {
    let index = |key: &Value| key.as_int().and_then(|i| i.to_i64());
    keys.first().is_some_and(|key| index(key).is_some())
        && keys
            .windows(2)
            .all(|pair| index(&pair[0]).and_then(|i| i.checked_add(1)) == index(&pair[1]))
}

/// An error of a run under one reading; runs compare by text.
#[derive(Clone)]
/// A reading's error. Two readings that stop alike stop in one class: the
/// same error class and code. Their messages may differ, as when each
/// prints its own representative; the combined result is the first
/// reading's (ADR 0172). Core compares the same way.
struct Failure(EvalError);

impl PartialEq for Failure {
    fn eq(&self, other: &Self) -> bool {
        self.0.class() == other.0.class() && self.0.ec() == other.0.ec()
    }
}

#[cfg(test)]
#[path = "choose_stream_tests.rs"]
mod choose_stream_tests;

/// The index in `scopes` of the declarations substituted inside a `Subst`
/// with `bindings` in the scope `outer` ([`Core::state_free`]).
fn substituted_scope(
    scopes: &mut Vec<Vec<dive_ir::DeclId>>,
    outer: usize,
    bindings: &[dive_ir::SubstBinding],
) -> usize {
    let mut inner = scopes[outer].clone();
    for binding in bindings {
        if !inner.contains(&binding.decl) {
            inner.push(binding.decl);
        }
    }
    inner.sort_unstable();
    if let Some(i) = scopes.iter().position(|s| *s == inner) {
        i
    } else {
        scopes.push(inner);
        scopes.len() - 1
    }
}

/// The most elements TLC builds a set of (`-maxSetSize`). A question about a
/// larger one, which TLC does not answer, may be answered from as many.
const SHOWN: usize = 1_000_000;

thread_local! {
    /// The set that Core has searched ([`crate::Evaluator::after_search`]),
    /// until the first search here.
    pub(crate) static CORE_SEARCHED: std::cell::Cell<Option<Value>> =
        const { std::cell::Cell::new(None) };
}

/// Whether `test` holds for all of `elems`, up to the first for which it
/// does not.
/// Frees `values`, collected when `error` ended the evaluation. Millions of
/// them take seconds, so after a stop another thread frees them. After any
/// other error the run may go on and ask for the memory: it is free then.
fn free_after_stop(values: Vec<Value>, error: &EvalError) {
    const MANY: usize = 1 << 16;
    if values.len() >= MANY && error.interruption().is_some() {
        // Without a thread the closure, and the values with it, is dropped
        // here.
        let _ = std::thread::Builder::new()
            .name("dive-free".into())
            .spawn(move || drop(values));
    }
}

/// Whether listing `v` would list an infinite set, as far as its form says: a
/// union or difference is as its operands. Core refuses the other lazy sets of
/// an infinite one by name. Nothing is evaluated.
fn has_infinite_part(v: &Value) -> bool {
    let Value::Set(s) = v else { return false };
    match crate::lazy::set_op(s) {
        Some((DeferredKind::Cup, a, b)) => has_infinite_part(a) || has_infinite_part(b),
        Some((DeferredKind::Diff, a, _)) => has_infinite_part(a),
        _ => s.is_infinite(),
    }
}

/// The provider of the deferred set `s`, when it is a `T`.
fn deferred_as<T: 'static>(s: &dive_value::Set) -> Option<&T> {
    s.as_deferred()?.as_any()?.downcast_ref::<T>()
}

/// The sets a deferred union is of, when they are known.
fn union_parts(s: &dive_value::Set) -> Option<Vec<dive_value::Set>> {
    let op = deferred_as::<SetOp>(s)?;
    let parts = match op.kind {
        DeferredKind::Cup => vec![op.a.clone(), op.b.clone()],
        DeferredKind::Union => match &op.a {
            Value::Set(sets) => sets.stored_elements()?.to_vec(),
            _ => return None,
        },
        _ => return None,
    };
    parts
        .into_iter()
        .map(|part| match part {
            Value::Set(part) => Some(part),
            _ => None,
        })
        .collect()
}
