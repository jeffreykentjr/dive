//! The Boolean values an expression may still have where its evaluation
//! failed (#2922).
//!
//! dive cannot decide every comparison of values of different kinds (ADR
//! 0172). The evaluation goes on past one: in `A \/ B` with `A` undecided and
//! `B` failing it ends in `B`'s error, though the expression is `TRUE` if `A`
//! is. The error then does not show that a reported `TRUE` is wrong, and still
//! shows that a reported `FALSE` is.
//!
//! This is a second look, taken only after a failure. It follows the
//! connectives, `IF`, `CASE`, quantifiers, `=` and definitions, and takes each
//! operand's possible values in turn. Everything else that fails has none.

use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};

use dive_ir::{BuiltinOp, Expr, ExprId, JunctionKind, OpRef, QuantKind};
use dive_value::Value;

use crate::core::Core;
use crate::env::{Env, Ev, OpVal, St, Sv};
use crate::error::{ErrorClass, EvalError, Result};
use crate::host::{HostControl, Interrupted};
use crate::options::Comparisons;

/// Which of `TRUE` and `FALSE` an expression may have.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Possible {
    yes: bool,
    no: bool,
}

impl Possible {
    const BOTH: Self = Self {
        yes: true,
        no: true,
    };

    const fn only(value: bool) -> Self {
        Self {
            yes: value,
            no: !value,
        }
    }

    /// `value` where `it` holds, and its opposite where `opposite` does.
    const fn from(value: bool, it: bool, opposite: bool) -> Self {
        let (yes, no) = if value {
            (it, opposite)
        } else {
            (opposite, it)
        };
        Self { yes, no }
    }

    /// Whether the expression may be `value`.
    #[must_use]
    pub const fn has(self, value: bool) -> bool {
        if value { self.yes } else { self.no }
    }

    /// Whether the expression may have a Boolean value at all.
    #[must_use]
    pub const fn any(self) -> bool {
        self.yes || self.no
    }

    const fn or(self, other: Self) -> Self {
        Self {
            yes: self.yes || other.yes,
            no: self.no || other.no,
        }
    }
}

/// The possible values of an operand, and whether nothing is known of others:
/// TLA+ leaves its value open, dive refuses to evaluate it, or the look meets a
/// limit.
#[derive(Clone, Copy, Default)]
struct Operand {
    values: Possible,
    unknown: bool,
}

impl Operand {
    const NONE: Self = Self {
        values: Possible {
            yes: false,
            no: false,
        },
        unknown: false,
    };
    const UNKNOWN: Self = Self {
        values: Possible {
            yes: false,
            no: false,
        },
        unknown: true,
    };

    const fn of(values: Possible) -> Self {
        Self {
            values,
            unknown: false,
        }
    }

    const fn not(self) -> Self {
        Self {
            values: Possible {
                yes: self.values.no,
                no: self.values.yes,
            },
            unknown: self.unknown,
        }
    }

    const fn or(self, other: Self) -> Self {
        Self {
            values: self.values.or(other.values),
            unknown: self.unknown || other.unknown,
        }
    }
}

/// The operands of a disjunction (`decides` is `TRUE`) or a conjunction
/// (`FALSE`), in the order of evaluation.
struct Chain {
    decides: bool,
    /// `decides` where one operand may decide, the opposite where all may be
    /// passed.
    values: Possible,
    unknown: bool,
}

impl Chain {
    const fn new(decides: bool) -> Self {
        Self {
            decides,
            values: Possible::only(!decides),
            unknown: false,
        }
    }

    /// Adds an operand. Whether the ones after it may be evaluated.
    fn add(&mut self, operand: Operand) -> bool {
        let decided = self.values.has(self.decides) || operand.values.has(self.decides);
        let passed = self.values.has(!self.decides) && operand.values.has(!self.decides);
        self.values = Possible::from(self.decides, decided, passed);
        self.unknown |= operand.unknown;
        operand.unknown || operand.values.has(!self.decides)
    }

    /// The result: `complete` when the last operand may have been passed.
    fn result(&self, complete: bool) -> Operand {
        let (decided, passed) = (
            self.values.has(self.decides),
            self.values.has(!self.decides),
        );
        Operand {
            values: Possible::from(self.decides, decided, complete && passed),
            unknown: complete && self.unknown,
        }
    }
}

/// The operands without a value that one second look may meet, and the times
/// it may ask whether to go on: half of what a replay of `dive check` may.
/// The look evaluates an operand again at every level above it.
const OPERANDS: u32 = 1 << 12;
const POLLS: u32 = 1 << 14;

/// The control of the evaluations of a second look. They do not count as the
/// replay's work, which decides whether it can go on after the look.
#[derive(Debug)]
struct Bounded {
    replay: Option<Arc<dyn HostControl>>,
    left: AtomicU32,
}

impl HostControl for Bounded {
    fn check(&self) -> std::result::Result<(), Interrupted> {
        let left = self.left.load(Ordering::Relaxed);
        if left == 0 {
            return Err(Interrupted::new(0));
        }
        self.left.store(left - 1, Ordering::Relaxed);
        self.stopping()
    }

    fn stopping(&self) -> std::result::Result<(), Interrupted> {
        self.replay
            .as_ref()
            .map_or(Ok(()), |replay| replay.stopping())
    }
}

impl Core {
    /// The values `e` may have, where evaluating it failed. A part that meets
    /// a limit adds none.
    ///
    /// # Errors
    /// A bug in dive.
    pub(crate) fn possible(self: &Arc<Self>, env: &Env, st: &St, e: ExprId) -> Result<Possible> {
        // What follows a failure was never evaluated: it must have no effect.
        if self.opts.comparisons != Comparisons::Tla
            || self.ir.node(e).effects.intersects(dive_ir::Effects::IMPURE)
            || self.impure_redirect()
        {
            return Ok(Possible::default());
        }
        let control = Arc::new(Bounded {
            replay: self.host.control(),
            left: AtomicU32::new(POLLS),
        });
        let Ok(token) = self.host.push_control(Some(control)) else {
            return Ok(Possible::default());
        };
        let _control = crate::host::HostControlScope {
            core: self.clone(),
            token,
            _sorts: dive_value::stop::host(self.host.clone()),
        };
        let look = Look {
            core: self,
            left: Cell::new(OPERANDS),
        };
        Ok(look.failed(env, st, e).or_else(without)?.values)
    }
}

/// One second look.
struct Look<'a> {
    core: &'a Arc<Core>,
    /// The operands without a value it may still meet.
    left: Cell<u32>,
}

impl Look<'_> {
    fn operand(&self, env: &Env, st: &St, e: ExprId) -> Result<Operand> {
        if self.left.get() == 0 {
            return Ok(Operand::UNKNOWN);
        }
        let value = self.core.eval(&mut env.clone(), st, e);
        if let Err(error) = &value {
            let stopped = error.class() == ErrorClass::Interrupted;
            let left = if stopped { 0 } else { self.left.get() - 1 };
            self.left.set(left);
        }
        match value {
            Ok(Ev::V(Value::Bool(value))) => Ok(Operand::of(Possible::only(value))),
            Ok(_) => Ok(Operand::NONE),
            // Where TLA+ leaves one equality open, no value is right.
            // One that may also fail has the same values.
            Err(error) if crate::eq3::is_open(&error) || error.is_unproven() => {
                Ok(if crate::eq3::is_undecided(&error) {
                    Operand::of(Possible::BOTH)
                } else {
                    Operand::UNKNOWN
                })
            }
            Err(error) if error.is_eval() || error.is_failing() => {
                self.failed(env, st, e).or_else(without)
            }
            Err(error) => without(error),
        }
    }

    /// The operands of `e`, whose evaluation failed. So did that of the body,
    /// where `e` is a definition, a `LET` or a label.
    fn failed(&self, env: &Env, st: &St, e: ExprId) -> Result<Operand> {
        let _depth = self.core.enter(e)?;
        match &self.core.ir.node(e).expr {
            Expr::Junction { kind, items, .. } => {
                let mut chain = Chain::new(*kind == JunctionKind::Or);
                for &item in items {
                    if !chain.add(self.operand(env, st, item)?) {
                        return Ok(chain.result(false));
                    }
                }
                Ok(chain.result(true))
            }
            Expr::Not(a) => Ok(self.operand(env, st, *a)?.not()),
            Expr::Implies(a, b) => {
                let mut chain = Chain::new(true);
                let complete = chain.add(self.operand(env, st, *a)?.not())
                    && chain.add(self.operand(env, st, *b)?);
                Ok(chain.result(complete))
            }
            Expr::Equiv(a, b) => self.equality(env, st, *a, *b),
            Expr::Builtin {
                op: BuiltinOp::Eq,
                args,
            } if let [a, b] = args[..] => self.equality(env, st, a, b),
            Expr::Builtin {
                op: BuiltinOp::Neq,
                args,
            } if let [a, b] = args[..] => Ok(self.equality(env, st, a, b)?.not()),
            Expr::If { cond, then, other } => {
                self.chosen(env, st, self.operand(env, st, *cond)?, *then, || {
                    self.operand(env, st, *other)
                })
            }
            Expr::Case { arms, other } => self.arms(env, st, arms, *other),
            Expr::Quant {
                kind: kind @ (QuantKind::Exists | QuantKind::Forall),
                bounds,
                body,
            } => self.bindings(env, st, *kind == QuantKind::Exists, bounds, *body, e),
            Expr::Let { defs, body } => {
                let mut env = env.clone();
                match self.core.bind_values(&mut env, st, defs) {
                    Ok(()) => self.failed(&env, st, *body),
                    Err(error) => without(error),
                }
            }
            Expr::Subst { bindings, body } => {
                let mut env = env.clone();
                match self.core.substituted(&env, st, bindings) {
                    Ok(dynamic) => {
                        env.dynamic = dynamic;
                        self.failed(&env, st, *body)
                    }
                    Err(error) => without(error),
                }
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.failed(env, st, *body),
            Expr::Local(local) => match self.core.slot(env, *local)?.clone() {
                Sv::Thunk(thunk) => {
                    self.failed(&self.core.captured(st, &thunk.env), st, thunk.expr)
                }
                _ => Ok(Operand::NONE),
            },
            Expr::Def(d) => self.called(env, st, self.core.redirect(*d), None, &[]),
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => self.called(env, st, self.core.redirect(*d), None, args),
            Expr::Apply { callee, args } => match self.core.op_value(env, callee) {
                Ok(OpVal::Def {
                    def,
                    parent,
                    dynamic: None,
                }) => self.called(env, st, def, parent, args),
                Ok(_) => Ok(Operand::NONE),
                Err(error) => without(error),
            },
            Expr::StepBox { action, sub } | Expr::StepAngle { action, sub } => {
                let angle = matches!(self.core.ir.node(e).expr, Expr::StepAngle { .. });
                let mut chain = Chain::new(!angle);
                let complete = chain.add(self.operand(env, st, *action)?)
                    && match self.core.same_step(&mut env.clone(), st, *sub) {
                        Ok(same) => chain.add(Operand::of(Possible::only(same != angle))),
                        Err(error) => chain.add(without(error)?),
                    };
                Ok(chain.result(complete))
            }
            _ => Ok(Operand::NONE),
        }
    }

    /// `a = b` for each pair of possible values. `b` is not reached where `a`
    /// has none.
    fn equality(&self, env: &Env, st: &St, a: ExprId, b: ExprId) -> Result<Operand> {
        let a = self.operand(env, st, a)?;
        if !a.unknown && !a.values.any() {
            return Ok(Operand::NONE);
        }
        let b = self.operand(env, st, b)?;
        let mut values = Possible::default();
        for x in [true, false] {
            for y in [true, false] {
                if a.values.has(x) && b.values.has(y) {
                    values = values.or(Possible::only(x == y));
                }
            }
        }
        Ok(Operand {
            values,
            unknown: a.unknown || b.unknown,
        })
    }

    /// `then` where `cond` may be `TRUE`, and `other` where it may be `FALSE`.
    fn chosen(
        &self,
        env: &Env,
        st: &St,
        cond: Operand,
        then: ExprId,
        other: impl FnOnce() -> Result<Operand>,
    ) -> Result<Operand> {
        let mut result = if cond.unknown {
            Operand::UNKNOWN
        } else {
            Operand::NONE
        };
        if cond.values.has(true) {
            result = result.or(self.operand(env, st, then)?);
        }
        if cond.values.has(false) {
            result = result.or(other()?);
        }
        Ok(result)
    }

    fn arms(
        &self,
        env: &Env,
        st: &St,
        arms: &[dive_ir::CaseArm],
        other: Option<ExprId>,
    ) -> Result<Operand> {
        let Some((arm, rest)) = arms.split_first() else {
            return other.map_or(Ok(Operand::NONE), |other| self.operand(env, st, other));
        };
        let guard = self.operand(env, st, arm.guard)?;
        self.chosen(env, st, guard, arm.value, || {
            self.arms(env, st, rest, other)
        })
    }

    fn bindings(
        &self,
        env: &Env,
        st: &St,
        exists: bool,
        bounds: &[dive_ir::Bound],
        body: ExprId,
        e: ExprId,
    ) -> Result<Operand> {
        if bounds.iter().any(|bound| bound.domain.is_none()) {
            return Ok(Operand::NONE);
        }
        let mut chain = Chain::new(exists);
        let mut complete = true;
        let end = self.core.for_each_hinted_context(
            &mut env.clone(),
            st,
            bounds,
            e,
            None,
            true,
            &mut |_, env| {
                complete = chain.add(self.operand(env, st, body)?);
                Ok(complete)
            },
        );
        match end {
            Ok(None) => Ok(chain.result(complete)),
            Ok(Some(_)) => Ok(chain.result(false)),
            Err(error) => Ok(without(error)?.or(chain.result(false))),
        }
    }

    /// The body of the definition `d` applied to `args`.
    fn called(
        &self,
        env: &Env,
        st: &St,
        d: dive_ir::DefId,
        parent: Option<Arc<crate::env::Frame>>,
        args: &[dive_ir::Arg],
    ) -> Result<Operand> {
        let def = self.core.ir.def(d);
        if def.std.is_some() {
            return Ok(Operand::NONE);
        }
        match self.core.callee_env(&mut env.clone(), st, d, parent, args) {
            Ok(callee) => self.failed(&callee, st, def.body),
            Err(error) => without(error),
        }
    }
}

/// An operand that `error` leaves without a value. Where dive refuses it or
/// meets a limit, no value is known.
fn without(error: EvalError) -> Result<Operand> {
    match error.class() {
        ErrorClass::Eval => Ok(Operand::NONE),
        ErrorClass::Unsupported | ErrorClass::ResourceLimit | ErrorClass::Interrupted => {
            Ok(Operand::UNKNOWN)
        }
        ErrorClass::Bug => Err(error),
    }
}
