//! TLC's Java overrides of the standard modules that expression evaluation
//! needs: `Naturals`, `Integers`, `Sequences`, `FiniteSets`, `Strings` and the
//! `TLC` module's basic operators (`tlc2/module/*.java` at tlaplus `94d0c50`).
//!
//! TLC calls an override in one of two ways (`SpecProcessor.processModuleOverrides`):
//! - a **value** override (`MethodValue`) receives its arguments evaluated, left
//!   to right. An exception it raises that is not an `EvalException` is wrapped
//!   in `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` with the Java method's signature
//!   (`MethodValue.eval`); [`Core::wrap_override`] reproduces that;
//! - an **evaluating** override (`EvaluatingValue`) receives the argument
//!   expressions.
//!
//! Operators outside this set are refused as `unsupported`, naming the
//! operator, unless the model installs an implementation (`dive-stdlib`).

#![allow(
    clippy::many_single_char_names,
    clippy::unused_self,
    reason = "short names follow the Java methods ported; helpers stay methods of the shared state like their siblings"
)]

use std::cell::RefCell;
use std::sync::{Arc, Weak};

use dive_ir::{Arg, Expr, ExprId, OpRef, OrderRead, StdKind, StdOp, StdSupport};
use dive_value::{Atom, DeferredKind, Int, IntMode, Set, SetKind, Value, print, tlc};

use crate::core::{Core, is_enumerable, java_class};
use crate::env::{Env, Ev, OpVal, St, control};
use crate::error::{Ec, EvalError, Result};

/// An evaluated argument of a value override.
pub(crate) enum StdArg {
    V(Value),
    Op(OpVal),
}

struct PermutationLimit {
    core: Weak<Core>,
    /// The entries the scope's calls may still construct.
    work: usize,
}

thread_local! {
    static PERMUTATION_LIMITS: RefCell<Vec<PermutationLimit>> = const { RefCell::new(Vec::new()) };
}

struct PermutationLimitGuard;

impl Drop for PermutationLimitGuard {
    fn drop(&mut self) {
        PERMUTATION_LIMITS.with(|limits| {
            limits.borrow_mut().pop();
        });
    }
}

impl crate::Evaluator {
    /// The refusal raised before a bounded permutation call allocates its
    /// function records.
    pub const PERMUTATION_WORK_LIMIT: &'static str = "SYMMETRY generator work limit";

    /// Bounds the number of function entries the `TLC!Permutations` calls on
    /// this evaluator may construct during `evaluate`, together: each call
    /// is sized before it allocates and spends its entries from what is
    /// left. The limit is local to this thread and ends with the closure.
    ///
    /// ```
    /// # use dive_eval::{Evaluator, St};
    /// # use dive_ir::DefId;
    /// # use dive_value::Value;
    /// # fn symmetry(ev: &Evaluator, def: DefId) -> dive_eval::Result<Value> {
    /// ev.with_permutation_work_limit(32_000_000, || ev.eval_def(def, &St::constant()))
    /// # }
    /// ```
    pub fn with_permutation_work_limit<T>(&self, work: usize, evaluate: impl FnOnce() -> T) -> T {
        PERMUTATION_LIMITS.with(|limits| {
            limits.borrow_mut().push(PermutationLimit {
                core: Arc::downgrade(&self.core),
                work,
            });
        });
        let _guard = PermutationLimitGuard;
        evaluate()
    }
}

impl Core {
    /// Spends `work` entries from every enclosing permutation limit.
    fn spend_permutation_work(&self, work: usize) {
        PERMUTATION_LIMITS.with(|limits| {
            for limit in limits.borrow_mut().iter_mut() {
                if std::ptr::eq(self, limit.core.as_ptr()) {
                    limit.work = limit.work.saturating_sub(work);
                }
            }
        });
    }

    /// The entries the enclosing permutation limits still allow, or `None`
    /// outside one.
    pub(crate) fn permutation_work_limit(&self) -> Option<usize> {
        PERMUTATION_LIMITS.with(|limits| {
            limits
                .borrow()
                .iter()
                .filter(|limit| std::ptr::eq(self, limit.core.as_ptr()))
                .map(|limit| limit.work)
                .min()
        })
    }

    /// Evaluates an application of a Java-overridden operator.
    /// `Cardinality(S) < k` and the other integer comparisons, in the
    /// default profile, where `S`'s size depends on an equality TLA+ leaves
    /// open (ADR 0172): decided when every size `S` may have gives the same
    /// answer. `None` to evaluate the comparison as usual.
    fn sized_comparison(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: StdOp,
        args: &[Arg],
    ) -> Result<Option<bool>> {
        if self.opts.comparisons != crate::options::Comparisons::Tla
            || !matches!(
                op,
                StdOp::NaturalsLt
                    | StdOp::NaturalsLeq
                    | StdOp::NaturalsGt
                    | StdOp::NaturalsGeq
                    | StdOp::IntegersLt
                    | StdOp::IntegersLeq
                    | StdOp::IntegersGt
                    | StdOp::IntegersGeq
            )
        {
            return Ok(None);
        }
        let [Arg::Expr { expr: a, .. }, Arg::Expr { expr: b, .. }] = args else {
            return Ok(None);
        };
        let mut ends = Vec::with_capacity(2);
        let mut open = None;
        for &x in [a, b] {
            match self.eval_v(env, st, x) {
                Ok(v) => {
                    let Some(i) = v.as_int().and_then(|i| i.to_i64()) else {
                        return Ok(None);
                    };
                    ends.push((i128::from(i), i128::from(i)));
                }
                Err(error) if crate::eq3::is_open(&error) => {
                    let Some(set) = self.cardinality_operand(x) else {
                        return Err(error);
                    };
                    let s = self.eval_v(env, st, set)?;
                    let Some((lo, hi)) =
                        crate::tla_cmp::size_bounds(&s, self.ctx, &|| self.loop_work())?
                    else {
                        return Err(error);
                    };
                    ends.push((i128::from(lo), i128::from(hi)));
                    open.get_or_insert(error);
                }
                Err(error) => return Err(error),
            }
        }
        let Some(error) = open else {
            return Ok(None);
        };
        let ((xl, xh), (yl, yh)) = (ends[0], ends[1]);
        let decided = match op {
            StdOp::NaturalsLt | StdOp::IntegersLt => decide(xh < yl, xl >= yh),
            StdOp::NaturalsLeq | StdOp::IntegersLeq => decide(xh <= yl, xl > yh),
            StdOp::NaturalsGt | StdOp::IntegersGt => decide(xl > yh, xh <= yl),
            _ => decide(xl >= yh, xh < yl),
        };
        decided.map(Some).ok_or(error)
    }

    /// The set `S` of an operand `Cardinality(S)`.
    fn cardinality_operand(&self, e: ExprId) -> Option<ExprId> {
        let Expr::Apply { callee, args } = self.ir.expr(e) else {
            return None;
        };
        let std = match callee {
            OpRef::Std(op) => Some(*op),
            OpRef::Def(d) => self.ir.def(self.redirect(*d)).std,
            _ => None,
        };
        match (std, args.as_ref()) {
            (Some(StdOp::FiniteSetsCardinality), [Arg::Expr { expr, .. }]) => Some(*expr),
            _ => None,
        }
    }

    pub(crate) fn eval_std(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: StdOp,
        args: &[Arg],
        e: ExprId,
    ) -> Result<Ev> {
        crate::hidden::shift::note_external(op);
        if let Some(target) = self.std_redirect_table.get(op as usize).copied().flatten() {
            let def = OpVal::Def {
                def: target,
                parent: None,
                dynamic: None,
            };
            return self.apply_op(&def, env, st, args, e);
        }
        if args.is_empty()
            && let Some(value) = self.std_value_table.get(op as usize).cloned().flatten()
        {
            return Ok(Ev::V(value));
        }
        if let Some(category) = self.opts.host_access.denied(op) {
            // Core refuses the grant too, so the message does not suggest it.
            let access = match category {
                "env" => "reads environment variables",
                "exec" => "runs a program",
                _ => "reads or writes files",
            };
            let error = EvalError::unsupported(format!(
                "{} {access}, which Core does not support",
                op.qualified_name()
            ));
            self.remember_input_refusal(&error);
            // Unconfigured trace-reader templates contain a direct unassigned
            // input-file constant. Its one pure argument is an actual native
            // undefined-constant error, not an executable I/O request. Preserve
            // TLC's soft precomputation error without running any host callback
            // or effectful argument prefix; proof admission still sees denial.
            if op.kind() == StdKind::Value
                && let [Arg::Expr { expr, .. }] = args
                && let Expr::Const(constant) = self.ir.expr(*expr)
                && self
                    .consts
                    .get(constant.index())
                    .is_some_and(Option::is_none)
            {
                self.eval_v(env, st, *expr)?;
            }
            return Err(error);
        }
        // Native TXT results share a mutable field-name array. Normalizing the
        // first record can change all later results, so a second invocation has
        // no proved representation. Refuse before either host callback or the
        // second request's argument effects, in both semantic profiles.
        if op == StdOp::IoUtilsDeserialize
            && self
                .text_input_used
                .swap(true, std::sync::atomic::Ordering::Relaxed)
        {
            let error = EvalError::unsupported(
                "subsequent TXT Deserialize requests are not implemented (shared native result-name history)",
            );
            self.remember_input_refusal(&error);
            return Err(error);
        }
        if st.control & crate::env::control::ENABLED != 0
            && matches!(
                op,
                StdOp::TlcRandomElement
                    | StdOp::RandomizationRandomSubset
                    | StdOp::RandomizationRandomSetOfSubsets
                    | StdOp::RandomizationRandomSubsetSet
            )
            && let Some(host) = self.host.get()
        {
            host.check_random_in_enabled()
                .map_err(crate::host::host_error)?;
        }
        self.host.check_native_access(op)?;
        crate::eq3::surely_reached(op)?;
        match op.kind() {
            StdKind::Value => {
                if op == StdOp::SvgPointOnLine {
                    return self.eval_svg_point(env, st, args, e);
                }
                if let Some(answer) = self.sized_comparison(env, st, op, args)? {
                    return Ok(Ev::V(Value::Bool(answer)));
                }
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(match a {
                        Arg::Expr { expr, .. } => StdArg::V(self.eval_v(env, st, *expr)?),
                        Arg::Op { op: o, .. } => {
                            let o = self.op_value(env, o)?;
                            match self.literal_body(env, st, &o)? {
                                Some(v) => StdArg::V(v),
                                None => StdArg::Op(o),
                            }
                        }
                    });
                }
                if crate::eq3::reading_active() {
                    return self.call_under_reading(env, st, op, &vals, e).map(Ev::V);
                }
                let _g = self.enter(e)?;
                self.call_value_op(env, st, op, &vals, e)
                    .map(Ev::V)
                    .map_err(|err| self.wrap_override(op, err))
            }
            StdKind::Evaluating => self
                .call_evaluating_op(env, st, op, args, e)
                .map_err(|err| self.wrap_evaluating(op, err)),
            StdKind::Callable => Err(refuse(op)),
        }
    }

    /// The value TLC passes for an operator argument whose body is a numeral
    /// or a string literal: TLC evaluates such a definition once, at
    /// start-up, and passes its value rather than an `OpValue`, so a Java
    /// method that expects an operator fails (`BagOfAll` with error 2266,
    /// `SelectSeq` and `SortSeq` with 2169, the `OpValue` parameters of the
    /// CommunityModules overrides with 2154). `TRUE`, `-1` and `1 + 1` are
    /// operator applications and are passed as operators (fixtures
    /// `tests/fixtures/op-literal` of `dive-api`).
    fn literal_body(self: &Arc<Self>, env: &mut Env, st: &St, o: &OpVal) -> Result<Option<Value>> {
        let OpVal::Def { def, .. } = o else {
            return Ok(None);
        };
        let def = self.ir.def(*def);
        if def.params.is_empty()
            || !matches!(self.ir.node(def.body).expr, Expr::Num(_) | Expr::Str(_))
        {
            return Ok(None);
        }
        self.eval_v(env, st, def.body).map(Some)
    }

    /// `MethodValue.eval`: an error that is not an `EvalException` becomes
    /// `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE`.
    pub(crate) fn wrap_override(&self, op: StdOp, err: EvalError) -> EvalError {
        // int_arg models the spreader's ClassCastException and has already
        // wrapped it; MethodValue must wrap each error only once.
        if err.passes_override() || err.ec() == Ec::JavaMethodOverride {
            return err;
        }
        let Some(sig) = java_signature(op) else {
            return EvalError::unsupported(format!(
                "an error inside {} (its Java signature is not recorded)",
                op.qualified_name()
            ));
        };
        EvalError::wrapped_override(
            op,
            format!(
                "Attempted to apply the operator overridden by the Java method\n{sig},\nbut it produced the following error:\n{}",
                err.tool_text()
            ),
            &err,
        )
    }

    /// `EvaluatingValue.eval`: every exception, an `EvalException` too, and
    /// including one raised while evaluating the arguments or the TLA+
    /// definition it falls back to, becomes
    /// `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` (fixtures `ErCmTlcGet*`). An
    /// answer that TLA+ leaves open stays one, which an operand around it may
    /// still decide.
    pub(crate) fn wrap_evaluating(&self, op: StdOp, err: EvalError) -> EvalError {
        if !err.is_eval() || crate::eq3::is_open(&err) {
            return err;
        }
        let Some(method) = evaluating_method(op) else {
            return EvalError::unsupported(format!(
                "an error inside {} (its Java signature is not recorded)",
                op.qualified_name()
            ));
        };
        let wrapped = EvalError::failed_operator(
            op,
            format!(
                "Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value {method}(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel),\nbut it produced the following error:\n{}",
                err.tool_text()
            ),
            &err,
        );
        match err.cause() {
            Some(cause) => wrapped.caused_by(cause),
            None => wrapped,
        }
    }

    /// A value override under an assumed reading: an operator with effects
    /// refuses; one that reads a value's representation runs as
    /// [`Self::per_representative`] says once the reading identifies a
    /// value its arguments hold, before the call or through a decision the
    /// call takes. Core's `stdlib::call` is the same.
    fn call_under_reading(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: StdOp,
        vals: &[StdArg],
        e: ExprId,
    ) -> Result<Value> {
        if op.impure() {
            return Err(crate::eq3::undecided(&format!(
                "{} under an assumed identification of values",
                op.qualified_name()
            )));
        }
        let identified = || {
            op.reads_representation()
                && vals.iter().any(|a| match a {
                    StdArg::V(v) => crate::eq3::identified_inside(v),
                    StdArg::Op(_) => false,
                })
        };
        if identified() {
            return self.per_representative(env, st, op, vals, e);
        }
        let before = crate::eq3::decision_count();
        let r = {
            let _g = self.enter(e)?;
            self.call_value_op(env, st, op, vals, e)
                .map_err(|err| self.wrap_override(op, err))
        };
        if crate::eq3::decision_count() > before && identified() {
            return self.per_representative(env, st, op, vals, e);
        }
        r
    }

    /// Under a reading that identifies a value `args` hold with another,
    /// `op` called once for each way of writing every class by one of its
    /// members ([`crate::eq3::representatives`]): its result when every
    /// call gives the same value under the reading, else the undecided
    /// refusal. Core's `stdlib::per_representative` is the same.
    fn per_representative(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: StdOp,
        args: &[StdArg],
        e: ExprId,
    ) -> Result<Value> {
        let refusal = || {
            crate::eq3::undecided(&format!(
                "{} under an assumed identification of values",
                op.qualified_name()
            ))
        };
        let ways = crate::eq3::representatives().ok_or_else(refusal)?;
        let mut first: Option<Value> = None;
        let mut failed: Option<EvalError> = None;
        for map in ways {
            if !dive_value::readings::charge_call() {
                return Err(refusal());
            }
            let mut written = Vec::with_capacity(args.len());
            for a in args {
                written.push(match a {
                    StdArg::V(v) => {
                        StdArg::V(crate::eq3::substitute(v, &map, self.ctx, 0).ok_or_else(refusal)?)
                    }
                    StdArg::Op(o) => StdArg::Op(o.clone()),
                });
            }
            // A call that fails under one way of writing the classes and
            // not another, fails in another class, or gives a value another
            // way does not, is not congruent. Every way failing in one class
            // is that failure, the first way's. Core's is the same.
            let r = {
                let _g = self.enter(e)?;
                match self.call_value_op(env, st, op, &written, e) {
                    Err(err) if crate::eq3::is_open(&err) => return Err(refusal()),
                    r => r,
                }
            };
            let r = match (r, &failed, &first) {
                (Ok(r), None, _) => r,
                (Err(err), None, None) => {
                    failed = Some(err);
                    continue;
                }
                (Err(err), Some(f), None) if err.class() == f.class() && err.ec() == f.ec() => {
                    continue;
                }
                _ => return Err(refusal()),
            };
            match &first {
                None => first = Some(r),
                Some(f) => {
                    let mut kernel = crate::eq3::Kernel::new(self.ctx);
                    let same = kernel.eq(f, &r).map_err(|_| refusal())?;
                    let same = match same.constant() {
                        Some(b) => b,
                        None => matches!(
                            kernel
                                .resolve(&same, "a library result")
                                .map_err(|_| refusal())?,
                            crate::eq3::Resolved::Bool(true)
                        ),
                    };
                    if !same {
                        return Err(refusal());
                    }
                }
            }
        }
        match (first, failed) {
            (Some(f), None) => Ok(f),
            (None, Some(err)) => Err(err),
            _ => Err(refusal()),
        }
    }

    /// [`Self::value_op`] where the order of the elements it reads compares
    /// only values of one kind (ADR 0172). [`StdOp::order_read`] says what it
    /// reads, for every operator. Core's `stdlib::in_order` is the same.
    fn call_value_op(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: StdOp,
        args: &[StdArg],
        e: ExprId,
    ) -> Result<Value> {
        use dive_value::sortable::SortOrder;
        let read = op.order_read();
        let (OrderRead::Elements(i)
        | OrderRead::Domain(i)
        | OrderRead::Preimages(i)
        | OrderRead::Text(i)) = read
        else {
            return self.value_op(env, st, op, args, e);
        };
        let arg = match args.get(i) {
            Some(StdArg::V(v)) if self.opts.comparisons == crate::options::Comparisons::Tla => v,
            _ => return self.value_op(env, st, op, args, e),
        };
        if !matches!(read, OrderRead::Text(_)) {
            // The operator lists a set, and that error comes first.
            let order = match arg {
                Value::Set(set) if matches!(read, OrderRead::Elements(_)) => {
                    match self.to_set_enum(arg)? {
                        None => SortOrder::Exists,
                        Some(_) if crate::mixed::of_set(set, self.ctx)? == SortOrder::Exists => {
                            SortOrder::Exists
                        }
                        Some(elems) => crate::mixed::of_elements(&elems, self.ctx)?,
                    }
                }
                _ => crate::mixed::of_argument(read, arg, self.ctx)?,
            };
            crate::mixed::require(order)?;
            return self.value_op(env, st, op, args, e);
        }
        let text = self.value_op(env, st, op, args, e)?;
        let order = crate::mixed::of_argument(read, arg, self.ctx)?;
        // Under a reading the text is open, so that `e = e` still holds for it.
        if order != SortOrder::Exists && crate::eq3::reading_active() {
            return Err(crate::eq3::undecided("the text of a set without an order"));
        }
        crate::mixed::require(order)?;
        Ok(text)
    }

    #[allow(clippy::too_many_lines, reason = "one arm per Java method")]
    fn value_op(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: StdOp,
        args: &[StdArg],
        e: ExprId,
    ) -> Result<Value> {
        crate::hidden::shift::note_external(op);
        let v = |k: usize| -> Result<&Value> {
            match args.get(k) {
                Some(StdArg::V(v)) => Ok(v),
                _ => Err(EvalError::bug(format!(
                    "{} argument {k}",
                    op.qualified_name()
                ))),
            }
        };
        let mode = self.ctx.int_mode;
        match op {
            StdOp::NaturalsNat | StdOp::IntegersNat => Ok(Value::nat(self.ctx)),
            StdOp::IntegersInt => Ok(Value::int_set(self.ctx)),
            StdOp::StringsSTRING => Ok(Value::string_set(self.ctx)),
            StdOp::NaturalsPlus | StdOp::IntegersPlus => {
                let (a, b) = self.int_args(op, v(0)?, v(1)?)?;
                integer_value(a.add(&b, mode))
            }
            StdOp::NaturalsMinus | StdOp::IntegersMinus => {
                let (a, b) = self.int_args(op, v(0)?, v(1)?)?;
                integer_value(a.sub(&b, mode))
            }
            StdOp::NaturalsTimes | StdOp::IntegersTimes => {
                let (a, b) = self.int_args(op, v(0)?, v(1)?)?;
                integer_value(a.mul(&b, mode))
            }
            StdOp::NaturalsDiv => {
                // `Naturals.Divide` rounds a negative quotient that truncates to
                // 0 up to 0, and wraps `-2147483648 \div -1` (fixture `RvNatDiv`).
                let (a, b) = self.int_args(op, v(0)?, v(1)?)?;
                integer_value(a.div_naturals(&b, mode))
            }
            StdOp::IntegersDiv => {
                let (a, b) = self.int_args(op, v(0)?, v(1)?)?;
                integer_value(a.div(&b, mode))
            }
            StdOp::NaturalsMod | StdOp::IntegersMod => {
                let (a, b) = self.int_args(op, v(0)?, v(1)?)?;
                integer_value(a.rem(&b, mode))
            }
            StdOp::NaturalsExpt | StdOp::IntegersExpt => {
                let (a, b) = self.int_args(op, v(0)?, v(1)?)?;
                integer_value(a.pow(&b, mode))
            }
            StdOp::IntegersNeg => {
                let a = self.int_arg(op, v(0)?, "")?;
                integer_value(a.neg(mode))
            }
            StdOp::NaturalsDotDot | StdOp::IntegersDotDot => {
                let (a, b) = self.int_args(op, v(0)?, v(1)?)?;
                Ok(Value::interval(a, b, self.ctx))
            }
            StdOp::NaturalsLt
            | StdOp::NaturalsLeq
            | StdOp::NaturalsGt
            | StdOp::NaturalsGeq
            | StdOp::IntegersLt
            | StdOp::IntegersLeq
            | StdOp::IntegersGt
            | StdOp::IntegersGeq => {
                let sym = match op {
                    StdOp::NaturalsLt | StdOp::IntegersLt => "<",
                    StdOp::NaturalsLeq | StdOp::IntegersLeq => "<=",
                    // `Naturals.GEQ` reports its operator as `>`.
                    StdOp::NaturalsGt | StdOp::IntegersGt | StdOp::NaturalsGeq => ">",
                    _ => ">=",
                };
                let check = |x: &Value, which: &str| -> Result<Int> {
                    x.as_int().ok_or_else(|| {
                        EvalError::eval_exception(
                            Ec::ArgumentErrorAn,
                            format!(
                                "The {which} argument of {sym} should be an integer, but instead it is:\n{}",
                                self.ppr(x)
                            ),
                        )
                    })
                };
                let a = check(v(0)?, "first")?;
                let b = check(v(1)?, "second")?;
                Ok(Value::Bool(match op {
                    StdOp::NaturalsLt | StdOp::IntegersLt => a < b,
                    StdOp::NaturalsLeq | StdOp::IntegersLeq => a <= b,
                    StdOp::NaturalsGt | StdOp::IntegersGt => a > b,
                    _ => a >= b,
                }))
            }
            StdOp::FiniteSetsCardinality => {
                let s = v(0)?;
                if !is_enumerable(s) {
                    return Err(EvalError::eval_exception(
                        Ec::ComputingCardinality,
                        format!(
                            "Attempted to compute cardinality of the value\n{}",
                            self.ppr(s)
                        ),
                    ));
                }
                let Value::Set(set) = s else {
                    return Err(EvalError::bug("enumerable non-set"));
                };
                if let Some(n) = crate::tla_cmp::unbuilt_size(set, self.ctx, &|| self.loop_work())?
                {
                    return Ok(Value::int(Int::from(n)));
                }
                self.size_guard(set)?;
                if self.ctx.int_mode == IntMode::Big
                    && let Some((lo, hi)) = set.as_interval()
                {
                    // Exact past 2^64, where `size` stops.
                    if hi < lo {
                        return Ok(Value::Int(0));
                    }
                    let n = hi.sub(lo, IntMode::Big)?.add(&Int::ONE, IntMode::Big)?;
                    return Ok(Value::int(n));
                }
                if set.kind() == SetKind::Raw {
                    // Counting sorts a raw enumeration, with checks here.
                    let ctx = self.ctx;
                    let sorted = crate::tla_cmp::polled_scan(self, |proceed| {
                        set.elements_controlled(ctx, proceed).map(drop)
                    });
                    self.compared(&[s], sorted)?;
                }
                let n = self.compared(&[s], set.size(self.ctx).map_err(EvalError::from))?;
                Ok(Value::int(Int::from(n)))
            }
            StdOp::FiniteSetsIsFiniteSet => self.is_finite_set(v(0)?).map(Value::Bool),
            StdOp::SequencesSeq => Ok(Value::seq_set(v(0)?.clone(), self.ctx)),
            StdOp::SequencesLen => {
                let s = v(0)?;
                if let Value::Str(a) = s {
                    return Ok(Value::Int(i64::from(a.utf16_len())));
                }
                match self.to_tuple(s) {
                    Some(t) => Ok(Value::int(Int::from(t.len()))),
                    None => Err(self.one_arg_error("Len", "sequence", s)),
                }
            }
            StdOp::SequencesHead => {
                let s = v(0)?;
                match self.to_tuple(s) {
                    Some([]) => Err(EvalError::eval_exception(
                        Ec::ApplyEmptySeq,
                        "Attempted to apply Head to the empty sequence.",
                    )),
                    Some(t) => Ok(t[0].clone()),
                    None => Err(self.one_arg_error("Head", "sequence", s)),
                }
            }
            StdOp::SequencesTail => {
                let s = v(0)?;
                if let Value::Str(a) = s {
                    let text = a.as_str();
                    if text.is_empty() {
                        return Err(EvalError::eval_exception(
                            Ec::ApplyEmptySeq,
                            "Attempted to apply Tail to the empty sequence.",
                        ));
                    }
                    return self.substring(text, 1, usize::MAX);
                }
                match self.to_tuple(s) {
                    Some([]) => Err(EvalError::eval_exception(
                        Ec::ApplyEmptySeq,
                        "Attempted to apply Tail to the empty sequence.",
                    )),
                    Some(t) => Ok(Value::tuple(t[1..].to_vec())),
                    None => Err(self.one_arg_error("Tail", "sequence", s)),
                }
            }
            StdOp::SequencesCons => {
                let (x, s) = (v(0)?, v(1)?);
                match self.to_tuple(s) {
                    Some(t) => {
                        let mut out = Vec::with_capacity(t.len() + 1);
                        out.push(x.clone());
                        out.extend_from_slice(t);
                        Ok(Value::tuple(out))
                    }
                    None => Err(self.evaluating_error("Cons(v, s)", "sequence", s)),
                }
            }
            StdOp::SequencesAppend => {
                let (s, x) = (v(0)?, v(1)?);
                if self.opts.comparisons == crate::options::Comparisons::Tla
                    && matches!(s, Value::Str(text) if text.as_str().is_empty())
                {
                    return Ok(Value::tuple(vec![x.clone()]));
                }
                match self.to_tuple(s) {
                    Some(t) => {
                        let mut out = t.to_vec();
                        out.push(x.clone());
                        Ok(Value::tuple(out))
                    }
                    None => Err(self.evaluating_error("Append(s, v)", "sequence", s)),
                }
            }
            StdOp::SequencesConcat => {
                let (a, b) = (v(0)?, v(1)?);
                if self.opts.comparisons == crate::options::Comparisons::Tla {
                    for (string, tuple) in [(a, b), (b, a)] {
                        if let Value::Str(text) = string
                            && let Some(items) = self.to_tuple(tuple)
                        {
                            if items.is_empty() {
                                return Ok(string.clone());
                            }
                            if text.as_str().is_empty() {
                                return Ok(self.tuple_value(tuple));
                            }
                        }
                    }
                }
                if let Value::Str(x) = a {
                    let Value::Str(y) = b else {
                        return Err(self.evaluating_error("t \\o s", "string", b));
                    };
                    let bytes = x.as_str().len() + y.as_str().len();
                    if bytes >= dive_value::LARGE_ALLOCATION {
                        self.stop_point()?;
                        dive_value::text_room(bytes as u64)?;
                    }
                    return Ok(Value::string(
                        &self.names,
                        &format!("{}{}", x.as_str(), y.as_str()),
                    ));
                }
                let Some(t1) = self.to_tuple(a) else {
                    return Err(self.evaluating_error("s \\o t", "sequence", a));
                };
                let Some(t2) = self.to_tuple(b) else {
                    return Err(self.evaluating_error("t \\o s", "sequence", b));
                };
                if t1.is_empty() {
                    return Ok(self.tuple_value(b));
                }
                if t2.is_empty() {
                    return Ok(self.tuple_value(a));
                }
                let bytes = (t1.len() + t2.len()) * std::mem::size_of::<Value>();
                if bytes >= dive_value::LARGE_ALLOCATION {
                    self.stop_point()?;
                    dive_value::sequence_room(bytes as u64)?;
                }
                let mut out = Vec::with_capacity(t1.len() + t2.len());
                out.extend_from_slice(t1);
                out.extend_from_slice(t2);
                Ok(Value::tuple(out))
            }
            StdOp::SequencesSubSeq => self.sub_seq(v(0)?, v(1)?, v(2)?),
            StdOp::SequencesSelectSeq => {
                let s = v(0)?;
                let Some(t) = self.to_tuple(s) else {
                    return Err(self.arg_error("first", "SelectSeq", "sequence", s));
                };
                if t.is_empty() {
                    return Ok(Value::tuple(Vec::new()));
                }
                let Some(StdArg::Op(test)) = args.get(1) else {
                    return Err(match args.get(1) {
                        Some(StdArg::V(x)) => self.arg_error("second", "SelectSeq", "operator", x),
                        _ => EvalError::bug("SelectSeq arity"),
                    });
                };
                let mut out = Vec::new();
                for x in t {
                    match self.apply_op_values(env, st, test, std::slice::from_ref(x), e)? {
                        Value::Bool(true) => out.push(x.clone()),
                        Value::Bool(false) => {}
                        r => {
                            // The pinned TLC reports "operator" and the result here.
                            return Err(self.arg_error("second", "SelectSeq", "operator", &r));
                        }
                    }
                }
                Ok(Value::tuple(out))
            }
            StdOp::TlcPrint => {
                let (a, b) = (v(0)?, v(1)?);
                let text = format!(
                    "{}  {}",
                    self.print_normalized(a)?,
                    self.print_normalized(b)?
                );
                self.print_event(text)?;
                Ok(b.clone())
            }
            StdOp::TlcPrintT => {
                let a = v(0)?;
                let text = self.print_normalized(a)?;
                self.print_event(text)?;
                Ok(Value::TRUE)
            }
            StdOp::TlcToString => {
                let value = v(0)?;
                let text = crate::tla_cmp::stoppable(self, || {
                    Ok(match self.opts.comparisons {
                        crate::options::Comparisons::Tlc => print::to_tlc_string(value, self.ctx)?,
                        // `""` and `<<>>` are one value, so they have one text.
                        crate::options::Comparisons::Tla => print::to_tlc_string(
                            &print::empty_string_as_sequence(value, self.ctx)?,
                            self.ctx,
                        )?,
                    })
                })?;
                Ok(Value::string(&self.names, &text))
            }
            StdOp::TlcAssert => {
                let (a, b) = (v(0)?, v(1)?);
                if matches!(a, Value::Bool(true)) {
                    return Ok(a.clone());
                }
                Err(EvalError::eval_exception(
                    Ec::AssertFailed,
                    format!(
                        "The first argument of Assert evaluated to FALSE; the second argument was:\n{}",
                        self.ppr(b)
                    ),
                ))
            }
            StdOp::TlcMakeFcn => {
                let mut key = v(0)?.clone();
                if self.opts.comparisons == crate::options::Comparisons::Tla {
                    // A key that is an unbuilt literal (ADR 0172 rule 1) is
                    // built: `{TRUE, 1} :> 7` has one point whose identity
                    // the readings settle. Core's `:>` is the same.
                    if let Value::Set(s) = &key
                        && crate::tla_cmp::is_unbuilt(&key)
                    {
                        key = crate::tla_cmp::built(s, self.ctx)?;
                    }
                    key.require_materialized(self.ctx)?;
                }
                Ok(Value::fcn(vec![(key, v(1)?.clone())], self.ctx)?)
            }
            StdOp::TlcCombineFcn => self.combine_fcn(v(0)?, v(1)?),
            StdOp::TlcSortSeq => {
                let s = v(0)?;
                let Some(t) = self.to_tuple(s) else {
                    return Err(self.arg_error("first", "SortSeq", "natural number", s));
                };
                let Some(StdArg::Op(cmp)) = args.get(1) else {
                    return Err(match args.get(1) {
                        Some(StdArg::V(x)) => self.arg_error("second", "SortSeq", "operator", x),
                        _ => EvalError::bug("SortSeq arity"),
                    });
                };
                if t.is_empty() {
                    return Ok(self.tuple_value(s));
                }
                // TLC's insertion sort (`TLC.SortSeq`).
                let mut out: Vec<Value> = vec![t[0].clone()];
                for x in &t[1..] {
                    let mut j = out.len();
                    out.push(x.clone());
                    loop {
                        let r = self.apply_op_values(
                            env,
                            st,
                            cmp,
                            &[x.clone(), out[j - 1].clone()],
                            e,
                        )?;
                        let Value::Bool(less) = r else {
                            // The pinned TLC reports "operator" and the result here.
                            return Err(self.arg_error("second", "SortSeq", "operator", &r));
                        };
                        if !less {
                            break;
                        }
                        out[j] = out[j - 1].clone();
                        j -= 1;
                        if j == 0 {
                            break;
                        }
                    }
                    out[j] = x.clone();
                }
                Ok(Value::tuple(out))
            }
            StdOp::TlcPermutations => self.permutations(v(0)?),
            StdOp::TlcTLCSet => {
                let (key, value) = (v(0)?, v(1)?);
                if st.is(control::PRECOMPUTE) {
                    self.startup_register_write(key, value)?;
                    return Ok(Value::TRUE);
                }
                self.tlc_set(key, value)
            }
            StdOp::TlcRandomElement
            | StdOp::RandomizationRandomSubset
            | StdOp::RandomizationRandomSetOfSubsets => {
                let vals: Vec<Value> = (0..args.len())
                    .map(|k| v(k).cloned())
                    .collect::<Result<_>>()?;
                self.call_random(env, st, op, &vals, e)
            }
            StdOp::JsonToJson => self.to_json(v(0)?, e),
            StdOp::IoUtilsIOEnv => self.observed_input(self.io_environment()),
            StdOp::TlcJavaTime => self.java_time(),
            StdOp::JsonToJsonArray | StdOp::JsonToJsonObject => {
                Err(EvalError::unsupported(format!(
                    "{} (representation-dependent array/object conversion)",
                    op.qualified_name()
                )))
            }
            _ => match self.call_ext(env, st, op, args, e) {
                Some(r) => r,
                None => Err(refuse(op)),
            },
        }
    }

    fn call_evaluating_op(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: StdOp,
        args: &[Arg],
        e: ExprId,
    ) -> Result<Ev> {
        match op {
            StdOp::IoUtilsDeserialize => self
                .observed_input(self.io_text_deserialize(env, st, args, e))
                .map(Ev::V),
            StdOp::TlcTLCEval => {
                // `TLCEval.tlcEval`: evaluates the argument and converts lazy sets
                // and functions to their explicit forms.
                let Some(Arg::Expr { expr, .. }) = args.first() else {
                    return Err(EvalError::bug("TLCEval arity"));
                };
                let ev = self.eval(env, st, *expr)?;
                if matches!(&ev, Ev::V(v) if crate::tla_cmp::stays_unbuilt(v)) {
                    // A set of values TLA+ does not compare is still that set.
                    return Ok(ev);
                }
                let v = self.force_fcn(ev)?;
                self.tlc_eval_convert(v).map(Ev::V)
            }
            StdOp::TlcTLCGet => self.tlc_get(env, st, args, e),
            StdOp::SequencesExtReplaceFirstSubSeq | StdOp::SequencesExtReplaceAllSubSeqs => {
                self.replace_sub_seq(env, st, op, args, e)
            }
            _ => Err(refuse(op)),
        }
    }

    /// `TLCEval.convert`: `toSetEnum`, else `toFcnRcd`, else the value.
    fn tlc_eval_convert(&self, v: Value) -> Result<Value> {
        if let Value::Set(s) = &v {
            if matches!(
                s.kind(),
                SetKind::Nat | SetKind::Int | SetKind::Strings | SetKind::Seq
            ) {
                return Ok(v);
            }
            if matches!(s.kind(), SetKind::Enum | SetKind::Raw) {
                return Ok(v);
            }
            let elems = s.elements(self.ctx)?;
            return self.filtered_set(elems.to_vec());
        }
        Ok(v)
    }

    /// Applies an operator value to already evaluated arguments (`OpValue.eval`
    /// from a Java override).
    pub(crate) fn apply_op_values(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: &OpVal,
        vals: &[Value],
        e: ExprId,
    ) -> Result<Value> {
        match op {
            OpVal::Def {
                def,
                parent,
                dynamic,
            } => {
                let d = self.ir.def(*def);
                if let Some(s) = d.std {
                    crate::eq3::surely_reached(s)?;
                    let args: Vec<StdArg> = vals.iter().cloned().map(StdArg::V).collect();
                    return self
                        .call_value_op(env, st, s, &args, e)
                        .map_err(|err| self.wrap_override(s, err));
                }
                if vals.len() != d.params.len() {
                    return Err(EvalError::unsupported(format!(
                        "operator {} applied by a Java override to {} arguments",
                        d.name,
                        vals.len()
                    )));
                }
                let parent = match d.scope {
                    dive_ir::DefScope::Local { .. } | dive_ir::DefScope::Inline { .. } => {
                        parent.clone()
                    }
                    _ => None,
                };
                let dynamic = match dynamic {
                    Some(passed) => self.op_dynamic(st, &env.dynamic, passed),
                    None => env.dynamic.clone(),
                };
                let mut callee = Env::new(*def, d.depth, d.frame.len(), parent, dynamic);
                for (i, x) in vals.iter().enumerate() {
                    callee.bind(i, crate::env::Sv::Val(x.clone()));
                }
                let _g = self.enter(e)?;
                let r = self.eval(
                    &mut callee,
                    &St {
                        // Native overrides invoke callbacks synchronously in
                        // their creation state/context. OpLambdaValue restores
                        // ENABLED from that context after EvalControl.Clear;
                        // its primed lookup must keep the INSTANCE cutoff.
                        control: st.control
                            & (crate::env::control::ENABLED | crate::env::control::INITIAL_QUERY),
                        ..st.clone()
                    },
                    d.body,
                )?;
                self.force_fcn(r)
            }
            OpVal::Std(s) => {
                crate::eq3::surely_reached(*s)?;
                let args: Vec<StdArg> = vals.iter().cloned().map(StdArg::V).collect();
                self.call_value_op(env, st, *s, &args, e)
                    .map_err(|err| self.wrap_override(*s, err))
            }
            _ => Err(EvalError::unsupported(
                "a built-in or constant operator passed to a Java override",
            )),
        }
    }

    // -----------------------------------------------------------------------------
    // Helpers
    // -----------------------------------------------------------------------------

    /// The integer arguments of an override declared `(IntValue, IntValue)`;
    /// a non-integer makes the method handle's spreader throw a
    /// `ClassCastException`, which `MethodValue` wraps.
    fn int_args(&self, op: StdOp, a: &Value, b: &Value) -> Result<(Int, Int)> {
        Ok((
            self.int_arg(op, a, "first ")?,
            self.int_arg(op, b, "second ")?,
        ))
    }

    /// `a`, the `which` argument of `op`, as an integer.
    fn int_arg(&self, op: StdOp, a: &Value, which: &str) -> Result<Int> {
        a.as_int().ok_or_else(|| {
            let class = java_class(a);
            let msg = format!(
                "Cannot cast tlc2.value.impl.{class} to tlc2.value.impl.IntValue"
            );
            match java_signature(op) {
                Some(sig) => EvalError::coded(
                    Ec::JavaMethodOverride,
                    format!(
                        "The {which}argument of {} should be an integer, but instead it is:\n{}",
                        crate::error::operator_name(op),
                        self.ppr(a)
                    ),
                )
                .with_tlc_text(format!(
                    "Attempted to apply the operator overridden by the Java method\n{sig},\nbut it produced the following error:\n{msg}"
                )),
                None => EvalError::unsupported(format!("a non-integer argument to {}", op.qualified_name())),
            }
        })
    }

    /// `Value.toTuple()`: a tuple, or a function with domain `1..n`.
    pub(crate) fn to_tuple<'a>(&self, v: &'a Value) -> Option<&'a [Value]> {
        match v {
            Value::Fcn(f) => f.as_tuple(),
            _ => None,
        }
    }

    /// The `TupleValue` TLC returns for a value it converted with `toTuple`.
    fn tuple_value(&self, v: &Value) -> Value {
        match v {
            Value::Fcn(f) if !f.is_tuple_literal() => {
                Value::tuple(f.as_tuple().map(<[Value]>::to_vec).unwrap_or_default())
            }
            other => other.clone(),
        }
    }

    pub(crate) fn one_arg_error(&self, op: &str, what: &str, v: &Value) -> EvalError {
        EvalError::eval_exception(
            Ec::OneArgumentError,
            format!(
                "The argument of {op} should be a {what}, but instead it is:\n{}",
                self.ppr(v)
            ),
        )
    }

    pub(crate) fn arg_error(&self, which: &str, op: &str, what: &str, v: &Value) -> EvalError {
        EvalError::eval_exception(
            Ec::ArgumentError,
            format!(
                "The {which} argument of {op} should be a {what}, but instead it is:\n{}",
                self.ppr(v)
            ),
        )
    }

    fn evaluating_error(&self, form: &str, what: &str, v: &Value) -> EvalError {
        EvalError::eval_exception(
            Ec::ModuleEvaluating,
            format!(
                "Evaluating an expression of the form {form} when s is not a {what}:\n{}",
                self.ppr(v)
            ),
        )
    }

    /// Applies the run's fallible output policy after normal Print rendering.
    fn print_event(&self, text: String) -> Result<()> {
        let emit = self.host.get().map_or(Ok(true), |host| {
            host.print_output(&text).map_err(crate::host::host_error)
        })?;
        if emit {
            self.print(text);
        } else {
            // A quiet replay still evaluated the actual Print operation.
            self.printed
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
        Ok(())
    }

    /// `Print`'s rendering: a deep-normalized copy, pretty-printed.
    fn print_normalized(&self, v: &Value) -> Result<String> {
        crate::tla_cmp::stoppable(self, || Ok(print::print_value(v, self.ctx)?))
    }

    /// The UTF-16 units `begin..end` of `text`, as Java's `substring`.
    fn substring(&self, text: &str, begin: usize, end: usize) -> Result<Value> {
        dive_value::utf16_substring(text, begin, end)
            .map(|part| Value::string(&self.names, part))
            .ok_or_else(|| EvalError::unsupported(dive_value::SPLIT_CHARACTER))
    }

    /// `Sequences.SubSeq`.
    fn sub_seq(&self, s: &Value, m: &Value, n: &Value) -> Result<Value> {
        let string = match s {
            Value::Str(a) => Some(a.as_str().to_owned()),
            _ => None,
        };
        let tuple = if string.is_some() {
            None
        } else {
            self.to_tuple(s)
        };
        if string.is_none() && tuple.is_none() {
            return Err(self.arg_error("first", "SubSeq", "sequence", s));
        }
        let Some(beg) = m.as_int() else {
            return Err(self.arg_error("second", "SubSeq", "natural number", m));
        };
        let Some(end) = n.as_int() else {
            return Err(self.arg_error("third", "SubSeq", "natural number", n));
        };
        if beg > end {
            return Ok(match string {
                Some(_) => Value::string(&self.names, ""),
                None => Value::tuple(Vec::new()),
            });
        }
        let len = match (&string, tuple) {
            (Some(text), _) => i64::try_from(text.encode_utf16().count()).unwrap_or(i64::MAX),
            (None, Some(t)) => i64::try_from(t.len()).unwrap_or(i64::MAX),
            _ => 0,
        };
        let not_in_domain = |which: &str, x: &Value| {
            EvalError::eval_exception(
                Ec::ArgumentNotInDomain,
                format!(
                    "The {which} argument of SubSeq must be in the domain of its first argument:\n{}\n, but instead it is\n{}",
                    self.ppr(s),
                    self.ppr(x)
                ),
            )
        };
        let (Some(b), Some(e)) = (beg.to_i64(), end.to_i64()) else {
            return Err(not_in_domain("second", m));
        };
        if b < 1 || b > len {
            return Err(not_in_domain("second", m));
        }
        if e < 1 || e > len {
            return Err(not_in_domain("third", n));
        }
        let (bi, ei) = (
            usize::try_from(b - 1).unwrap_or(0),
            usize::try_from(e).unwrap_or(0),
        );
        match (string, tuple) {
            (Some(text), _) => self.substring(&text, bi, ei),
            (None, Some(t)) => Ok(Value::tuple(t[bi..ei].to_vec())),
            _ => Err(EvalError::bug("SubSeq")),
        }
    }

    /// `TLC.CombineFcn` (`@@`).
    fn combine_fcn(&self, f1: &Value, f2: &Value) -> Result<Value> {
        let Value::Fcn(a) = f1 else {
            return Err(self.arg_error("first", "@@", "function", f1));
        };
        let Value::Fcn(b) = f2 else {
            return Err(self.arg_error("second", "@@", "function", f2));
        };
        let mut pairs: Vec<(Value, Value)> = a.iter().map(|(d, x)| (d, x.clone())).collect();
        let n1 = pairs.len();
        for (d, x) in b.iter() {
            let mut found = false;
            for (d1, _) in &pairs[..n1] {
                if self.equals(&d, d1)? {
                    found = true;
                    break;
                }
            }
            if !found {
                pairs.push((d, x.clone()));
            }
        }
        // The assumed reading decides which arguments are one, whatever kinds
        // they are written as. TLC's constructor would compare them itself.
        if crate::eq3::reading_active()
            && let Ok(v) = crate::tla_cmp::reading_fcn(pairs.clone(), self.ctx)
        {
            return Ok(v);
        }
        match Value::fcn(pairs, self.ctx) {
            Ok(v) => Ok(v),
            Err(err) if err.kind() == dive_value::ErrorKind::Incomparable => {
                Err(EvalError::unsupported(
                    "a function built with @@ whose domain mixes values TLC cannot compare (TLC builds it unnormalized and fails only later)",
                ))
            }
            Err(err) => Err(err.into()),
        }
    }

    /// `TLC.Permutations`.
    fn permutations(&self, s: &Value) -> Result<Value> {
        let set = match s {
            Value::Set(set) if is_enumerable(s) => set,
            _ => {
                return Err(EvalError::eval_exception(
                    Ec::ApplyingToWrongValue,
                    format!(
                        "Applying Permutations to the following value,\nwhich is not a finite set:\n{}",
                        self.ppr(s)
                    ),
                ));
            }
        };
        // Every permutation has `len` entries. Size the domain before
        // enumerating it so a large interval does not allocate either.
        if let Some(limit) = self.permutation_work_limit() {
            let len = usize::try_from(set.size(self.ctx)?).ok();
            let work = len.and_then(|len| {
                (1..=len).try_fold(len, |work, factor| {
                    work.checked_mul(factor).filter(|&work| work <= limit)
                })
            });
            let Some(work) = work else {
                return Err(EvalError::resource_limit(
                    crate::Evaluator::PERMUTATION_WORK_LIMIT,
                ));
            };
            self.spend_permutation_work(work);
        }
        let elems = set.elements(self.ctx)?;
        let mut domain = elems.to_vec();
        if self.ctx.order != crate::core::TLC_ORDER {
            domain.sort_by(|a, b| a.cmp_with(b, crate::core::TLC_ORDER));
        }
        let len = domain.len();
        if len == 0 {
            return Ok(Value::set(vec![Value::tuple_fcn(Vec::new())], self.ctx)?);
        }
        let mut idx: Vec<usize> = (0..len).collect();
        let mut in_use = vec![true; len];
        let mut fcns = Vec::new();
        'done: loop {
            let pairs: Vec<(Value, Value)> = (0..len)
                .map(|i| (domain[i].clone(), domain[idx[i]].clone()))
                .collect();
            fcns.push(self.fcn_of(pairs)?);
            let mut i = len;
            loop {
                if i == 0 {
                    break 'done;
                }
                i -= 1;
                let mut found = false;
                for j in idx[i] + 1..len {
                    if !in_use[j] {
                        in_use[j] = true;
                        in_use[idx[i]] = false;
                        idx[i] = j;
                        found = true;
                        break;
                    }
                }
                if found {
                    break;
                }
                if i == 0 {
                    break 'done;
                }
                in_use[idx[i]] = false;
            }
            for slot in idx.iter_mut().skip(i + 1) {
                if let Some(k) = in_use.iter().position(|used| !used) {
                    in_use[k] = true;
                    *slot = k;
                }
            }
        }
        if self.opts.comparisons == crate::options::Comparisons::Tla {
            crate::tla_cmp::checked_set(self, fcns)
        } else {
            Ok(Value::set_raw(fcns, self.ctx))
        }
    }

    /// `FiniteSets.IsFiniteSet`: `Value.isFinite()`, class by class.
    pub(crate) fn is_finite_set(&self, v: &Value) -> Result<bool> {
        let non_set = |what: &str| {
            Err(EvalError::general(format!(
                "Attempted to check if the {what} {} is a finite set.",
                self.ppr(v)
            )))
        };
        let Value::Set(s) = v else {
            return match v {
                Value::Bool(_) => non_set("boolean"),
                Value::Int(_) | Value::BigInt(_) => non_set("integer"),
                // TLA+ makes `""` and `<<>>` one value.
                Value::Str(a)
                    if a.as_str().is_empty()
                        && self.opts.comparisons == crate::options::Comparisons::Tla =>
                {
                    Ok(true)
                }
                Value::Str(_) => non_set("string"),
                Value::Model(_) => non_set("model value"),
                _ => Ok(true),
            };
        };
        crate::tla_cmp::once(crate::tla_cmp::FINITE, v, || self.is_finite_built(s))
    }

    /// [`Self::is_finite_set`] of a set.
    fn is_finite_built(&self, s: &Set) -> Result<bool> {
        // An unbuilt literal (ADR 0172 rule 1) is finite whatever its
        // identity, and so under every reading of it, as in Core.
        if crate::tla_cmp::unbuilt_raw(s).is_some() {
            return Ok(true);
        }
        // The operands decide without an element: a union is finite where
        // both are, an intersection where either is and a difference where
        // the first is, and only there when the second is finite. Other lazy
        // sets are refused below.
        match crate::lazy::set_op(s) {
            Some((DeferredKind::Cup, a, b)) => {
                return Ok(self.is_finite_set(a)? && self.is_finite_set(b)?);
            }
            Some((DeferredKind::Cap, a, b))
                if self.is_finite_set(a)? || self.is_finite_set(b)? =>
            {
                return Ok(true);
            }
            Some((DeferredKind::Diff, a, _)) if self.is_finite_set(a)? => return Ok(true),
            Some((DeferredKind::Diff, _, b)) if self.is_finite_set(b)? => return Ok(false),
            _ => {}
        }
        let comps = self.finiteness_components(s)?;
        let finite_empty = |x: &Value| -> Result<(bool, bool)> {
            let f = self.is_finite_set(x)?;
            let e = if f { self.finiteness_empty(x)? } else { false };
            Ok((f, e))
        };
        Ok(match s.kind() {
            SetKind::Enum | SetKind::Raw | SetKind::Interval => true,
            SetKind::Nat | SetKind::Int | SetKind::Strings => false,
            SetKind::Seq => match comps.first() {
                Some((_, r)) => self.is_finite_set(r)? && self.finiteness_empty(r)?,
                None => false,
            },
            SetKind::Subset => match comps.first() {
                Some((_, b)) => self.is_finite_set(b)?,
                None => true,
            },
            SetKind::FcnSet => {
                let (Some((_, d)), Some((_, r))) = (comps.first(), comps.get(1)) else {
                    return Ok(true);
                };
                let (fd, ed) = finite_empty(d)?;
                if fd && ed {
                    return Ok(true);
                }
                let (fr, er) = finite_empty(r)?;
                if fr && (er || fd) {
                    return Ok(true);
                }
                if !fr {
                    return Ok(false);
                }
                let Value::Set(rs) = r else { return Ok(false) };
                self.counted(r, rs.size(self.ctx))? == 1
            }
            SetKind::RcdSet | SetKind::Product => {
                let mut all = true;
                for (_, c) in &comps {
                    let (f, e) = finite_empty(c)?;
                    if f {
                        if e {
                            return Ok(true);
                        }
                    } else {
                        all = false;
                    }
                }
                all
            }
            SetKind::Deferred => {
                return Err(EvalError::unsupported(
                    "IsFiniteSet of a lazily evaluated set",
                ));
            }
        })
    }

    /// An answer that had to compare the elements of `set`. TLC may never
    /// compare those of a lazy set it holds, so an error in doing so is a
    /// refusal here ([`Self::compared`]).
    fn counted<T>(&self, set: &Value, answer: dive_value::Result<T>) -> Result<T> {
        match self.compared(&[set], answer.map_err(EvalError::from)) {
            Err(error) if error.is_in_lazy_elements() => Err(EvalError::unsupported(
                "IsFiniteSet of a lazily evaluated set",
            )),
            answer => answer,
        }
    }

    /// The answer of a comparison of `values` or of their elements. An error
    /// is marked ([`EvalError::is_in_lazy_elements`]) when a value holds a lazy
    /// set. An open equality is not: the judgment is then run under each
    /// reading (ADR 0172).
    pub(crate) fn compared<T>(&self, values: &[&Value], answer: Result<T>) -> Result<T> {
        let error = match answer {
            Err(error) if error.is_eval() => error,
            answer => return answer,
        };
        if crate::eq3::is_open(&error) {
            return Err(error.in_lazy_elements(false));
        }
        let mut lazy = error.is_in_lazy_elements();
        for value in values {
            lazy = lazy || self.holds_lazy_set(value)?;
        }
        Err(error.in_lazy_elements(lazy))
    }

    /// Whether `value` is a lazy set operation or filter, or is built from
    /// one, as `SUBSET (A \cap B)`, `{A \cap B, C}` and a function on
    /// `{A \cap B}` are.
    fn holds_lazy_set(&self, value: &Value) -> Result<bool> {
        self.loop_work()?;
        crate::tla_cmp::once(crate::tla_cmp::HOLDS_LAZY, value, || {
            self.part_holds_lazy_set(value)
        })
    }

    fn part_holds_lazy_set(&self, value: &Value) -> Result<bool> {
        match value {
            Value::Set(set) => {
                if set.kind() == SetKind::Deferred && crate::tla_cmp::unbuilt_raw(set).is_none() {
                    return Ok(true);
                }
                for (_, part) in set.components() {
                    if self.holds_lazy_set(&part)? {
                        return Ok(true);
                    }
                }
                for element in set.stored_elements().unwrap_or_default() {
                    if self.holds_lazy_set(element)? {
                        return Ok(true);
                    }
                }
            }
            Value::Fcn(function) => {
                for (key, held) in function.iter() {
                    if self.holds_lazy_set(&key)? || self.holds_lazy_set(held)? {
                        return Ok(true);
                    }
                }
            }
            _ => {}
        }
        Ok(false)
    }

    /// Compound `Value.isEmpty` demand made by `IsFiniteSet`, after a true
    /// finiteness answer. Product axes retain source order, while record fields
    /// follow encounter tokens even under canonical storage. Stop at the first
    /// empty child; an empty function domain skips its range. Leaf methods retain
    /// their existing behavior,
    /// including raw-set length and user-value overrides; no set is converted.
    fn finiteness_empty(&self, value: &Value) -> Result<bool> {
        self.loop_work()?;
        crate::tla_cmp::once(crate::tla_cmp::FINITE_EMPTY, value, || {
            self.is_empty_part(value)
        })
    }

    fn is_empty_part(&self, value: &Value) -> Result<bool> {
        if let Value::Set(set) = value {
            // An unbuilt literal has an element, so asking whether it is
            // empty must not ask for its identity.
            if crate::tla_cmp::unbuilt_raw(set).is_some() {
                return Ok(false);
            }
            match crate::lazy::set_op(set) {
                Some((DeferredKind::Cup, a, b)) => {
                    return Ok(self.finiteness_empty(a)? && self.finiteness_empty(b)?);
                }
                Some((DeferredKind::Cap | DeferredKind::Diff, a, _))
                    if self.finiteness_empty(a)? =>
                {
                    return Ok(true);
                }
                _ => {}
            }
            if let Some(factors) = set.as_product() {
                for factor in factors {
                    if self.finiteness_empty(factor)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            if set.kind() == SetKind::RcdSet {
                for (_, field) in self.finiteness_components(set)? {
                    if self.finiteness_empty(&field)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            if let Some((domain, range)) = set.as_fcn_set() {
                return Ok(!self.finiteness_empty(domain)? && self.finiteness_empty(range)?);
            }
        }
        let empty = tlc::is_empty(value, self.ctx);
        match value {
            Value::Set(_) => self.counted(value, empty),
            _ => Ok(empty?),
        }
    }

    /// `SetOfRcdsValue` method order is `UniqueString.compareTo`, independent of
    /// the run's value-order setting. The model's encounter tokens remain on
    /// each `Atom` after canonical storage sorting. Validate the run mapping and
    /// sort only this private view; never reorder the receiver or intern names.
    fn finiteness_components(&self, set: &Set) -> Result<Vec<(Option<Atom>, Value)>> {
        let mut components = set.components();
        if set.kind() == SetKind::RcdSet {
            let refuse = || {
                EvalError::unsupported(
                    "IsFiniteSet record receiver method order has unproved name tokens",
                )
            };
            for (name, _) in &components {
                self.loop_work()?;
                let name = name.as_ref().ok_or_else(refuse)?;
                if self
                    .names
                    .resolve(name.tok())
                    .is_none_or(|owned| owned.as_str() != name.as_str())
                {
                    return Err(refuse());
                }
            }
            components.sort_unstable_by_key(|(name, _)| name.as_ref().map(Atom::tok));
        }
        Ok(components)
    }
}

#[cfg(test)]
#[allow(
    clippy::expect_used,
    reason = "closed receiver and token-order controls"
)]
mod finiteness_order_tests {
    use super::*;

    fn evaluator(options: crate::Options) -> crate::Evaluator {
        let analysis = dive_sema::analyze_source(
            "FiniteOrder.tla",
            "---- MODULE FiniteOrder ----\nP == TRUE\n====",
            &dive_sema::Options::default(),
        );
        let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
        let model = crate::Model::new(ir);
        model.names.intern("zephyrAxis");
        model.names.intern("amberAxis");
        crate::Evaluator::new(model, options).expect("evaluator")
    }

    #[test]
    fn both_receiver_methods_use_tokens_without_changing_storage_or_raw_aliases() {
        for options in [crate::Options::default(), crate::Options::tlc()] {
            let ev = evaluator(options);
            let core = &ev.core;
            let zephyr = core.names.get("zephyrAxis").expect("first token");
            let amber = core.names.get("amberAxis").expect("second token");
            assert!(zephyr.tok() < amber.tok());
            let empty = Value::empty_set(core.ctx);
            let scalar_first = Value::record_set(
                vec![
                    (amber.clone(), empty.clone()),
                    (zephyr.clone(), Value::Int(0)),
                ],
                core.ctx,
            )
            .expect("record set");
            assert!(
                core.is_finite_set(&scalar_first)
                    .expect_err("source finiteness demand")
                    .message()
                    .contains("integer 0 is a finite set")
            );
            assert!(
                core.finiteness_empty(&scalar_first)
                    .expect_err("source emptiness demand")
                    .message()
                    .contains("isEmpty() on value 0")
            );

            let raw = Value::set_raw(vec![Value::Int(0), Value::Bool(true)], core.ctx);
            let empty_first =
                Value::record_set(vec![(amber, raw.clone()), (zephyr, empty)], core.ctx)
                    .expect("record set");
            let receiver = empty_first.as_set().expect("set receiver");
            let first = receiver.as_rcd_set().expect("fields")[0].0.clone();
            let product = Value::product(vec![empty_first.clone(), Value::Int(0)], core.ctx);
            assert!(core.is_finite_set(&product).expect("empty factor"));
            assert!(core.finiteness_empty(&empty_first).expect("empty receiver"));
            assert_eq!(receiver.as_rcd_set().expect("original fields")[0].0, first);
            assert!(receiver.ptr_eq(empty_first.as_set().expect("same receiver")));
            assert!(raw.as_set().expect("raw alias").raw_elements().is_some());
        }
    }

    #[test]
    fn missing_or_mismatched_run_tokens_refuse_in_both_methods() {
        for options in [crate::Options::default(), crate::Options::tlc()] {
            let ev = evaluator(options);
            let foreign = dive_value::Interner::new();
            let amber = foreign.intern("amberAxis");
            let zephyr = foreign.intern("zephyrAxis");
            let receiver = Value::record_set(
                vec![
                    (amber, Value::empty_set(ev.core.ctx)),
                    (zephyr, Value::Int(0)),
                ],
                ev.core.ctx,
            )
            .expect("foreign record set");
            for error in [
                ev.core
                    .is_finite_set(&receiver)
                    .expect_err("unproved tokens"),
                ev.core
                    .finiteness_empty(&receiver)
                    .expect_err("unproved tokens"),
            ] {
                assert_eq!(error.class(), crate::ErrorClass::Unsupported);
                assert!(error.message().contains("unproved name tokens"));
            }
        }
    }
}

// Only a result of these actual integer module operations establishes their
// Overflow EvalException constructor. General value-layer overflow transport
// also includes set sizing, which supplies no such constructor provenance.
fn integer_value(result: Result<Int, dive_value::ValueError>) -> Result<Value> {
    result.map(Value::int).map_err(|error| {
        if error.kind() == dive_value::ErrorKind::Overflow {
            EvalError::eval_exception(Ec::Overflow, error.message())
        } else {
            error.into()
        }
    })
}

#[cfg(test)]
mod integer_exception_provenance {
    use super::*;
    use crate::ExceptionKind;
    use dive_value::IntMode;

    #[test]
    #[allow(
        clippy::expect_used,
        reason = "actual integer operation error controls"
    )]
    fn integer_operations_retain_overflow_constructors_without_certifying_value_errors() {
        let max = Int::Small(i64::from(i32::MAX));
        let min = Int::Small(i64::from(i32::MIN));
        let two = Int::Small(2);
        for result in [
            max.add(&Int::ONE, IntMode::Tlc),
            min.sub(&Int::ONE, IntMode::Tlc),
            max.mul(&two, IntMode::Tlc),
            min.div(&Int::Small(-1), IntMode::Tlc),
            two.pow(&Int::Small(31), IntMode::Tlc),
            min.neg(IntMode::Tlc),
        ] {
            let original = result.as_ref().expect_err("TLC arithmetic overflow");
            let error = integer_value(result.clone()).expect_err("module exception");
            assert_eq!(error.ec(), Ec::Overflow);
            assert_eq!(error.message(), original.message());
            assert_eq!(error.exception_kind(), Some(ExceptionKind::EvalException));
            // The same code and text outside an actual integer operation are
            // insufficient to prove a module exception constructor.
            assert_eq!(EvalError::from(original.clone()).exception_kind(), None);
        }
        let size_error = dive_value::ValueError::new(
            dive_value::ErrorKind::Overflow,
            "Overflow when computing the number of elements",
        );
        assert_eq!(EvalError::from(size_error).exception_kind(), None);
        assert_eq!(
            integer_value(min.div_naturals(&Int::Small(-1), IntMode::Tlc))
                .expect("Naturals division wraps"),
            Value::int(min)
        );
        assert_eq!(
            integer_value(max.add(&Int::ONE, IntMode::Big))
                .expect("default arithmetic remains unbounded"),
            Value::int(Int::Small(i64::from(i32::MAX) + 1))
        );
    }
}

/// The class and name of an evaluating override's Java method.
fn evaluating_method(op: StdOp) -> Option<&'static str> {
    Some(match op {
        StdOp::TlcTLCGet => "tlc2.module.TLCGetSet.TLCGetEval",
        StdOp::TlcTLCEval => "tlc2.module.TLCEval.tlcEval",
        StdOp::SequencesExtReplaceFirstSubSeq => "tlc2.overrides.SequencesExt.replaceFirstSubSeq",
        StdOp::SequencesExtReplaceAllSubSeqs => "tlc2.overrides.SequencesExt.replaceAllSubSeq",
        _ => return None,
    })
}

pub(crate) fn refuse(op: StdOp) -> EvalError {
    let why = match op.support() {
        StdSupport::Core => "not implemented in dive's evaluator yet",
        other => other.describe(),
    };
    EvalError::unsupported(format!("{} ({why})", op.qualified_name()))
}

/// `Method.toString()` of the Java method TLC installs, for
/// `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` messages.
#[allow(clippy::too_many_lines, reason = "a table")]
pub(crate) fn java_signature(op: StdOp) -> Option<&'static str> {
    Some(match op {
        StdOp::TlcRandomElement => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.RandomElement(tlc2.value.impl.Value)"
        }
        StdOp::NaturalsPlus => {
            "public static tlc2.value.impl.IntValue tlc2.module.Naturals.Plus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::NaturalsMinus => {
            "public static tlc2.value.impl.IntValue tlc2.module.Naturals.Minus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::NaturalsTimes => {
            "public static tlc2.value.impl.IntValue tlc2.module.Naturals.Times(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::NaturalsDotDot => {
            "public static tlc2.value.impl.IntervalValue tlc2.module.Naturals.DotDot(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::NaturalsDiv => {
            "public static tlc2.value.impl.IntValue tlc2.module.Naturals.Divide(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::NaturalsMod => {
            "public static tlc2.value.impl.IntValue tlc2.module.Naturals.Mod(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::NaturalsExpt => {
            "public static tlc2.value.impl.IntValue tlc2.module.Naturals.Expt(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::IntegersPlus => {
            "public static tlc2.value.impl.IntValue tlc2.module.Integers.Plus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::IntegersMinus => {
            "public static tlc2.value.impl.IntValue tlc2.module.Integers.Minus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::IntegersTimes => {
            "public static tlc2.value.impl.IntValue tlc2.module.Integers.Times(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::IntegersDotDot => {
            "public static tlc2.value.impl.IntervalValue tlc2.module.Integers.DotDot(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::IntegersNeg => {
            "public static tlc2.value.impl.IntValue tlc2.module.Integers.Neg(tlc2.value.impl.IntValue)"
        }
        StdOp::IntegersDiv => {
            "public static tlc2.value.impl.IntValue tlc2.module.Integers.Divide(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::IntegersMod => {
            "public static tlc2.value.impl.IntValue tlc2.module.Integers.Mod(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::IntegersExpt => {
            "public static tlc2.value.impl.IntValue tlc2.module.Integers.Expt(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        StdOp::NaturalsLt => {
            "public static tlc2.value.IBoolValue tlc2.module.Naturals.LT(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::NaturalsLeq => {
            "public static tlc2.value.IBoolValue tlc2.module.Naturals.LE(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::NaturalsGt => {
            "public static tlc2.value.IBoolValue tlc2.module.Naturals.GT(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::NaturalsGeq => {
            "public static tlc2.value.IBoolValue tlc2.module.Naturals.GEQ(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::IntegersLt => {
            "public static tlc2.value.IBoolValue tlc2.module.Integers.LT(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::IntegersLeq => {
            "public static tlc2.value.IBoolValue tlc2.module.Integers.LE(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::IntegersGt => {
            "public static tlc2.value.impl.BoolValue tlc2.module.Integers.GT(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::IntegersGeq => {
            "public static tlc2.value.IBoolValue tlc2.module.Integers.GEQ(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::FiniteSetsIsFiniteSet => {
            "public static tlc2.value.IBoolValue tlc2.module.FiniteSets.IsFiniteSet(tlc2.value.impl.Value)"
        }
        StdOp::FiniteSetsCardinality => {
            "public static tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value)"
        }
        StdOp::SequencesSeq => {
            "public static tlc2.value.impl.Value tlc2.module.Sequences.Seq(tlc2.value.impl.Value)"
        }
        StdOp::SequencesLen => {
            "public static tlc2.value.impl.IntValue tlc2.module.Sequences.Len(tlc2.value.impl.Value)"
        }
        StdOp::SequencesHead => {
            "public static tlc2.value.impl.Value tlc2.module.Sequences.Head(tlc2.value.impl.Value)"
        }
        StdOp::SequencesTail => {
            "public static tlc2.value.impl.Value tlc2.module.Sequences.Tail(tlc2.value.impl.Value)"
        }
        StdOp::SequencesCons => {
            "public static tlc2.value.impl.Value tlc2.module.Sequences.Cons(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::SequencesAppend => {
            "public static tlc2.value.impl.Value tlc2.module.Sequences.Append(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::SequencesConcat => {
            "public static tlc2.value.impl.Value tlc2.module.Sequences.Concat(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::SequencesSubSeq => {
            "public static tlc2.value.impl.Value tlc2.module.Sequences.SubSeq(tlc2.value.impl.Value,tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::SequencesSelectSeq => {
            "public static tlc2.value.impl.Value tlc2.module.Sequences.SelectSeq(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::TlcPrint => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.Print(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::TlcPrintT => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.PrintT(tlc2.value.impl.Value)"
        }
        StdOp::TlcToString => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.ToString(tlc2.value.impl.Value)"
        }
        StdOp::TlcAssert => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.Assert(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::TlcMakeFcn => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.MakeFcn(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::TlcCombineFcn => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.CombineFcn(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::TlcSortSeq => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.SortSeq(tlc2.value.impl.Value,tlc2.value.impl.Value)"
        }
        StdOp::TlcPermutations => {
            "public static tlc2.value.impl.Value tlc2.module.TLC.Permutations(tlc2.value.impl.Value)"
        }
        _ => return crate::community::java_signature(op),
    })
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "native empty argument priority control")]
mod selectseq_native_tests {
    use super::*;
    #[test]
    fn selectseq_native_empty_sequence_precedes_second_argument_shape_checks() {
        let analysis = dive_sema::analyze_source(
            "SelectEmpty.tla",
            "---- MODULE SelectEmpty ----\nP==TRUE\n====",
            &dive_sema::Options::default(),
        );
        let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
        let def = ir.root_def("P").expect("definition");
        let ev = crate::Evaluator::new(crate::Model::new(ir.clone()), crate::Options::tlc())
            .expect("evaluator");
        let mut env = ev.scope(def).expect("native scope").env;
        for args in [
            vec![StdArg::V(Value::tuple(vec![])), StdArg::V(7.into())],
            vec![
                StdArg::V(Value::tuple(vec![])),
                StdArg::Op(OpVal::Std(StdOp::SequencesLen)),
            ],
        ] {
            assert_eq!(
                ev.core
                    .call_value_op(
                        &mut env,
                        &St::constant(),
                        StdOp::SequencesSelectSeq,
                        &args,
                        ir.def(def).body
                    )
                    .expect("native empty short circuit"),
                Value::tuple(vec![])
            );
        }
    }
}

/// TRUE when `yes` holds, FALSE when `no` does, else undecided.
fn decide(yes: bool, no: bool) -> Option<bool> {
    if yes {
        Some(true)
    } else if no {
        Some(false)
    } else {
        None
    }
}
