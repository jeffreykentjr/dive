//! Standard and CommunityModules operators of the core, by TLC's override
//! table ([`dive_ir::StdOp`]).
//!
//! The compiler asks [`implements`] for a standard operator it does not
//! compile itself and emits `Node::Lib`; the evaluator evaluates
//! the arguments (normalized) and calls [`call`]. Semantics, error points
//! and error classes are `dive-eval`'s (its `community` and `std`
//! modules), which follow TLC's Java overrides. Where `dive-eval` refuses a case, so
//! does the core.
//!
//! Every operator here is pure except `Print` and `PrintT` ([`effectful`]),
//! whose calls the compiler never folds, memoizes or skips.

use dive_ir::{OrderRead, StdOp};
use dive_value::sortable::SortOrder;

use crate::eval::Machine;
use crate::node::Kind;
use crate::plan::{Code, P};
use crate::{Error, Handle, TlcClass};

mod bags;
mod community;
mod graphs;
mod higher;
mod json;
mod tlc;

/// Whether the core implements `op` here.
#[must_use]
pub fn implements(op: StdOp) -> bool {
    deferred(op)
        || bags::implements(op)
        || tlc::implements(op)
        || community::implements(op)
        || graphs::implements(op)
        || json::implements(op)
}

/// Whether a call of `op` has an effect TLC performs once per evaluation
/// (output, registers, randomness): such a call is never folded or
/// memoized. Of the operators implemented here, `Print` and `PrintT`.
#[must_use]
pub fn effectful(op: StdOp) -> bool {
    implements(op) && op.impure() && !deferred(op)
}

/// Whether `op` draws from the machine's random stream: `RandomElement` and
/// the `Randomization` operators.
#[must_use]
pub fn random_op(op: StdOp) -> bool {
    matches!(
        op,
        StdOp::TlcRandomElement
            | StdOp::RandomizationRandomSubset
            | StdOp::RandomizationRandomSetOfSubsets
            | StdOp::RandomizationRandomSubsetSet
    )
}

/// Whether `op` compiles to a call that refuses when it is evaluated, before
/// its arguments are: TLC's trace introspection (`TLCExt!Trace`,
/// `TLCExt!CounterExample`) and the `Json` and `IOUtils` operators other
/// than `ToJson`, which the core does not reproduce. A specification often guards them behind a
/// disjunct TLC evaluates only after a violation (to export the trace), so
/// refusing at compile time would refuse runs that never reach them. The
/// call never yields a value and performs no I/O, so it is neither an
/// effect nor a value a fold or memo could keep.
#[must_use]
pub(crate) fn deferred(op: StdOp) -> bool {
    matches!(op, StdOp::TlcExtTrace | StdOp::TlcExtCounterExample)
        || (matches!(op.module(), "Json" | "IOUtils")
            && !(bags::implements(op)
                || tlc::implements(op)
                || community::implements(op)
                || graphs::implements(op)
                || json::implements(op)))
}

/// The refusal of an evaluated [`deferred`] call of `op`.
#[must_use]
pub(crate) fn deferred_refusal(op: StdOp) -> Error {
    let what = if op.module() == "TLCExt" {
        "trace introspection operators"
    } else {
        "Json and IOUtils operators"
    };
    refuse(
        op,
        &format!("evaluated; {what} are not implemented (M1 core)"),
    )
}

/// Whether the core implements `op` here as an operator with operator
/// arguments (`Node::LibHo`).
#[must_use]
pub fn higher_order(op: StdOp) -> bool {
    higher::implements(op)
}

/// The arity of argument `i` of a higher-order operator when it is an
/// operator argument; `None` for a value argument.
#[must_use]
pub fn op_arity(op: StdOp, i: usize) -> Option<usize> {
    higher::op_arity(op, i)
}

/// Whether `op` takes its operator argument as TLC's `OpValue`, which TLC
/// cannot apply when the operator's body is a constant: the compiler
/// refuses such a call.
#[must_use]
pub fn takes_op_value(op: StdOp) -> bool {
    higher::takes_op_value(op)
}

/// An operator argument, compiled: its parameters' slots and its body.
#[derive(Clone, Copy, Debug)]
pub struct OpFn<'a> {
    code: &'a Code,
    params: &'a [u32],
    body: P,
}

impl<'a> OpFn<'a> {
    /// The operator whose parameters are `params` and whose body is `body`.
    #[must_use]
    pub fn new(code: &'a Code, params: &'a [u32], body: P) -> Self {
        Self { code, params, body }
    }

    /// Applies the operator to `args`, as TLC applies an operator argument
    /// from a Java override: the parameters are bound to the values, the
    /// body is evaluated (normalized), and the slots are restored.
    ///
    /// # Errors
    /// The body's evaluation errors; internal for an arity mismatch.
    pub fn apply(&self, m: &mut Machine, args: &[Handle]) -> Result<Handle, Error> {
        if args.len() != self.params.len() {
            return Err(Error::internal("an operator argument's arity"));
        }
        let saved: Vec<Handle> = self.params.iter().map(|&s| m.slot(s)).collect();
        for (&s, &v) in self.params.iter().zip(args) {
            m.set_slot(s, v);
        }
        let r = m.eval_norm(self.code, self.body);
        for (&s, &v) in self.params.iter().zip(&saved) {
            m.set_slot(s, v);
        }
        r
    }
}

/// An argument of a higher-order operator at the call.
#[derive(Clone, Copy, Debug)]
pub enum Ho<'a> {
    /// A normalized value.
    Value(Handle),
    /// An operator.
    Op(OpFn<'a>),
}

/// Calls the higher-order operator `op`.
///
/// # Errors
/// As [`call`].
pub fn call_ho(m: &mut Machine, op: StdOp, args: &[Ho<'_>]) -> Result<Handle, Error> {
    let values: Vec<Handle> = args
        .iter()
        .filter_map(|a| match a {
            Ho::Value(h) => Some(*h),
            Ho::Op(_) => None,
        })
        .collect();
    m.permuted_call(op, &values)?;
    reading_guard(m, op, &values)?;
    let value = |i: usize| match args.get(i) {
        Some(Ho::Value(h)) => Some(*h),
        _ => None,
    };
    in_order(m, op, value, |m| higher::call(m, op, args))
}

/// Under an assumed reading ([`crate::eq3::reading_active`]), the refusal
/// of a call that could observe which representative stands for a value
/// the reading identifies with another, or that has an effect: library
/// operators order their work by canonical order and print by
/// representation, and a reading's run is repeated.
fn reading_guard(m: &Machine, op: StdOp, args: &[Handle]) -> Result<(), Error> {
    if !crate::eq3::reading_active() {
        return Ok(());
    }
    if op.impure()
        || (op.reads_representation()
            && args
                .iter()
                .any(|&a| crate::eq3::identified_inside(&m.heap, a)))
    {
        let refusal = crate::eq3::undecided(&format!(
            "{} under an assumed identification of values",
            op.qualified_name()
        ));
        // The reading says nothing past an effect.
        return Err(if op.acts() {
            refusal.failing()
        } else {
            refusal
        });
    }
    Ok(())
}

/// The start of the refusal of an operator with an effect in a branch of
/// an `IF` whose condition TLA+ leaves open.
const EFFECT_IN_OPEN_BRANCH: &str = "effect-in-unspecified-branch: ";

/// Whether `e` is the refusal of an operator with an effect in a branch of
/// an `IF` whose condition TLA+ leaves open ([`call`]).
pub(crate) fn is_effect_in_open_branch(e: &Error) -> bool {
    e.kind() == crate::ErrorKind::Unsupported && e.message().starts_with(EFFECT_IN_OPEN_BRANCH)
}

/// Calls `op` on normalized arguments.
///
/// # Errors
/// TLC's evaluation error, with its class; `unsupported` for a case the
/// core does not reproduce; internal for an operator not implemented here.
pub fn call(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    if deferred(op) {
        return Err(deferred_refusal(op));
    }
    if op.impure() && m.open_branches > 0 {
        return Err(Error::unsupported(format!(
            "{EFFECT_IN_OPEN_BRANCH}{} in a branch of an IF whose condition TLA+ leaves unspecified",
            op.qualified_name()
        )));
    }
    if op.acts() && dive_value::readings::PassedOver::active() {
        return Err(
            crate::eq3::undecided(&format!("whether {} is reached", op.qualified_name())).failing(),
        );
    }
    m.permuted_call(op, args)?;
    if crate::eq3::reading_active() && !op.impure() && op.reads_representation() {
        let identified = |m: &Machine| {
            args.iter()
                .any(|&a| crate::eq3::identified_inside(&m.heap, a))
        };
        if identified(m) {
            return per_representative(m, op, args);
        }
        // A call that itself decides an atom, so that the reading then
        // identifies a value its arguments hold, ran on them as written.
        let before = crate::eq3::decision_count();
        let r = native(m, op, args);
        if crate::eq3::decision_count() > before && identified(m) {
            return per_representative(m, op, args);
        }
        return r;
    }
    reading_guard(m, op, args)?;
    native(m, op, args)
}

/// Under a reading that identifies a value `args` hold with another, `op`
/// called once for each way of writing every class by one of its members
/// ([`crate::eq3::representatives`]): its result when every call gives
/// the same value under the reading, else the undecided refusal. An
/// operator that could tell the members apart (by their order or printed
/// form) so gives a result only when that does not matter.
fn per_representative(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    let refusal = || {
        crate::eq3::undecided(&format!(
            "{} under an assumed identification of values",
            op.qualified_name()
        ))
    };
    let ways = crate::eq3::representatives().ok_or_else(refusal)?;
    let mut first: Option<Handle> = None;
    let mut failed: Option<Error> = None;
    for map in ways {
        if !dive_value::readings::charge_call() {
            return Err(refusal());
        }
        let mut written = Vec::with_capacity(args.len());
        for &a in args {
            written.push(crate::eq3::substitute(&mut m.heap, a, &map, 0).ok_or_else(refusal)?);
        }
        // A call that fails under one way of writing the classes and not
        // another, fails in another class, or gives a value another way
        // does not, is not congruent. Every way failing in one class is
        // that failure, the first way's.
        let r = match native(m, op, &written) {
            Err(e) if crate::eq3::is_open(&e) => return Err(refusal()),
            r => r,
        };
        let r = match (r, &failed, &first) {
            (Ok(r), None, _) => r,
            (Err(e), None, None) => {
                failed = Some(e);
                continue;
            }
            (Err(e), Some(f), None) if e.kind() == f.kind() && e.tlc() == f.tlc() => continue,
            _ => return Err(refusal()),
        };
        match first {
            None => first = Some(r),
            Some(f) => {
                let mut kernel = crate::eq3::Kernel::new(&m.heap);
                let same = kernel.eq(f, r).map_err(|_| refusal())?;
                if !matches!(
                    kernel
                        .resolve(&same, "a library result")
                        .map_err(|_| refusal())?,
                    crate::eq3::Resolved::Bool(true)
                ) {
                    return Err(refusal());
                }
            }
        }
    }
    match (first, failed) {
        (Some(f), None) => Ok(f),
        (None, Some(e)) => Err(e),
        _ => Err(refusal()),
    }
}

/// [`call`] past its guards.
fn native(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    in_order(m, op, |i| args.get(i).copied(), |m| dispatch(m, op, args))
}

fn dispatch(m: &mut Machine, op: StdOp, args: &[Handle]) -> Result<Handle, Error> {
    if bags::implements(op) {
        return bags::call(m, op, args);
    }
    if tlc::implements(op) {
        return tlc::call(m, op, args);
    }
    if community::implements(op) {
        return community::call(m, op, args);
    }
    if graphs::implements(op) {
        return graphs::call(m, op, args);
    }
    if json::implements(op) {
        return json::call(m, op, args);
    }
    Err(Error::internal(format!(
        "{} is not a core library operator",
        op.qualified_name()
    )))
}

/// The elements of a set TLC enumerates (`Enumerable`: not `Nat`, `Int`
/// or `Seq(S)`, and finite); `None` for any other value.
///
/// # Errors
/// `unsupported` for a set the core keeps lazy.
fn enumerable(m: &mut Machine, op: StdOp, s: Handle) -> Result<Option<Vec<Handle>>, Error> {
    let set = s.is_compound()
        && !matches!(
            m.heap.view(s).kind,
            Kind::IntFcn
                | Kind::Fcn
                | Kind::Lambda
                | Kind::BigInt
                | Kind::Nat
                | Kind::Int
                | Kind::SeqSet
        );
    if set && m.heap.holds_minus(s) {
        return Err(crate::heap::minus_enumerated());
    }
    if !set || !m.heap.is_finite(s) {
        return Ok(None);
    }
    if m.heap.is_lazy(s) {
        return Err(refuse(op, "a set the core keeps lazy"));
    }
    m.work_elements(s).map(Some)
}

/// Runs `call`, the operator `op` whose argument `i` is the value `value(i)`,
/// where the order of the elements it reads compares only values of one kind
/// (ADR 0172). [`StdOp::order_read`] says what it reads, for every operator.
fn in_order(
    m: &mut Machine,
    op: StdOp,
    value: impl Fn(usize) -> Option<Handle>,
    call: impl FnOnce(&mut Machine) -> Result<Handle, Error>,
) -> Result<Handle, Error> {
    let read = op.order_read();
    let (OrderRead::Elements(i)
    | OrderRead::Domain(i)
    | OrderRead::Preimages(i)
    | OrderRead::Text(i)) = read
    else {
        return call(m);
    };
    if m.heap.store().semantics().tlc_comparisons {
        return call(m);
    }
    let arg = value(i);
    if !matches!(read, OrderRead::Text(_)) {
        let listed = match arg {
            // The operator lists it, and that error comes first.
            Some(set)
                if matches!(read, OrderRead::Elements(_))
                    && m.heap.kind(set).is_some_and(|kind| kind != Kind::Set) =>
            {
                enumerable(m, op, set)?
            }
            _ => None,
        };
        crate::mixed::require(match listed {
            Some(elems) => crate::mixed::of_elements(&m.heap, &elems)?,
            None => crate::mixed::of_argument(&m.heap, read, arg)?,
        })?;
        return call(m);
    }
    let text = call(m)?;
    let order = crate::mixed::of_argument(&m.heap, read, arg)?;
    // Under a reading the text is open, so that `e = e` still holds for it.
    if order != SortOrder::Exists && crate::eq3::reading_active() {
        return Err(crate::eq3::undecided("the text of a set without an order"));
    }
    crate::mixed::require(order)?;
    Ok(text)
}

/// Argument `i`.
fn arg(args: &[Handle], i: usize) -> Result<Handle, Error> {
    args.get(i)
        .copied()
        .ok_or_else(|| Error::internal("missing argument"))
}

/// An `EvalException` of TLC class `code`.
fn exc(code: u32, what: impl Into<String>) -> Error {
    Error::eval_class(TlcClass::eval_exception(code), what)
}

/// `EC.TLC_MODULE_APPLYING_TO_WRONG_VALUE` (2176).
fn wrong_value(op: &str, what: &str) -> Error {
    exc(
        2176,
        format!("Applying {op} to the following value,\nwhich is not {what}:"),
    )
}

/// `EC.TLC_MODULE_ARGUMENT_ERROR` (2169).
fn arg_error(which: &str, op: &str, what: &str) -> Error {
    exc(
        2169,
        format!("The {which} argument of {op} should be a {what}, but instead it is:"),
    )
}

/// A case of `op` the core refuses, as `dive-eval` does.
fn refuse(op: StdOp, why: &str) -> Error {
    Error::unsupported(format!("{} ({why})", op.qualified_name()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [`in_order`] sees the argument whose order an operator reads: it is a
    /// value and no operator.
    #[test]
    fn an_order_is_read_from_a_value() {
        let mut readers = 0;
        for &op in StdOp::ALL {
            if let OrderRead::Elements(i)
            | OrderRead::Domain(i)
            | OrderRead::Preimages(i)
            | OrderRead::Text(i) = op.order_read()
            {
                readers += usize::from(implements(op) || higher_order(op));
                assert_eq!(op_arity(op, i), None, "{op:?} takes an operator there");
            }
        }
        assert!(readers >= 9, "{readers}");
    }
}
