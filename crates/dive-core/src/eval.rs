//! The interpreter for value nodes: a recursive
//! `match` over the plan's node array, over one flat frame per activation.

use std::sync::Arc;

use crate::Error;
use crate::compare;
use crate::handle::Handle;
use crate::heap::{Cursor, Heap, MAX_ENUMERATE};
use crate::int::{IntMode, IntOp};
use crate::memo::{MAX_KEY, Memo};
use crate::node::{Kind, View};
use crate::opts::Opts;
use crate::plan::{Arith, Bind, Cmp, Code, Fun, G, LibArg, Node, P, Quant, SetOp, StdFn, Update};
use crate::store::Store;

/// The refusal for comparing a function, or a set of functions, over an
/// unbuilt domain such as `{TRUE, 1}` (ADR 0172 rule 1): the trace validator
/// cannot check such a comparison, so Core does not report one.
const OPEN_DOMAIN_FUNCTIONS: &str =
    "comparing functions over a domain whose size TLA+ leaves unspecified";

#[path = "eval_large.rs"]
mod large;
#[path = "eval_lazy.rs"]
mod lazy;
#[path = "eval_permuted.rs"]
mod permuted;
pub use permuted::PERMUTED_ORDER;
pub(crate) use permuted::{
    Decided, FAILS_BEHIND, TOO_MANY_BEHIND, ends_anyway, holds_permuted, refusal,
};
#[path = "eval_product.rs"]
mod product;
use product::Extent;
#[path = "eval_work.rs"]
mod work;

/// Conservative call nesting bound, including argument evaluation. Refuse
/// before unbounded model recursion consumes the host interpreter's stack.
const MAX_CALL_DEPTH: usize = 64;

/// Below this many elements, membership of a compound value in an enumerated
/// set scans element hashes instead of binary-searching by canonical order:
/// one header read per element instead of a structural comparison per probe.
const SMALL_MEMBER_SCAN: usize = 16;

/// Charged units between polls of the installed [`WorkControl`]. Every
/// charge counts at least one unit, so the checkpoint runs at least once per
/// this many charges and before any charge that would carry the units since
/// the last poll to this bound. The first charge after
/// [`Machine::set_work_control`], and every charge after a refused poll,
/// polls at once.
pub const WORK_POLL_UNITS: u64 = 32;

/// Evaluation counters.
#[derive(Clone, Copy, Debug, Default)]
pub struct EvalStats {
    /// Thunks forced.
    pub forced: u64,
    /// Thunk reads answered from the cache.
    pub cached: u64,
    /// Forced thunks whose value is transient (an arena rollback must not
    /// free it while its slot holds it).
    pub transient_thunks: u64,
}

/// An optional cooperative work checkpoint. A false result only interrupts
/// the machine; the caller must classify its own actual run authority.
pub trait WorkControl: std::fmt::Debug + Send + Sync {
    /// Whether evaluation may continue.
    fn proceed(&self) -> bool;
    /// The explorer has generated every initial state and is about to expand
    /// the first one. The default does nothing.
    fn initial_states_done(&self) {}
}

/// One worker's evaluation state.
#[derive(Debug)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts about the run and the evaluation in progress"
)]
pub struct Machine {
    /// The value regions.
    pub heap: Heap,
    /// The frame stack.
    pub frame: Vec<Handle>,
    /// The base of the current frame.
    pub base: usize,
    /// The current state (`s0`).
    pub s0: Vec<Handle>,
    /// The successor buffer (`s1`); [`Handle::EMPTY`] is unassigned.
    pub s1: Vec<Handle>,
    /// Assigned variables in `s1`.
    pub assigned: usize,
    /// The strategy switches.
    pub opts: Opts,
    /// The memo tables.
    pub memo: Memo,
    /// Counters.
    pub stats: EvalStats,
    /// Whether the all-assigned shortcut runs for successors (TLC's
    /// `TLCGlobals.warn`; on in both profiles).
    pub warn: bool,
    /// Warnings 2143 raised by the generator (`UNCHANGED` of a variable
    /// already assigned another value), once per variable and site (an
    /// `ExprId` index), in the order raised.
    pub warnings: Vec<(u16, u32)>,
    /// What `Print` and `PrintT` printed, one line each, in evaluation
    /// order.
    pub printed: Vec<String>,
    deferred_print: Option<bool>,
    output_limits: Option<(usize, usize)>,
    output_used: (usize, usize),
    output_failure: Option<&'static str>,
    pub(crate) checker_access: CheckerAccess,
    /// What simulation's `TLCGet`/`TLCSet` read, with
    /// [`CheckerAccess::Simulation`].
    pub(crate) simulation: Option<SimulationAccess>,
    /// `TLCGet("diameter")` in simulation: the 1-based number of the trace
    /// being sampled in the run's seeded sequence, 0 outside a trace (TLC's
    /// `SimulationWorker.getTraceCnt`, 0 while Init is generated). The
    /// simulation driver sets it.
    pub trace_number: i64,
    /// `TLCSet("exit", TRUE)` was evaluated since the driver last took it
    /// ([`Machine::take_exit_request`]).
    exit_requested: bool,
    /// The random stream draws come from: the startup stream or the
    /// expanded state's (`random.rs`); `None` outside a search.
    pub draw: Option<Box<dyn crate::random::DrawStream>>,
    /// How many draws were made, which the engine reads to refuse a draw
    /// in a check.
    pub draws: u64,
    /// Every value drawn since the engine last reset it, in order and
    /// interned, when the engine records draws (simulation records them in
    /// the trace document for the validator); `None` records nothing.
    pub random_log: Option<Vec<Handle>>,
    /// `ENABLED` queries being evaluated, innermost last: a simulation
    /// stream refuses to draw inside one.
    pub(crate) in_enabled: u32,
    /// The running calls with lazy operands, innermost last.
    activations: Vec<Activation>,
    /// Draws members of sets a generator cannot enumerate, in simulation
    /// only (`crate::unbounded`); `None` keeps the "not enumerable" error.
    pub unbounded: Option<crate::unbounded::Unbounded>,
    /// `TLCGet("level")`: 0 in `Init`, the expanded state's level in the
    /// next-state relation and action checks, the checked state's level in
    /// state checks (initial states are level 1). The engine sets it.
    pub level: i64,
    pub(crate) conts: Vec<crate::generate::ContNode>,
    pub(crate) cvals: Vec<Handle>,
    pub(crate) saved: Vec<Handle>,
    scratch: Vec<Vec<Handle>>,
    /// The absolute frame positions of thunk slots forced to a transient,
    /// in forcing order ([`Machine::thunk_mark`]). A position at or past
    /// the frame's length names a slot that has left the frame.
    transient_slots: Vec<usize>,
    /// The last value of the parts of lazy sets, by their nodes
    /// ([`Machine::recent`]).
    recent: lazy::Recent,
    /// Branches of an `IF` whose condition TLA+ leaves open being
    /// evaluated ([`Self::open_if`]): an operator with an effect refuses
    /// there before it runs.
    pub(crate) open_branches: u32,
    pub(crate) depth: usize,
    /// Nested generator rules on the stack.
    pub(crate) gen_depth: u32,
    /// The stack address of the outermost generator rule.
    pub(crate) gen_base: usize,
    /// The stack the outermost generator rule may nest through.
    pub(crate) gen_budget: Option<usize>,
    /// Loop iterations left before evaluation gives up. Unbounded at run
    /// time; the compiler bounds it while folding constants, and an
    /// isolated optional analysis machine bounds its own speculative work.
    pub(crate) fuel: u64,
    /// Whether a site where the dive-eval evaluator prints a warning that
    /// Core does not record in [`Machine::warnings`] refuses instead
    /// ([`Machine::set_refuse_unrecorded_warnings`]).
    refuse_unrecorded_warnings: bool,
    /// Persistent handles the caller proved materialized
    /// ([`Machine::set_proven_materialized`]): the rows it loaded into
    /// `s0` and `s1`, position for position, and others.
    proven_s0: Vec<Handle>,
    proven_s1: Vec<Handle>,
    proven: Vec<Handle>,
    work_control: Option<Arc<dyn WorkControl>>,
    /// Charged units left before the next [`WorkControl`] poll, while fuel
    /// and the transient bound are unbounded ([`Machine::charge`]).
    work_countdown: u64,
    /// The same countdown while either is bounded.
    bounded_countdown: u64,
    /// Set expressions that were too large to build and were visited instead
    /// ([`Self::note_large`]).
    large: Vec<P>,
    /// Whether the question asked needs only the first elements of a set
    /// ([`Self::kept`]).
    few: bool,
    pub(crate) debugger: Option<Arc<dyn crate::debug::Observer>>,
    /// Results of calls, kept only while the compiler evaluates start-up
    /// constant definitions (see [`CallCache`]).
    pub(crate) calls: Option<CallCache>,
    /// Refuse an evaluation that depends on the order or the names of the
    /// values the run's `SYMMETRY` permutes (`eval_permuted.rs`). Off only while
    /// the compiler evaluates start-up constant definitions.
    pub(crate) test_permuted: bool,
    /// The searches of sets too large to enumerate, while the compiler
    /// evaluates a start-up definition.
    pub(crate) searches: Option<Searches>,
    /// While an element is tried ([`Machine::attempt`]), how many more may be.
    tries: Option<usize>,
    /// Whether the innermost `ENABLED` has its successor, so that a stop only
    /// ends its search ([`Machine::take_found`]).
    pub(crate) found: bool,
    /// Whether the elements being visited are in an order that a permutation
    /// can move (`eval_large.rs`).
    pub(crate) among_permuted: bool,
    /// Summaries of the stored sets this machine has unioned
    /// ([`compare::union_settled`]).
    union_memo: compare::UnionMemo,
    /// The most transient bytes an evaluation may hold
    /// ([`crate::compile::STARTUP_TRANSIENT_BYTES`] while the compiler
    /// evaluates start-up constant definitions); unbounded otherwise.
    pub(crate) transient_bound: usize,
}

/// What of a live checker `TLCGet`/`TLCSet` may read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CheckerAccess {
    /// Registers and `TLCGet("level")` (model checking).
    Full,
    /// `TLCGet("level")` only, set by a finite mode's driver.
    Level,
    /// Nothing: a finite mode without a checker context.
    Denied,
    /// Simulation's: `TLCGet` of `"level"`, `"diameter"`, `"config"` and,
    /// when the plan allows it, `"duration"`, and `TLCSet("exit", ...)`
    /// ([`SimulationAccess`]).
    Simulation,
}

/// What simulation's `TLCGet` and `TLCSet` may read (D-057).
#[derive(Debug, Clone, Copy)]
pub struct SimulationAccess {
    /// When the run started: `TLCGet("duration")` is the whole seconds since.
    pub started: std::time::Instant,
    /// Whether `TLCGet("duration")` may be read: the plan reads it only in
    /// the condition of `TLCSet("exit", ...)`
    /// ([`crate::plan::Effects::duration_outside_exit`]), where elapsed time
    /// can only choose when the run stops.
    pub duration: bool,
}

/// The results of the calls made while the compiler evaluates the pure
/// constant definitions the binder left to the core, keyed by
/// the function and the exact argument handles.
///
/// A start-up constant definition reads no state and applies no impure
/// operator (`dive_model::bind_deferring_constants` checks it through every
/// definition it reaches), so a call's result is a function of its
/// arguments: captures are passed as arguments, and a frame starts empty.
/// Equal handles are equal values while no transient they name has been
/// freed, so the table is emptied whenever the arena's reset or rollback
/// count changes; within one count a kept transient result is still live.
#[derive(Debug, Default)]
pub(crate) struct CallCache {
    revision: (u64, u64),
    results: std::collections::HashMap<Box<[u64]>, Handle>,
    key: Vec<u64>,
    /// Lookups answered from the table.
    pub(crate) hits: u64,
}

/// The most results [`CallCache`] holds before it starts again.
const CALL_CACHE_ENTRIES: usize = 1 << 16;

pub(crate) fn eval_err(what: &str) -> Error {
    Error::eval(what)
}

/// An `Assert.fail(EC.GENERAL, ...)` error the core raises exactly where
/// TLC does. Messages that begin like TLC's keep TLC's beginning, which the
/// engine's replay rule reads (`dive_runtime::classify`).
fn general(what: &str) -> Error {
    Error::eval_class(crate::TlcClass::GENERAL, what)
}

/// An `EvalException` of TLC class `code`.
fn eval_exc(code: u32, what: &str) -> Error {
    Error::eval_class(crate::TlcClass::eval_exception(code), what)
}

/// The refusal of a membership test in a `UNION` where TLC may fail.
const UNION_PART_UNTESTED: &str = "membership in a UNION where one set holds the value and another cannot be tested (--compat=tlc)";

const EMPTY_FILTER_REUSED: &str =
    "membership in an empty filtered set that an earlier use may have enumerated (--compat=tlc)";

/// `EC.TLC_MODULE_COMPUTING_CARDINALITY`: `Cardinality` of a value that is
/// not an enumerable set (`FiniteSets.Cardinality`; a function, record or
/// tuple is not `Enumerable` there either).
pub(crate) fn cardinality_error() -> Error {
    eval_exc(2181, "Attempted to compute cardinality of the value")
}

/// `EC.TLC_MODULE_ONE_ARGUMENT_ERROR`, as `SequencesHelper` raises it.
fn one_arg(op: &str, what: &str) -> Error {
    eval_exc(
        2283,
        &format!("The argument of {op} should be a {what}, but instead it is not"),
    )
}

/// A running call with lazy operands (`Node::Late`).
#[derive(Clone, Copy, Debug)]
struct Activation {
    /// The callee's frame.
    base: usize,
    /// The caller's frame, where the operands are evaluated.
    caller: usize,
    /// The `Node::Call`.
    call: P,
    /// The number of `ENABLED` queries running when the call was made, when
    /// the successor its operands read is settled for the whole call: a
    /// value read outside later queries then holds until it returns.
    settled: Option<u32>,
}

fn call_depth_limit() -> Error {
    Error::unsupported("Core recursive-call depth limit (64 activations)")
}

/// An error raised inside `Node::Spec`: an evaluation error TLC might not
/// raise, because TLC would not have evaluated the expression yet.
fn speculative(e: Error) -> Error {
    // An open result is no TLC error: the enclosing computation settles it
    // under the readings (ADR 0172).
    if e.kind() == crate::ErrorKind::Eval && !crate::eq3::is_open(&e) {
        Error::unsupported(format!(
            "an evaluation error in an expression TLC evaluates lazily, where it may not fail: {}",
            e.message()
        ))
    } else {
        e
    }
}

/// The searches, for an element that decides, of sets with more elements than
/// are enumerated.
#[derive(Debug, Default)]
pub(crate) struct Searches {
    /// How many began.
    pub(crate) begun: u32,
    /// The set of the first one, when it visited [`Opts::search_limit`]
    /// elements and none decided.
    pub(crate) first: Option<dive_value::Value>,
}

/// A `CHOOSE`, `\A` or `\E` without a domain is evaluated.
fn unbounded(kind: Quant, hint: Option<&str>) -> Error {
    let (name, form) = match kind {
        Quant::Exists => ("\\E", "\\E x \\in S: P(x)"),
        Quant::Forall => ("\\A", "\\A x \\in S: P(x)"),
        Quant::Choose => ("CHOOSE", "CHOOSE x \\in S: P(x)"),
    };
    let mut what = format!(
        "TLC attempted to evaluate an unbounded {name}.\nMake sure that the expression is of form {form}."
    );
    if let Some(hint) = hint {
        what.push('\n');
        what.push_str(hint);
    }
    general(&what)
}

/// No element satisfies a `CHOOSE`.
fn no_choice() -> Error {
    general(
        "Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.",
    )
}

fn int_of(h: Handle) -> Result<i64, Error> {
    h.as_int().ok_or_else(|| eval_err("expected an integer"))
}

fn bool_of(h: Handle) -> Result<bool, Error> {
    h.as_bool().ok_or_else(|| eval_err("expected a boolean"))
}

/// The ends of an interval value, for deciding equality and subset.
#[derive(PartialEq, Eq)]
enum RangeEnds {
    /// No elements.
    Empty,
    /// `lo..hi` with `lo <= hi`.
    Ends(num_bigint::BigInt, num_bigint::BigInt),
}

fn mk_int(v: i64) -> Result<Handle, Error> {
    Handle::int(v).ok_or_else(|| Error::unsupported("integer outside the M0 core's 61-bit range"))
}

impl Machine {
    /// The ends of an interval of any size, or `None` for a value of
    /// another kind.
    fn range_bounds(&self, h: Handle) -> Option<RangeEnds> {
        if !h.is_compound() {
            return None;
        }
        let v = self.heap.view(h);
        match v.kind {
            Kind::Interval => {
                let hi = v.data.first()?.as_int()?;
                Some(if v.lo <= hi {
                    RangeEnds::Ends(v.lo.into(), hi.into())
                } else {
                    RangeEnds::Empty
                })
            }
            Kind::BigRange => self
                .heap
                .big_range(h)
                .map(|(lo, hi)| RangeEnds::Ends(lo, hi)),
            _ => None,
        }
    }

    /// Whether `h` is an interval decided from its ends: any interval in
    /// the default profile, and under TLC comparisons only one with an end
    /// outside the inline range (inline intervals keep TLC's path there).
    fn by_ends(&self, h: Handle) -> bool {
        match self.heap.kind(h) {
            Some(Kind::BigRange) => true,
            Some(Kind::Interval) => !self.heap.store().semantics().tlc_comparisons,
            _ => false,
        }
    }

    /// `x = y` from the ends, without enumerating either, when both are
    /// intervals and one is decided from its ends.
    fn range_eq(&self, x: Handle, y: Handle) -> Option<bool> {
        if !self.by_ends(x) && !self.by_ends(y) {
            return None;
        }
        Some(self.range_bounds(x)? == self.range_bounds(y)?)
    }

    /// `a = b`. Two intervals are compared by their ends ([`Self::by_ends`]);
    /// otherwise both sides are normalized and compared.
    fn eval_eq(&mut self, code: &Code, a: P, b: P) -> Result<bool, Error> {
        if self.fuel == u64::MAX
            && let Some(equal) = self.equals_empty(code, a, b)?
        {
            return Ok(equal);
        }
        if !self.large.is_empty() && (self.large.contains(&a) || self.large.contains(&b)) {
            return self.eq_large(code, a, b, large::unlisted());
        }
        match self.eq_built(code, a, b) {
            Err(e) if e.is_too_large() => self.eq_large(code, a, b, e),
            r => r,
        }
    }

    /// [`Self::eval_eq`] from both operands' values.
    fn eq_built(&mut self, code: &Code, a: P, b: P) -> Result<bool, Error> {
        if a == b && !self.heap.store().semantics().tlc_comparisons {
            // One plan for both sides: `e = e` holds by Leibniz whatever
            // the value, even one TLA+ leaves unspecified. An error that
            // is no unspecified value stands, as when the sides compare.
            return match self.eval(code, a) {
                Ok(_) => Ok(true),
                Err(e) if crate::eq3::is_open(&e) => Ok(true),
                Err(e) => Err(e),
            };
        }
        let x0 = self.eval(code, a)?;
        let x = if self.by_ends(x0) {
            x0
        } else {
            self.norm_operand(x0)?
        };
        let y0 = self.eval(code, b)?;
        self.eq_evaluated(x0, x, y0)
    }

    /// [`Self::eval_eq`] past evaluating its operands: `x0` and `y0` as
    /// evaluated, `x` the left one as normalized before `y0` was.
    fn eq_evaluated(&mut self, x0: Handle, x: Handle, y0: Handle) -> Result<bool, Error> {
        if !self.heap.store().semantics().tlc_comparisons
            && (self.open_domain_functions(x0) || self.open_domain_functions(y0))
        {
            return Err(Error::unsupported(OPEN_DOMAIN_FUNCTIONS));
        }
        if let Some(eq) = self.range_eq(x0, y0) {
            self.charge(1)?;
            return Ok(eq);
        }
        let x = self.norm_operand(x)?;
        let y = self.norm_operand(y0)?;
        self.equals_closed(x, y)
    }

    /// Whether a subscript's values in two states are one stored value
    /// (D-062): its operands are evaluated as `=`'s are, and an error in
    /// evaluating them stands; only comparing the two values, when TLA+
    /// leaves their equality open, counts as a change, as TLC counts two
    /// states. A refusal stands too.
    fn same_state(&mut self, code: &Code, a: P, b: P) -> Result<bool, Error> {
        let x0 = self.eval(code, a)?;
        let x = if self.by_ends(x0) {
            x0
        } else {
            self.norm_operand(x0)?
        };
        let y0 = self.eval(code, b)?;
        match self.eq_evaluated(x0, x, y0) {
            Err(e) if crate::eq3::is_unspecified(&e) => Ok(false),
            r => r,
        }
    }

    /// Whether `h` is a set of functions over an unbuilt domain (ADR 0172
    /// rule 1), such as `[{TRUE, 1} -> {0}]`.
    fn open_domain_functions(&self, h: Handle) -> bool {
        h.is_compound() && {
            let v = self.heap.view(h);
            v.kind == Kind::FcnSet && self.heap.kind(v.data[0]) == Some(Kind::SetEnum)
        }
    }

    /// [`Self::work_norm`] for an equality operand, except that in the
    /// default profile an unbuilt literal (ADR 0172 rule 1) stays as
    /// written: the kernel compares it so.
    fn norm_operand(&mut self, h: Handle) -> Result<Handle, Error> {
        if self.heap.kind(h) == Some(Kind::SetEnum)
            && !self.heap.store().semantics().tlc_comparisons
        {
            return Ok(h);
        }
        self.work_norm(h)
    }

    /// [`compare::equals`], except that in the default profile a refusal
    /// for an operand holding an unbuilt literal (ADR 0172 rule 1) becomes
    /// the literal's `unspecified-value` error, which closing the operand
    /// raises.
    fn equals_closed(&mut self, x: Handle, y: Handle) -> Result<bool, Error> {
        match compare::equals(&self.heap, x, y) {
            Err(e)
                if e.kind() == crate::ErrorKind::Unsupported
                    && !self.heap.store().semantics().tlc_comparisons =>
            {
                for h in [x, y] {
                    if !holds_unbuilt(&self.heap, h) {
                        continue;
                    }
                    if let Err(open) = self.heap.close_identity_local(h)
                        && crate::eq3::is_open(&open)
                    {
                        return Err(open);
                    }
                }
                Err(e)
            }
            other => other,
        }
    }

    /// `a \subseteq b`.
    fn subseteq(&mut self, code: &Code, a: P, b: P) -> Result<Handle, Error> {
        let x = self.eval(code, a)?;
        if self.by_ends(x) {
            let y = self.eval(code, b)?;
            if let Some(sub) = self.range_subseteq(x, y) {
                self.charge(1)?;
                return Ok(Handle::bool(sub));
            }
            let x = self.work_norm(x)?;
            let elems = self.work_elements(x)?;
            self.charge(elems.len())?;
            // Each element is a strong-Kleene operand in the
            // default profile, as in `subseteq_kleene`.
            let kleene = self.kleene();
            let mut open = Open::default();
            for e in elems {
                let held = if kleene {
                    self.kleene_try(&mut open, |m| m.member(e, y))?
                } else {
                    Some(self.member(e, y)?)
                };
                // Integers are in the same order under every permutation.
                if held == Some(false) {
                    return Ok(Handle::FALSE);
                }
            }
            return open.error().map_or(Ok(Handle::TRUE), Err);
        }
        if self.kleene() {
            return self.subseteq_kleene(code, x, b);
        }
        let x = self.work_norm(x)?;
        let kept = code.kept.contains(&b);
        let set = self.unforced(code, b);
        let y = self.eval(code, b)?;
        let elems = self.work_elements(x)?;
        self.charge(elems.len())?;
        for e in elems {
            let held = if kept {
                self.member_kept(code, e, set, y)?
            } else {
                self.member(e, y)?
            };
            if !held {
                return Ok(Handle::FALSE);
            }
        }
        Ok(Handle::TRUE)
    }

    /// `x \subseteq y` from the ends for an interval `x` decided from its
    /// ends and an interval, `Nat` or `Int` `y`.
    fn range_subseteq(&self, x: Handle, y: Handle) -> Option<bool> {
        let RangeEnds::Ends(lo, hi) = self.range_bounds(x)? else {
            return Some(true);
        };
        if !y.is_compound() {
            return None;
        }
        match self.heap.view(y).kind {
            Kind::Int => Some(true),
            Kind::Nat => Some(lo >= num_bigint::BigInt::ZERO),
            _ => match self.range_bounds(y)? {
                RangeEnds::Empty => Some(false),
                RangeEnds::Ends(ylo, yhi) => Some(ylo <= lo && hi <= yhi),
            },
        }
    }

    /// The number of elements of an interval decided from its ends.
    fn range_cardinality(&mut self, h: Handle) -> Option<Handle> {
        if !self.by_ends(h) {
            return None;
        }
        let n = match self.range_bounds(h)? {
            RangeEnds::Empty => num_bigint::BigInt::ZERO,
            RangeEnds::Ends(lo, hi) => hi - lo + 1u32,
        };
        Some(self.heap.int_from_big(&n))
    }

    /// An end of `a..b`: an integer of any size. A big integer arises only
    /// in big integer mode; the refusal guards TLC's 32-bit mode.
    fn interval_end(&self, h: Handle) -> Result<Handle, Error> {
        if self.heap.kind(h) == Some(Kind::BigInt) {
            if self.heap.int_mode() == IntMode::Tlc {
                return Err(Error::unsupported(
                    "an interval bound outside the core's 61-bit range",
                ));
            }
            return Ok(h);
        }
        int_of(h).map(|_| h)
    }

    /// A machine over `store` for states of `nvars` variables.
    #[must_use]
    pub fn new(store: Arc<Store>, nvars: usize, opts: Opts, mut memo: Memo) -> Self {
        memo.set_cap(opts.memo_cap);
        memo.reserve_members(opts.memo);
        memo.reserve_member_index(opts.member_index && !store.semantics().tlc_comparisons);
        Self {
            heap: Heap::new(store, !opts.arena, !opts.delta_hash),
            frame: Vec::new(),
            base: 0,
            s0: vec![Handle::EMPTY; nvars],
            s1: vec![Handle::EMPTY; nvars],
            assigned: 0,
            opts,
            memo,
            stats: EvalStats::default(),
            warn: true,
            warnings: Vec::new(),
            printed: Vec::new(),
            deferred_print: None,
            output_limits: None,
            output_used: (0, 0),
            output_failure: None,
            checker_access: CheckerAccess::Full,
            simulation: None,
            trace_number: 0,
            exit_requested: false,
            draw: None,
            draws: 0,
            random_log: None,
            in_enabled: 0,
            activations: Vec::new(),
            unbounded: None,
            level: 0,
            conts: Vec::new(),
            cvals: Vec::new(),
            saved: Vec::new(),
            scratch: Vec::new(),
            transient_slots: Vec::new(),
            recent: lazy::Recent::default(),
            open_branches: 0,
            depth: 0,
            gen_depth: 0,
            gen_base: 0,
            gen_budget: None,
            fuel: u64::MAX,
            refuse_unrecorded_warnings: false,
            proven_s0: Vec::new(),
            proven_s1: Vec::new(),
            proven: Vec::new(),
            work_control: None,
            work_countdown: 0,
            bounded_countdown: 0,
            large: Vec::new(),
            few: false,
            debugger: None,
            calls: None,
            test_permuted: true,
            searches: None,
            tries: None,
            found: false,
            among_permuted: false,
            union_memo: compare::UnionMemo::default(),
            transient_bound: usize::MAX,
        }
    }

    /// `e` as [`speculative`] reports it. TLC evaluates the expression later,
    /// if at all, so a search in it is not the first one in TLC's order.
    pub(crate) fn ahead(&mut self, e: Error) -> Error {
        if let Some(searches) = &mut self.searches {
            searches.first = None;
        }
        speculative(e)
    }

    /// Bounds optional speculative work. Exhaustion yields unsupported and
    /// cannot be interpreted as a model verdict or a run-budget stop.
    ///
    /// ```
    /// # fn configure(machine: &mut dive_core::Machine) {
    /// machine.set_fuel(4096);
    /// # }
    /// ```
    pub fn set_fuel(&mut self, units: u64) {
        self.disarm_inline_charge();
        self.fuel = units;
        self.memo.reserve_member_index(
            units == u64::MAX
                && self.opts.member_index
                && !self.heap.store.semantics().tlc_comparisons,
        );
    }

    /// Whether a bounded machine has spent all of its fuel
    /// ([`Machine::set_fuel`]), as the last charge that failed leaves it.
    ///
    /// ```
    /// # fn inspect(machine: &dive_core::Machine) {
    /// let _ = machine.fuel_exhausted();
    /// # }
    /// ```
    #[must_use]
    pub const fn fuel_exhausted(&self) -> bool {
        self.fuel == 0
    }

    /// Makes every site where the dive-eval evaluator prints a warning that
    /// this machine does not record in [`Machine::warnings`] fail as
    /// unsupported instead: an `EXCEPT` key outside the function's domain
    /// (TLC warning 2144). An isolated optional machine sets it so that its
    /// caller can fall back to the dive-eval evaluator, which prints the
    /// warning. Ordinary machines keep TLC's unchanged-function result.
    ///
    /// ```
    /// # fn configure(machine: &mut dive_core::Machine) {
    /// machine.set_refuse_unrecorded_warnings(true);
    /// # }
    /// ```
    pub fn set_refuse_unrecorded_warnings(&mut self, enabled: bool) {
        self.refuse_unrecorded_warnings = enabled;
    }

    /// Records handles the caller proved materialized in this machine's
    /// store with [`Heap::proved_concrete`] or [`Heap::materialized_within`]:
    /// the rows `s0` and `s1` it is about to load, and `others`. It forgets
    /// the previous ones. Identity tests that require materialized operands
    /// (a `SameVars` subscript, set membership) then skip re-proving those
    /// exact handles. Only persistent compound handles are kept: persistent
    /// nodes never change, so the proof stays true. An isolated analysis
    /// machine passes the rows and constants it admitted before each
    /// evaluation.
    ///
    /// Precondition, which this method does not check: every recorded handle
    /// satisfies [`Heap::materialized_within`] in this machine's store.
    /// Recording any other handle (a lazy or symbolic set, say) makes
    /// membership binary-search a non-canonical node and can give a wrong
    /// answer. That walk has no depth limit, unlike the internal check it
    /// replaces, which declines values nested 64 deep; the skipped check
    /// would then have refused a value whose identity is nonetheless exact,
    /// so the recorded proof only answers more of the same questions.
    ///
    /// ```
    /// # fn configure(machine: &mut dive_core::Machine, row: &[dive_core::Handle]) {
    /// machine.set_proven_materialized(row, &[], []);
    /// # }
    /// ```
    pub fn set_proven_materialized(
        &mut self,
        s0: &[Handle],
        s1: &[Handle],
        others: impl IntoIterator<Item = Handle>,
    ) {
        let keep = |h: &Handle| {
            if h.is_persistent() && h.is_compound() {
                *h
            } else {
                Handle::EMPTY
            }
        };
        self.proven_s0.clear();
        self.proven_s0.extend(s0.iter().map(keep));
        self.proven_s1.clear();
        self.proven_s1.extend(s1.iter().map(keep));
        self.proven.clear();
        self.proven.extend(
            others
                .into_iter()
                .filter(|h| h.is_persistent() && h.is_compound()),
        );
    }

    /// Whether `h` is a handle the caller proved materialized
    /// ([`Machine::set_proven_materialized`]).
    fn proven(&self, h: Handle) -> bool {
        h.is_compound()
            && (self.proven_s0.contains(&h)
                || self.proven_s1.contains(&h)
                || self.proven.contains(&h))
    }

    /// Whether `h`, the value of variable `v` in `s0` (`primed`: `s1`), is
    /// the proven handle at that position, or otherwise proven.
    #[inline]
    fn proven_at(&self, v: usize, primed: bool, h: Handle) -> bool {
        let row = if primed {
            &self.proven_s1
        } else {
            &self.proven_s0
        };
        (h.is_compound() && row.get(v) == Some(&h)) || self.proven(h)
    }

    /// Installs the optional caller-owned cooperative work checkpoint.
    /// Ordinary machines have no checkpoint and unbounded fuel.
    ///
    /// ```
    /// # fn example(machine: &mut dive_core::Machine) {
    /// machine.set_work_control(None);
    /// # }
    /// ```
    pub fn set_work_control(&mut self, control: Option<Arc<dyn WorkControl>>) {
        self.heap.set_work_control(control.clone());
        self.work_control = control;
        self.work_countdown = 0;
        self.bounded_countdown = 0;
    }

    /// Installs explicit producer observation. Fresh replay/analysis machines
    /// remain unobserved unless a caller separately installs this capability.
    pub fn set_debugger(&mut self, observer: Option<Arc<dyn crate::debug::Observer>>) {
        self.debugger = observer;
    }

    /// Keeps generator continuation transients alive during one eager batch.
    ///
    /// Internal rollback calls are deferred only inside `work`; normal rollback
    /// behavior resumes before this method returns. The caller must retain any
    /// required values after their semantic demands, clear transient receivers,
    /// then roll back its enclosing batch mark. This does not persist or
    /// normalize values and must not wrap a whole search or repeated iterations.
    ///
    /// ```
    /// # fn example(machine: &mut dive_core::Machine) {
    /// let mark = machine.heap.mark();
    /// machine.with_deferred_reclamation(|_machine| ());
    /// machine.heap.rollback(mark);
    /// # }
    /// ```
    pub fn with_deferred_reclamation<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let previous = std::mem::replace(&mut self.heap.defer_reclamation, true);
        let result = work(self);
        self.heap.defer_reclamation = previous;
        result
    }

    /// Disables TLCGet/TLCSet in finite modes without a live checker context.
    /// Access refuses when reached; an untaken branch remains unevaluated.
    pub fn deny_checker_access(&mut self) {
        self.checker_access = CheckerAccess::Denied;
    }

    /// Keeps `TLCGet("level")` available in a finite mode whose driver sets
    /// [`Machine::level`] the way TLC does for that mode. Register reads and
    /// writes still refuse.
    pub fn allow_finite_level(&mut self) {
        if self.checker_access == CheckerAccess::Denied {
            self.checker_access = CheckerAccess::Level;
        }
    }

    /// Gives a simulation driver TLC's simulation `TLCGet` keys and
    /// `TLCSet("exit", ...)`; [`Machine::trace_number`] is then
    /// `TLCGet("diameter")`. Other register reads and writes still refuse.
    pub fn allow_simulation(&mut self, access: SimulationAccess) {
        if matches!(
            self.checker_access,
            CheckerAccess::Denied | CheckerAccess::Level
        ) {
            self.checker_access = CheckerAccess::Simulation;
            self.simulation = Some(access);
        }
    }

    /// Whether `TLCSet("exit", TRUE)` was evaluated since the last call,
    /// which clears it.
    pub fn take_exit_request(&mut self) -> bool {
        std::mem::take(&mut self.exit_requested)
    }

    pub(crate) fn request_exit(&mut self) {
        self.exit_requested = true;
    }

    /// Simulation's `TLCSet` refuses before its arguments are evaluated
    /// unless its key is the literal `"exit"`, so a refused register write
    /// never runs an effect in its value.
    fn check_simulation_key(
        &self,
        code: &Code,
        op: dive_ir::StdOp,
        args: &[P],
    ) -> Result<(), Error> {
        if self.checker_access != CheckerAccess::Simulation || op != dive_ir::StdOp::TlcTLCSet {
            return Ok(());
        }
        let exit = args
            .first()
            .and_then(|&key| code.nodes.get(key as usize))
            .and_then(|node| match node {
                Node::Const(h) => h.as_str_id(),
                _ => None,
            })
            .and_then(|id| self.heap.store().strings().text(id))
            .is_some_and(|text| text.as_ref() == "exit");
        if exit {
            Ok(())
        } else {
            Err(Error::unsupported(
                "native finite mode TLCGet/TLCSet host access",
            ))
        }
    }

    fn check_finite_access(&self, op: dive_ir::StdOp) -> Result<(), Error> {
        let allowed = match self.checker_access {
            CheckerAccess::Full => true,
            CheckerAccess::Level => op == dive_ir::StdOp::TlcTLCGet,
            CheckerAccess::Simulation => {
                matches!(op, dive_ir::StdOp::TlcTLCGet | dive_ir::StdOp::TlcTLCSet)
            }
            CheckerAccess::Denied => false,
        };
        // A finite mode that installed a draw stream (simulation) draws.
        let drawn = self.draw.is_some() && crate::stdlib::random_op(op);
        if !allowed
            && !drawn
            && op.impure()
            && !matches!(op, dive_ir::StdOp::TlcPrint | dive_ir::StdOp::TlcPrintT)
        {
            return Err(Error::unsupported(format!(
                "{}: native finite mode runtime effect is unsupported",
                op.qualified_name()
            )));
        }
        Ok(())
    }

    /// Bounds retained Print events and UTF-8 bytes for a finite mode.
    /// The ordinary checker leaves this unset. Rendering occurs before admission.
    pub fn set_output_limits(&mut self, events: usize, bytes: usize) {
        self.output_limits = Some((events, bytes));
    }

    /// The first output-admission limit reached by this machine.
    #[must_use]
    pub const fn output_failure(&self) -> Option<&'static str> {
        self.output_failure
    }

    /// Takes the retained Print output and the first limit it reached, and
    /// starts counting against the output limits afresh. A finite mode that
    /// buffers output per unit of work (a simulation trace) admits each
    /// unit's output in its own order.
    pub fn take_output(&mut self) -> (Vec<String>, Option<&'static str>) {
        self.output_used = (0, 0);
        (
            std::mem::take(&mut self.printed),
            self.output_failure.take(),
        )
    }

    /// Begins or ends speculative evaluation of a source with ordered output.
    /// Returns whether a print was demanded since speculation began. The caller
    /// must discard that source and run it again in commit order.
    pub fn defer_prints(&mut self, enabled: bool) -> bool {
        std::mem::replace(&mut self.deferred_print, enabled.then_some(false)) == Some(true)
    }

    pub(crate) fn print(&mut self, text: String) -> Result<(), Error> {
        if let Some(requested) = &mut self.deferred_print {
            *requested = true;
            return Err(Error::stop());
        }
        if let Some((events, bytes)) = self.output_limits {
            let total = self.output_used.1.checked_add(text.len());
            let failure = if self.output_used.0 >= events {
                Some("simulation output event bound")
            } else if total.is_none_or(|total| total > bytes) {
                Some("simulation output byte bound")
            } else {
                None
            };
            if let Some(failure) = failure {
                self.output_failure.get_or_insert(failure);
                return Err(Error::unsupported(failure));
            }
            self.output_used = (self.output_used.0 + 1, total.unwrap_or(bytes));
        }
        self.printed.push(text);
        Ok(())
    }

    /// Spends `n` units of fuel: one per element a loop visits.
    ///
    /// The inline path only counts down to the next [`WorkControl`] poll
    /// ([`WORK_POLL_UNITS`]). Its countdown is armed only while fuel and the
    /// start-up transient bound are unbounded. A machine with finite fuel and
    /// no transient bound spends its fuel inline while the poll countdown and
    /// the fuel both cover the charge, exactly as [`Machine::charge_slow`]
    /// would; every other bounded charge takes the slow path.
    #[inline]
    pub(crate) fn charge(&mut self, n: usize) -> Result<(), Error> {
        let units = (n as u64).max(1);
        if units < self.work_countdown {
            self.work_countdown -= units;
            return Ok(());
        }
        let n64 = n as u64;
        if units < self.bounded_countdown
            && self.fuel != u64::MAX
            && n64 <= self.fuel
            && self.transient_bound == usize::MAX
        {
            self.bounded_countdown -= units;
            self.fuel -= n64;
            return Ok(());
        }
        self.charge_slow(units, n)
    }

    /// The checks [`Machine::charge`] amortizes or skips: the work poll
    /// once the units since the last one reach [`WORK_POLL_UNITS`], and the
    /// start-up transient bound and finite fuel, exactly. The units left
    /// before the next poll live in `work_countdown` while the machine is
    /// unbounded and in `bounded_countdown` otherwise; at most one is
    /// nonzero. A refused poll leaves both at zero, so every later charge
    /// polls again.
    #[inline(never)]
    fn charge_slow(&mut self, units: u64, n: usize) -> Result<(), Error> {
        let left = self.work_countdown.max(self.bounded_countdown);
        self.work_countdown = 0;
        self.bounded_countdown = 0;
        if units < left {
            self.bounded_countdown = left - units;
        } else if self
            .work_control
            .as_ref()
            .is_some_and(|control| !control.proceed())
        {
            self.heap.mark_work_interrupted();
            return Err(Error::stop());
        } else {
            self.bounded_countdown = WORK_POLL_UNITS;
        }
        if self.transient_bound != usize::MAX && self.heap.arena.footprint() > self.transient_bound
        {
            return Err(Error::unsupported("the start-up evaluation memory bound"));
        }
        if self.fuel == u64::MAX {
            if self.transient_bound == usize::MAX {
                self.work_countdown = std::mem::take(&mut self.bounded_countdown);
            }
            return Ok(());
        }
        let n = n as u64;
        if self.fuel < n {
            self.fuel = 0;
            return Err(Error::unsupported("the constant-folding budget"));
        }
        self.fuel -= n;
        Ok(())
    }

    /// Polls the run's budget now.
    pub(crate) fn poll_work(&mut self) -> Result<(), Error> {
        if self
            .work_control
            .as_ref()
            .is_some_and(|control| !control.proceed())
        {
            self.heap.mark_work_interrupted();
            return Err(Error::stop());
        }
        Ok(())
    }

    /// Moves the poll countdown off the inline path of [`Machine::charge`]
    /// before fuel or the transient bound changes, keeping the units left.
    fn disarm_inline_charge(&mut self) {
        self.bounded_countdown = self
            .bounded_countdown
            .max(std::mem::take(&mut self.work_countdown));
    }

    /// Bounds the transient bytes an evaluation may hold; [`Machine::charge`]
    /// checks the bound exactly while it is finite.
    pub(crate) fn set_transient_bound(&mut self, bytes: usize) {
        self.disarm_inline_charge();
        self.transient_bound = bytes;
    }

    fn take_scratch(&mut self) -> Vec<Handle> {
        let mut v = self.scratch.pop().unwrap_or_default();
        v.clear();
        v
    }

    fn give_scratch(&mut self, v: Vec<Handle>) {
        self.scratch.push(v);
    }

    /// Enters a frame of `size` slots for a role, returning the old base.
    pub fn enter(&mut self, size: u32) -> usize {
        let old = self.base;
        self.base = self.frame.len();
        self.frame.resize(self.base + size as usize, Handle::EMPTY);
        old
    }

    /// Leaves the frame entered by [`Machine::enter`].
    pub fn leave(&mut self, old: usize) {
        self.frame.truncate(self.base);
        self.base = old;
        if self.frame.is_empty() {
            // Every recorded thunk slot has left the frame.
            self.transient_slots.clear();
        }
    }

    /// The point from which [`Machine::thunks_released`] considers the thunk
    /// slots forced to a transient. Take it with the [`Heap::mark`] that a
    /// later rollback frees to.
    #[must_use]
    pub fn thunk_mark(&self) -> usize {
        self.transient_slots.len()
    }

    /// Whether no thunk slot still in the frame holds a transient forced
    /// since `since`, so that a rollback
    /// to the heap mark taken with it frees no value a live slot holds.
    /// A slot forced in a frame that has since been left is gone: entering
    /// a frame fills fresh slots with [`Handle::EMPTY`]. Forgets the
    /// positions of slots that have left the frame; a true result forgets
    /// every position recorded since `since`.
    pub fn thunks_released(&mut self, since: usize) -> bool {
        let len = self.transient_slots.len();
        if since >= len {
            return true;
        }
        let live = self.frame.len();
        let mut kept = since;
        let mut i = since;
        while i < len {
            let slot = self.transient_slots[i];
            if slot < live {
                self.transient_slots[kept] = slot;
                kept += 1;
            }
            i += 1;
        }
        self.transient_slots.truncate(kept);
        kept == since
    }

    #[inline]
    pub(crate) fn slot(&self, s: u32) -> Handle {
        self.frame
            .get(self.base + s as usize)
            .copied()
            .unwrap_or(Handle::EMPTY)
    }

    #[inline]
    pub(crate) fn set_slot(&mut self, s: u32, v: Handle) {
        if let Some(x) = self.frame.get_mut(self.base + s as usize) {
            *x = v;
        }
    }

    /// Evaluates a node to a boolean.
    ///
    /// # Errors
    /// Evaluation errors, or a non-boolean result.
    pub fn eval_bool(&mut self, code: &Code, p: P) -> Result<bool, Error> {
        let v = self.eval(code, p).map_err(Error::must_be_boolean)?;
        bool_of(v).or_else(|e| crate::eq3::reading_boolean(&self.heap, v).ok_or(e))
    }

    /// Evaluates a node and normalizes the result.
    ///
    /// # Errors
    /// Evaluation errors.
    pub fn eval_norm(&mut self, code: &Code, p: P) -> Result<Handle, Error> {
        let v = self.eval(code, p)?;
        self.work_norm(v)
    }

    /// Whether a [`Node::SameVars`] may compare its leaves directly. Its
    /// `Eq` forces the thunks, whose bodies build both tuples from the
    /// variables (`eval_component`); `compare::equals` then requires every
    /// leaf materialized at its depth and, outside TLC comparisons, returns
    /// the tuples' `Heap::eq`, which is the conjunction of the leaves'
    /// `Heap::eq` (the same tree, so equal arities). A materialized leaf is
    /// neither symbolic nor a product, so `eval_component` returns it
    /// unchanged. Skipping an unforced thunk only leaves it for a later
    /// demand. TLC comparisons (whose shape guard may refuse), an observed
    /// debugger, a forced thunk (whose cached value `Eq` would read), an
    /// unassigned variable or an unmaterialized leaf evaluate the `Eq`.
    fn same_vars_direct(&self, leaves: &[(u16, u8)], thunks: &[u32]) -> Result<bool, Error> {
        if self.debugger.is_some()
            || self.heap.store().semantics().tlc_comparisons
            || thunks.iter().any(|&slot| !self.slot(slot).is_empty())
        {
            return Ok(false);
        }
        for &(v, depth) in leaves {
            let v = usize::from(v);
            let (Some(&a), Some(&b)) = (self.s0.get(v), self.s1.get(v)) else {
                return Ok(false);
            };
            if !(self.proven_at(v, false, a) || compare::materialized(&self.heap, a, depth)?)
                || (a != b
                    && !(self.proven_at(v, true, b)
                        || compare::materialized(&self.heap, b, depth)?))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn demand_equals(&mut self, a: Handle, b: Handle) -> Result<bool, Error> {
        let a = self.norm_operand(a)?;
        let b = self.norm_operand(b)?;
        self.equals_closed(a, b)
    }

    pub(crate) fn eval_component(&mut self, code: &Code, p: P) -> Result<Handle, Error> {
        let value = self.eval(code, p)?;
        self.eval_component_value(value)
    }

    /// [`Self::eval_component`] of an evaluated value. In the default
    /// profile a set enumeration whose identity TLA+ leaves open stays
    /// unbuilt inside the set, tuple, record or function it becomes part of
    /// (ADR 0172 rule 1); storing or comparing that value demands it.
    fn eval_component_value(&mut self, value: Handle) -> Result<Handle, Error> {
        match self.heap.kind(value) {
            // Keep symbolic products lazy until an operator demands their elements.
            Some(Kind::Product) => Ok(value),
            // So is a function set, record set or powerset over an unbuilt
            // axis (ADR 0172 rule 1): a state holding one is emitted, and
            // storing it demands the axis's identity, as in the validator.
            Some(Kind::FcnSet | Kind::RecSet | Kind::Subset)
                if !self.heap.store().semantics().tlc_comparisons
                    && axes_unbuilt(&self.heap, value, 0) =>
            {
                Ok(value)
            }
            Some(Kind::SetEnum) if !self.heap.store().semantics().tlc_comparisons => {
                match self.work_norm(value) {
                    Err(e) if crate::eq3::is_open(&e) => Ok(value),
                    other => other,
                }
            }
            _ => self.work_norm(value),
        }
    }

    /// Evaluates a node.
    ///
    /// # Errors
    /// Evaluation errors, refusals and resource limits.
    pub fn eval(&mut self, code: &Code, p: P) -> Result<Handle, Error> {
        let Some(observer) = &self.debugger else {
            return match self.eval_inner(code, p) {
                Err(e) => self.eval_failed(code, p, e),
                r => r,
            };
        };
        let instruction = crate::debug::Instruction::Value(p);
        let guard = crate::debug::Guard::enter(observer, instruction, code, self)?;
        let result = self.eval_inner(code, p);
        let returned = match &result {
            Ok(value) => crate::debug::Returned::Value(*value),
            Err(error) => crate::debug::Returned::Failed(error),
        };
        guard.returned(instruction, code, self, returned)?;
        result.map_err(|e| after_effect(code, p, e))
    }

    /// The value of the node `p`, whose evaluation ended in `e`: an open one
    /// can be settled.
    #[cold]
    fn eval_failed(&mut self, code: &Code, p: P, e: Error) -> Result<Handle, Error> {
        match code.nodes.get(p as usize) {
            // A wrapper's value is its body's, which settled already.
            Some(Node::Lazy { .. } | Node::Scope { .. } | Node::Memo { .. }) => {
                Err(after_effect(code, p, e))
            }
            // An operator with an effect (`PrintT`) shows its arguments, so
            // their open value is its result's.
            Some(Node::Lib { op, .. }) if op.impure() => Err(after_effect(code, p, e.of_part())),
            _ if crate::eq3::is_open(&e) => {
                let settled = if crate::eq3::reading_active() {
                    Err(self.judged(code, p, e))
                } else {
                    self.settle_node(code, p, e)
                };
                settled.map_err(|e| after_effect(code, p, e))
            }
            _ => self.past_part(e, |m| m.eval_scalar(code, p), shown_scalar),
        }
    }

    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "one arm per node kind, with operand names as in the semantics"
    )]
    fn eval_inner(&mut self, code: &Code, p: P) -> Result<Handle, Error> {
        if self.fuel != u64::MAX {
            self.charge(1)?;
        }
        let Some(node) = code.nodes.get(p as usize) else {
            return Err(Error::internal("plan node out of range"));
        };
        match node {
            Node::Const(h) => Ok(*h),
            Node::Slot(s) => {
                let v = self.slot(*s);
                if v.is_empty() {
                    return Err(Error::internal("read of an unbound slot"));
                }
                Ok(v)
            }
            Node::Late { slot, arg } => self.late(code, *slot, *arg),
            Node::Lazy { slot, body } => {
                let v = self.slot(*slot);
                if !v.is_empty() {
                    self.stats.cached += 1;
                    return Ok(v);
                }
                self.stats.forced += 1;
                let v = self.eval(code, *body)?;
                if v.is_transient() {
                    self.stats.transient_thunks += 1;
                    self.transient_slots.push(self.base + *slot as usize);
                }
                self.set_slot(*slot, v);
                Ok(v)
            }
            Node::Var(i) => {
                let v = self
                    .s0
                    .get(usize::from(*i))
                    .copied()
                    .unwrap_or(Handle::EMPTY);
                if v.is_empty() {
                    return Err(eval_err("read of an unassigned variable"));
                }
                Ok(v)
            }
            Node::Primed(i) => {
                let v = self
                    .s1
                    .get(usize::from(*i))
                    .copied()
                    .unwrap_or(Handle::EMPTY);
                if v.is_empty() {
                    return Err(eval_err("read of an unassigned primed variable"));
                }
                Ok(v)
            }
            Node::Not(a) => Ok(Handle::bool(!self.eval_bool(code, *a)?)),
            Node::And(items) => self.junction(code, items, true),
            Node::Or(items) => self.junction(code, items, false),
            Node::Implies(a, b) => {
                let kleene = self.kleene();
                let mut open = Open::default();
                match self.kleene_bool(code, *a, kleene, &mut open)? {
                    Some(false) => Ok(Handle::TRUE),
                    Some(true) => Ok(Handle::bool(self.eval_bool(code, *b)?)),
                    // `U => TRUE` is TRUE.
                    None => match self.kleene_bool(code, *b, kleene, &mut open) {
                        Ok(Some(true)) => Ok(Handle::TRUE),
                        Ok(_) => Err(open.error().unwrap_or_else(|| {
                            Error::internal("an open implication without an error")
                        })),
                        Err(e) => self.settle_past(
                            &mut open,
                            e,
                            |m| m.eval_inner(code, p),
                            |m, h| crate::eq3::show(&m.heap, h),
                        ),
                    },
                }
            }
            Node::Equiv(a, b) => {
                let x = match self.eval_bool(code, *a) {
                    // The other side may still fail.
                    Err(e) if e.is_boolean() => {
                        self.open_branches += 1;
                        let other = self.eval_bool(code, *b);
                        self.open_branches -= 1;
                        return Err(e.boolean(gives_boolean(&other.map(Handle::bool))));
                    }
                    x => x?,
                };
                let y = self.eval_bool(code, *b)?;
                Ok(Handle::bool(x == y))
            }
            Node::If(c, a, b) => {
                let kleene = self.kleene();
                let mut open = Open::default();
                match self.kleene_bool(code, *c, kleene, &mut open)? {
                    Some(true) => self.eval(code, *a),
                    Some(false) => self.eval(code, *b),
                    None => self.open_if(code, *a, *b, open),
                }
            }
            Node::Case(arms, other) => {
                for &(g, v) in arms {
                    if self.eval_bool(code, g).map_err(Error::of_part)? {
                        return self.eval(code, v);
                    }
                }
                match other {
                    Some(o) => self.eval(code, *o),
                    None => Err(eval_err("TLC encountered a CASE with no conditions true")),
                }
            }
            Node::Eq(a, b) => Ok(Handle::bool(self.eval_eq(code, *a, *b)?)),
            // Stored identity (ADR 0172 rule 3): two stored values whose
            // equality TLA+ leaves open are two states.
            Node::SameState(a, b) => Ok(Handle::bool(self.same_state(code, *a, *b)?)),
            Node::SameVars { eq, leaves, thunks } => {
                if self.same_vars_direct(leaves, thunks)? {
                    // Each leaf through the kernel, as `Eq` compares the
                    // tuples point by point (ADR 0172). Any open or failing
                    // leaf takes the `Eq` itself, for its exact answer.
                    let mut same = Some(true);
                    for &(v, _) in leaves {
                        let v = usize::from(v);
                        let (Some(&a), Some(&b)) = (self.s0.get(v), self.s1.get(v)) else {
                            same = Some(false);
                            break;
                        };
                        if self.heap.eq(a, b) {
                            continue;
                        }
                        match compare::equals(&self.heap, a, b) {
                            Ok(true) => {}
                            Ok(false) => {
                                if same == Some(true) {
                                    same = Some(false);
                                }
                            }
                            Err(_) => same = None,
                        }
                    }
                    if let Some(same) = same {
                        return Ok(Handle::bool(same));
                    }
                }
                self.eval(code, *eq)
            }
            Node::Neq(a, b) => Ok(Handle::bool(!self.eval_eq(code, *a, *b)?)),
            Node::In(a, s) | Node::NotIn(a, s) if code.acts(*s) => {
                let found = self.member_once(code, *a, *s)?;
                Ok(Handle::bool(found == matches!(node, Node::In(..))))
            }
            Node::In(a, s) => {
                let x = self.eval_norm(code, *a)?;
                if let Some(found) = self.member_literal(code, x, *s)? {
                    return Ok(Handle::bool(found));
                }
                Ok(Handle::bool(self.member_or_lazy(code, x, *s)?))
            }
            Node::NotIn(a, s) => {
                let x = self.eval_norm(code, *a)?;
                if let Some(found) = self.member_literal(code, x, *s)? {
                    return Ok(Handle::bool(!found));
                }
                Ok(Handle::bool(!self.member_or_lazy(code, x, *s)?))
            }
            Node::Subseteq(a, b) => {
                if self.filters_large(code, *b)? || self.streams(code, *a)? {
                    match self.subseteq_large(code, *a, *b) {
                        Err(e) if e.is_too_large() => {}
                        r => return r.map(Handle::bool),
                    }
                }
                match self.subseteq(code, *a, *b) {
                    Err(e) if e.is_too_large() => {
                        self.subseteq_large(code, *a, *b).map(Handle::bool)
                    }
                    r => r,
                }
            }
            Node::Arith(op, a, b) => {
                let x = self.eval(code, *a)?;
                let y = self.eval(code, *b)?;
                // Inline operands whose result is inline (and, in TLC mode,
                // a Java `int`) take the fast path; anything else is the
                // heap's (big integers, TLC overflow, domain errors).
                if let (Some(i), Some(j)) = (x.as_int(), y.as_int())
                    && let Some(h) = fast_arith(*op, i, j, self.heap.int_mode())
                {
                    return Ok(h);
                }
                // A bounded machine pays for a big power's digits before
                // they are allocated.
                if *op == Arith::Pow && self.fuel != u64::MAX {
                    let words = self.heap.pow_result_words(x, y);
                    self.charge(usize::try_from(words).unwrap_or(usize::MAX))?;
                }
                self.heap.int_arith(int_op(*op), x, y)
            }
            Node::Cmp(op, a, b) => {
                if self.kleene() {
                    return self.sized_cmp(code, *op, *a, *b);
                }
                let x = self.eval(code, *a)?;
                let y = self.eval(code, *b)?;
                let o = match (x.as_int(), y.as_int()) {
                    (Some(i), Some(j)) => i.cmp(&j),
                    _ => self
                        .heap
                        .int_cmp(x, y)
                        .ok_or_else(|| eval_err("expected an integer"))?,
                };
                Ok(Handle::bool(match op {
                    Cmp::Lt => o.is_lt(),
                    Cmp::Le => o.is_le(),
                    Cmp::Gt => o.is_gt(),
                    Cmp::Ge => o.is_ge(),
                }))
            }
            Node::Neg(a) => {
                let x = self.eval(code, *a)?;
                if self.heap.int_mode() == IntMode::Big
                    && let Some(h) = x.as_int().and_then(i64::checked_neg).and_then(Handle::int)
                {
                    return Ok(h);
                }
                self.heap.int_neg(x)
            }
            Node::Range(a, b) => {
                let x = self.eval(code, *a)?;
                let x = self.interval_end(x)?;
                let y = self.eval(code, *b)?;
                let y = self.interval_end(y)?;
                Ok(self.heap.interval_of(x, y))
            }
            Node::SetEnum(items) => {
                let mut v = self.take_scratch();
                for &i in items {
                    match self.eval_component(code, i) {
                        Ok(e) => v.push(e),
                        Err(e) => {
                            self.give_scratch(v);
                            return Err(e);
                        }
                    }
                }
                for value in &mut v {
                    *value = self.norm_operand(*value)?;
                }
                if let Err(error) = compare::require_comparable(&self.heap, &v) {
                    self.give_scratch(v);
                    return Err(error);
                }
                let r = self.heap.set_from(&mut v);
                self.give_scratch(v);
                self.built_or_unbuilt(r)
            }
            Node::SetBin(op, a, b) => {
                let (left_set, right_set) = (self.unforced(code, *a), self.unforced(code, *b));
                let (whole, tested) = (*a, *b);
                if (*op == SetOp::Cap && self.filters_large(code, whole)?)
                    || (*op != SetOp::Cup && self.filters_large(code, tested)?)
                {
                    match self.part_large(code, *op, *a, *b, large::unlisted()) {
                        Err(e) if e.is_too_large() => {}
                        r => return r,
                    }
                }
                let built = self.eval(code, *a).and_then(|x| {
                    let y = self.eval(code, *b)?;
                    if *op != SetOp::Cup && !code.kept.is_empty() {
                        let (left, right) = (code.kept.contains(a), code.kept.contains(b));
                        // `\cap` enumerates the operand TLC holds as a set.
                        if *op == SetOp::Cap && left && !right && self.heap.is_finite(y) {
                            return self.select_kept(code, y, (left_set, x), true);
                        }
                        if right && self.heap.is_finite(x) {
                            return self.select_kept(code, x, (right_set, y), *op == SetOp::Cap);
                        }
                    }
                    self.set_bin(*op, x, y)
                });
                match built {
                    Err(e) if e.is_too_large() => self.part_large(code, *op, *a, *b, e),
                    r => r,
                }
            }
            Node::Powerset(a) => {
                let x = self.eval(code, *a)?;
                Ok(self.heap.symbolic(Kind::Subset, 0, &[x]))
            }
            Node::BigUnion(a) => {
                let x = self.eval(code, *a)?;
                if self.written(x).is_some()
                    || (x.is_compound()
                        && self.heap.kind(x) == Some(Kind::Set)
                        && self
                            .heap
                            .view(x)
                            .data
                            .iter()
                            .any(|&m| self.written(m).is_some()))
                {
                    return self.big_union_written(x);
                }
                let x = self.work_norm(x)?;
                let members = self.work_elements(x)?;
                // TLC's `UnionValue` stays lazy: membership tests the
                // members in turn. The core keeps it lazy only when some
                // member cannot be enumerated.
                let mut normed = Vec::with_capacity(members.len());
                for m in members {
                    normed.push(self.work_norm(m)?);
                }
                if normed.iter().any(|&m| !self.heap.is_finite(m)) {
                    // TLC sorts the members, and cannot compare this one.
                    let written = Self::written_sets(code, *a).map_or(0, <[P]>::len);
                    if self.heap.store().semantics().tlc_comparisons
                        && normed.len().max(written) > 1
                    {
                        compare::guard_union(&self.heap, &normed)?;
                    }
                    let mut it = normed.into_iter();
                    let Some(first) = it.next() else {
                        return Err(Error::internal("an empty UNION with an infinite member"));
                    };
                    return Ok(it.fold(first, |acc, m| self.heap.union(acc, m)));
                }
                let mut out = Vec::new();
                for m in normed {
                    let m = self.work_norm(m)?;
                    let es = self.work_elements(m)?;
                    self.charge(es.len())?;
                    out.extend(es);
                }
                let r = self.heap.set_from(&mut out);
                self.checked_set(r)
            }
            Node::Product(items) => {
                let mut v = Vec::with_capacity(items.len());
                for &i in items {
                    v.push(self.eval(code, i)?);
                }
                self.settle_empty_axes(&mut v, false);
                Ok(self.heap.symbolic(Kind::Product, 0, &v))
            }
            Node::FcnSet(d, r) => {
                // An unbuilt domain (ADR 0172 rule 1) waits for the range:
                // `[{1, TRUE} -> {}]` is empty whatever its identity.
                let x = self.eval(code, *d)?;
                let x = if self.heap.kind(x) == Some(Kind::SetEnum)
                    && !self.heap.store().semantics().tlc_comparisons
                {
                    x
                } else {
                    self.eval_component_value(x)?
                };
                let y = self.eval(code, *r)?;
                let mut v = [x, y];
                self.settle_empty_axes(&mut v, true);
                v[0] = self.eval_component_value(v[0])?;
                Ok(self.heap.symbolic(Kind::FcnSet, 0, &v))
            }
            Node::RecSet(fields, _) => {
                let mut v: Vec<Handle> = fields.iter().map(|f| f.0).collect();
                for &(_, s) in fields {
                    v.push(self.eval(code, s)?);
                }
                self.settle_empty_axes(&mut v[fields.len()..], false);
                Ok(self.heap.symbolic(Kind::RecSet, 0, &v))
            }
            Node::Filter { bind, pred, subset } => match self.kept(code, p)? {
                Some(set) => Ok(set),
                None => self.filter(code, bind, *pred, *subset),
            },
            Node::Map { binds, body } => self.map_set(code, binds, *body),
            Node::FcnCons { binds, body } => self.fcn_cons(code, binds, *body),
            Node::PrefixFcn {
                bind,
                function,
                body,
            } => self.prefix_fcn(code, bind, *function, *body),
            Node::Quant { kind, binds, body } => self.quant(code, *kind, binds, *body),
            Node::Unbounded { kind, hint } => Err(unbounded(*kind, hint.as_deref())),
            Node::Apply(f, a) => {
                if self.opts.actor_rows
                    && self.fuel == u64::MAX
                    && self.debugger.is_none()
                    && let Some(value) = self.direct_cell(code, *f, *a)
                {
                    return Ok(value);
                }
                let fv = self.eval(code, *f)?;
                let av = self.eval_norm(code, *a)?;
                self.apply(fv, av)
            }
            Node::Select(r, field) => {
                if self.tests_permuted()
                    && let Some(value) = self.chosen_field(code, *r, *field)?
                {
                    return Ok(value);
                }
                if self.opts.actor_rows
                    && self.fuel == u64::MAX
                    && self.debugger.is_none()
                    && let Some(Node::Apply(table, key)) = code.nodes.get(*r as usize)
                    && let Some(value) = self.direct_cell(code, *table, *key)
                {
                    return self.select(value, *field);
                }
                let rv = self.eval(code, *r)?;
                self.select(rv, *field)
            }
            Node::Domain(f) => {
                let fv = self.eval(code, *f)?;
                self.domain(fv)
            }
            Node::Except {
                base,
                updates,
                row_fields,
            } => {
                let mut f = self.eval_norm(code, *base)?;
                if self.opts.actor_rows
                    && let Some(fields) = row_fields
                    && self.fuel == u64::MAX
                    && self.debugger.is_none()
                    && self.transient_bound == usize::MAX
                    && let Some(result) = self.except_row(code, f, updates, fields)?
                {
                    return Ok(result);
                }
                for u in updates {
                    f = self.except(code, f, u, 0)?;
                }
                Ok(f)
            }
            Node::Tuple(items) => {
                let mut v = self.take_scratch();
                for &i in items {
                    match self.eval_component(code, i) {
                        Ok(e) => v.push(e),
                        Err(e) => {
                            self.give_scratch(v);
                            return Err(e);
                        }
                    }
                }
                let r = self.heap.tuple_literal(&v);
                self.give_scratch(v);
                Ok(r)
            }
            Node::Record(fields) => {
                let mut keys = self.take_scratch();
                let mut vals = self.take_scratch();
                for &(k, e) in fields {
                    keys.push(k);
                    match self
                        .eval(code, e)
                        .and_then(|v| self.eval_component_value(v))
                    {
                        Ok(v) => vals.push(v),
                        Err(e) => {
                            self.give_scratch(keys);
                            self.give_scratch(vals);
                            return Err(e);
                        }
                    }
                }
                let r = self.heap.record(&keys, &vals);
                self.give_scratch(keys);
                self.give_scratch(vals);
                Ok(r)
            }
            Node::Scope { reset, body } => {
                for &s in reset {
                    self.set_slot(s, Handle::EMPTY);
                }
                self.eval(code, *body)
            }
            Node::Call { fun, args } => self.call(code, p, *fun, args),
            Node::Std(StdFn::IsFiniteSet, args)
                if args.len() == 1 && self.filters_large(code, args[0])? =>
            {
                self.is_finite_large(code, args[0], &large::unlisted())
                    .map(Handle::bool)
            }
            Node::Std(f, args) => match self.std(code, *f, args) {
                Err(e) if e.is_too_large() => match (f, &args[..]) {
                    (StdFn::Cardinality, &[set]) => self.count_large(code, set),
                    (StdFn::IsFiniteSet, &[set]) => {
                        self.is_finite_large(code, set, &e).map(Handle::bool)
                    }
                    _ => Err(e),
                },
                r => r,
            },
            Node::Lib {
                op,
                args,
                repeatable_args,
            } => {
                self.check_finite_access(*op)?;
                self.check_simulation_key(code, *op, args)?;
                // A call the core does not reproduce refuses before its
                // arguments are evaluated: an argument may itself be such a
                // call, or have an effect TLC would order differently.
                if crate::stdlib::deferred(*op) {
                    return Err(crate::stdlib::deferred_refusal(*op));
                }
                // A value printed keeps its form: TLC prints an interval as
                // `1..3` (`crate::print`), and draws from a lazy `[S -> T]`
                // one value per component (`crate::random`).
                let prints = matches!(
                    op,
                    dive_ir::StdOp::TlcPrint
                        | dive_ir::StdOp::TlcPrintT
                        | dive_ir::StdOp::TlcToString
                        | dive_ir::StdOp::TlcRandomElement
                        | dive_ir::StdOp::RandomizationRandomSubset
                        | dive_ir::StdOp::RandomizationRandomSetOfSubsets
                );
                let mut a = Vec::with_capacity(args.len());
                for &x in args {
                    a.push(if prints {
                        self.eval(code, x)?
                    } else if matches!(
                        op,
                        dive_ir::StdOp::TlcMakeFcn
                            | dive_ir::StdOp::TlcTLCEval
                            | dive_ir::StdOp::FiniteSetsExtKSubset
                    ) {
                        self.eval_component(code, x)?
                    } else {
                        let value = self.eval_component(code, x)?;
                        self.work_norm(value)?
                    });
                }
                // The evaluating override returns null for nonstrings and
                // TLC then evaluates the TLA+ definition. Its argument
                // demands must not be replaced by a single value snapshot.
                if !repeatable_args
                    && matches!(
                        op,
                        dive_ir::StdOp::SequencesExtReplaceFirstSubSeq
                            | dive_ir::StdOp::SequencesExtReplaceAllSubSeqs
                    )
                    && a.iter().any(|h| h.as_str_id().is_none())
                {
                    return Err(Error::unsupported(format!(
                        "{} with sequence arguments whose repeated fallback demand is not proven effect-free",
                        op.qualified_name()
                    )));
                }
                crate::stdlib::call(self, *op, &a)
            }
            Node::LibHo(op, args) => {
                self.check_finite_access(*op)?;
                let mut a = Vec::with_capacity(args.len());
                for x in args {
                    a.push(match x {
                        LibArg::Value(p) => {
                            let value = self.eval_component(code, *p)?;
                            crate::stdlib::Ho::Value(self.work_norm(value)?)
                        }
                        LibArg::Op { params, body } => {
                            crate::stdlib::Ho::Op(crate::stdlib::OpFn::new(code, params, *body))
                        }
                    });
                }
                crate::stdlib::call_ho(self, *op, &a)
            }
            Node::Enabled { g, initial, .. } => self.enabled(code, *g, *initial),
            Node::Composition {
                first, then, reset, ..
            } => self.composition_holds(code, *first, *then, reset),
            Node::Memo { site, body } => self.memo_eval(code, *site, *body),
            Node::Spec(b) => self.eval(code, *b).map_err(|e| self.ahead(e)),
            Node::StateOnly(b) => {
                let unassigned = vec![Handle::EMPTY; self.s1.len()];
                let successor = std::mem::replace(&mut self.s1, unassigned);
                // A lazy value would read the successor after it is back.
                let value = self.eval_norm(code, *b);
                self.s1 = successor;
                value
            }
            Node::Beta {
                chain,
                fc,
                arg,
                initial,
            } => self.beta(code, *chain, *fc, *arg, *initial),
            Node::DomCheck {
                slot,
                binds,
                domain,
                body,
            } => {
                let d = self.eval(code, *domain).map_err(|e| self.ahead(e))?;
                let x = self.slot(*slot);
                if !self.member(x, d)? {
                    return Err(general(
                        "In applying the function\na recursive function, the argument is not in its domain",
                    ));
                }
                self.bind_argument(binds, x)?;
                self.eval(code, *body)
            }
            Node::InLazy { elem, set, neg } => {
                let x = self.eval_norm(code, *elem)?;
                let r = match self.member_built(code, x, *set) {
                    Err(e) if crate::eq3::is_typed(&e) => {
                        self.member_of_listed(code, x, *set, e)?
                    }
                    r => r?,
                };
                Ok(Handle::bool(r != *neg))
            }
        }
    }

    /// `Node::Beta`: TLC's `FcnLambdaValue.apply` on a function constructor
    /// whose bound variables have no tuple pattern. The function's domains
    /// are evaluated first, in order (TLC builds the lazy function before
    /// evaluating the argument), then the argument. With one bound variable
    /// the argument must be in the domain; with several it is a tuple of
    /// their number whose components, in order, must be in their domains.
    /// The body is then evaluated for that argument alone.
    fn beta(
        &mut self,
        code: &Code,
        chain: P,
        fc: P,
        arg: P,
        initial: bool,
    ) -> Result<Handle, Error> {
        match code.nodes.get(chain as usize) {
            Some(Node::Lazy { slot, body }) => {
                let v = self.slot(*slot);
                if v.is_empty() {
                    self.beta(code, *body, fc, arg, initial)
                } else {
                    let a = self.eval_norm(code, arg)?;
                    self.apply(v, a)
                }
            }
            Some(Node::Scope { reset, body }) => {
                for &s in reset {
                    self.set_slot(s, Handle::EMPTY);
                }
                self.beta(code, *body, fc, arg, initial)
            }
            Some(Node::Spec(b)) => self.beta(code, *b, fc, arg, initial),
            Some(Node::FcnCons { binds, body }) if chain == fc => {
                // No loop counts these applications, and a chain of functions
                // makes many. With finite fuel each node is charged already.
                if self.fuel == u64::MAX {
                    self.charge(1)?;
                }
                if let [bind] = &binds[..]
                    && let [slot] = bind.slots[..]
                {
                    let dom = self.eval(code, bind.domain)?;
                    if initial
                        && matches!(
                            self.heap.kind(dom),
                            Some(Kind::Set | Kind::SetEnum | Kind::Interval)
                        )
                    {
                        let f = self.initial_function(code, dom, slot, *body)?;
                        let a = self.eval_norm(code, arg)?;
                        return self.apply(f, a);
                    }
                    return self.beta_one(code, dom, slot, arg, *body);
                }
                self.beta_many(code, chain, binds, arg, *body)
            }
            _ => Err(Error::internal("a lazy application of a non-function node")),
        }
    }

    /// Evaluate each entry once using the already selected domain. A
    /// conditional may select a finite interval or an infinite set.
    fn initial_function(
        &mut self,
        code: &Code,
        dom: Handle,
        slot: u32,
        body: P,
    ) -> Result<Handle, Error> {
        let domain = self.work_norm(dom)?;
        let keys = self.work_elements(domain)?;
        self.charge(keys.len())?;
        let old = self.slot(slot);
        let mut values = Vec::with_capacity(keys.len());
        for &key in &keys {
            self.set_slot(slot, key);
            let value = self.eval_component(code, body);
            self.set_slot(slot, old);
            values.push(value?);
        }
        Ok(self.heap.fcn_sorted(&keys, &values))
    }

    fn beta_one(
        &mut self,
        code: &Code,
        dom: Handle,
        slot: u32,
        arg: P,
        body: P,
    ) -> Result<Handle, Error> {
        let x = self.eval_norm(code, arg)?;
        if !self.member(x, dom)? {
            return Err(general(
                "In applying the function\na function, the argument is not in its domain",
            ));
        }
        let old = self.slot(slot);
        self.set_slot(slot, x);
        let out = self.eval(code, body);
        self.set_slot(slot, old);
        out
    }

    /// [`Machine::beta`] with several bound variables. An argument that is
    /// not a tuple of their number takes the constructor's speculative
    /// eager build and ordinary application instead, unchanged.
    fn beta_many(
        &mut self,
        code: &Code,
        fc: P,
        binds: &[Bind],
        arg: P,
        body: P,
    ) -> Result<Handle, Error> {
        if binds.iter().any(|b| b.tuple || b.slots.is_empty()) {
            return Err(Error::internal(
                "a lazy application with a tuple pattern or no bound variable",
            ));
        }
        let mut doms = Vec::with_capacity(binds.len());
        for b in binds {
            doms.push(self.eval(code, b.domain)?);
        }
        let x = self.eval_norm(code, arg)?;
        let arity: usize = binds.iter().map(|b| b.slots.len()).sum();
        let parts = if x.is_compound() {
            let v = self.heap.view(x);
            (v.kind == Kind::IntFcn && v.lo == 1 && v.data.len() == arity).then(|| v.data.to_vec())
        } else {
            None
        };
        let Some(parts) = parts else {
            let f = self.eval(code, fc).map_err(|e| self.ahead(e))?;
            return self.apply(f, x);
        };
        let mut k = 0;
        for (b, &dom) in binds.iter().zip(&doms) {
            for _ in &b.slots {
                if !self.member(parts[k], dom)? {
                    return Err(general(
                        "In applying the function\na function, the argument is not in its domain",
                    ));
                }
                k += 1;
            }
        }
        let mark = self.saved.len();
        for &s in binds.iter().flat_map(|b| b.slots.iter()) {
            let v = self.slot(s);
            self.saved.push(v);
        }
        for (&s, &p) in binds.iter().flat_map(|b| b.slots.iter()).zip(&parts) {
            self.set_slot(s, p);
        }
        let out = self.eval(code, body);
        for (k, &s) in binds.iter().flat_map(|b| b.slots.iter()).enumerate() {
            let v = self.saved.get(mark + k).copied().unwrap_or(Handle::EMPTY);
            self.set_slot(s, v);
        }
        self.saved.truncate(mark);
        out
    }

    /// The elements of `from` whose membership in the set `value`, which TLC
    /// keeps lazy and the node `set` writes, is `keep` (`Code::kept`).
    fn select_kept(
        &mut self,
        code: &Code,
        from: Handle,
        (set, value): (P, Handle),
        keep: bool,
    ) -> Result<Handle, Error> {
        let from = self.work_norm(from)?;
        let mut out = Vec::new();
        for e in self.work_elements(from)? {
            self.charge(1)?;
            if self.member_kept(code, e, set, value)? == keep {
                out.push(e);
            }
        }
        Ok(self.heap.set_sorted(&out))
    }

    /// The body of a thunk not yet forced, or `p`: its use here is the first.
    fn unforced(&self, code: &Code, p: P) -> P {
        match code.nodes.get(p as usize) {
            Some(Node::Lazy { slot, body }) if self.slot(*slot).is_empty() => *body,
            _ => p,
        }
    }

    fn is_empty_set(&self, h: Handle) -> bool {
        self.heap.kind(h) == Some(Kind::Set) && self.heap.view(h).data.is_empty()
    }

    /// Whether the filter `p`, left to its uses, was enumerated and is empty
    /// (`Code::kept_filters`).
    fn left_empty(&self, code: &Code, p: P) -> bool {
        self.heap.store().semantics().tlc_comparisons
            && code
                .left
                .get(&p)
                .and_then(|left| left.value(self.heap.store()))
                .is_some_and(|value| self.is_empty_set(value))
    }

    /// Whether the set `p` takes its elements from a union, or from a
    /// filter when `filter` is set.
    fn draws_from(code: &Code, p: P, filter: bool) -> bool {
        let holds = |p: P| Self::draws_from(code, p, filter);
        match code.nodes.get(p as usize) {
            Some(
                Node::Spec(b)
                | Node::Lazy { body: b, .. }
                | Node::Scope { body: b, .. }
                | Node::Memo { body: b, .. },
            ) => holds(*b),
            Some(Node::SetBin(SetOp::Cup, a, b)) => !filter || holds(*a) || holds(*b),
            Some(Node::SetBin(SetOp::Minus, a, _)) => holds(*a),
            Some(Node::SetBin(SetOp::Cap, a, b) | Node::If(_, a, b)) => holds(*a) || holds(*b),
            Some(Node::Case(arms, other)) => {
                arms.iter().any(|&(_, p)| holds(p)) || other.is_some_and(holds)
            }
            Some(Node::BigUnion(_)) => !filter,
            Some(Node::Filter { bind, .. }) => filter || holds(bind.domain),
            _ => false,
        }
    }

    /// Membership under `--compat=tlc` in the set `value` that TLC keeps lazy
    /// and the node `set` writes. TLC asks the parts of the set. The value
    /// gives the same answer unless a part is empty: `0 \in ({1} \X {})` is an
    /// error, and `0 \in {}` is FALSE.
    fn member_kept(
        &mut self,
        code: &Code,
        x: Handle,
        set: P,
        value: Handle,
    ) -> Result<bool, Error> {
        if self.is_empty_set(value) || Self::draws_from(code, set, false) {
            self.member_lazy(code, x, set)
        } else {
            self.member(x, value)
        }
    }

    /// Membership under `--compat=tlc` in a set node TLC keeps lazy, without
    /// building the set. Any other node is evaluated and tested.
    #[allow(clippy::too_many_lines, reason = "one arm per lazy set node")]
    fn member_lazy(&mut self, code: &Code, x: Handle, set: P) -> Result<bool, Error> {
        match code.nodes.get(set as usize) {
            // TLC's `SetPredValue.member`: the domain first, then the
            // predicate on the element.
            Some(Node::Filter { .. })
                if code.kept_filters.contains(&set) || self.left_empty(code, set) =>
            {
                Err(Error::unsupported(EMPTY_FILTER_REUSED))
            }
            Some(Node::Filter { bind, pred, .. }) => {
                if !self.member_lazy(code, x, bind.domain)? {
                    return Ok(false);
                }
                let mark = self.saved.len();
                for &s in &bind.slots {
                    let v = self.slot(s);
                    self.saved.push(v);
                }
                let r = self
                    .bind_one(bind, x)
                    .and_then(|()| self.eval_bool(code, *pred));
                for (k, &s) in bind.slots.iter().enumerate() {
                    let v = self.saved.get(mark + k).copied().unwrap_or(Handle::EMPTY);
                    self.set_slot(s, v);
                }
                self.saved.truncate(mark);
                r
            }
            // `SetOfFcnsValue.member` over a range TLC keeps lazy: the
            // domain is built as in `[S -> T]`, then each value is tested
            // against the range as membership in it is decided (#1740).
            Some(Node::FcnSet(d, r)) => {
                let (d, r) = (*d, *r);
                let dom = self.eval_component(code, d)?;
                let Some(vals) =
                    self.fcn_set_values(x, dom, &mut |m: &mut Self| m.eval_component(code, r))?
                else {
                    return Ok(false);
                };
                for e in vals {
                    if !self.member_lazy(code, e, r)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            // `SetCupValue`, `SetCapValue`, `SetDiffValue`: short-circuit, left
            // operand first.
            Some(Node::SetBin(op, a, b)) => {
                let (op, mut a, mut b) = (*op, *a, *b);
                // TLC's `\cup` puts the operand it holds as a set first.
                if op == SetOp::Cup && code.kept.contains(&a) && !code.kept.contains(&b) {
                    (a, b) = (b, a);
                }
                let left = self.member_lazy(code, x, a)?;
                match op {
                    SetOp::Cup if left => Ok(true),
                    SetOp::Cap | SetOp::Minus if !left => Ok(false),
                    SetOp::Cup | SetOp::Cap => self.member_lazy(code, x, b),
                    SetOp::Minus => Ok(!self.member_lazy(code, x, b)?),
                }
            }
            // A thunk not yet forced is not forced: TLC's value behind it is
            // the lazy set.
            Some(Node::Lazy { slot, body }) => {
                let v = self.slot(*slot);
                if v.is_empty() {
                    self.member_lazy(code, x, *body)
                } else {
                    // Enumerating a filter replaces its domain in TLC, and the
                    // slot does not say what forced it.
                    if self.is_empty_set(v) && Self::draws_from(code, *body, true) {
                        return Err(Error::unsupported(EMPTY_FILTER_REUSED));
                    }
                    self.member_kept(code, x, *body, v)
                }
            }
            Some(Node::Scope { reset, body }) => {
                for &s in reset {
                    self.set_slot(s, Handle::EMPTY);
                }
                self.member_lazy(code, x, *body)
            }
            // The compiler emits `InLazy` only for sets TLC certainly keeps
            // lazy, so deciding membership structurally is exactly TLC's
            // evaluation: no speculation.
            Some(Node::Spec(b)) => self.member_lazy(code, x, *b),
            // A primed definition's site is decided on its body, as the
            // inline body is: the test builds nothing to cache
            // (`Compiler::lazy_set`).
            Some(Node::Memo { site, body })
                if code.sites.get(*site as usize).is_some_and(|s| s.candidate) =>
            {
                self.member_lazy(code, x, *body)
            }
            Some(Node::If(c, a, b)) => {
                let taken = if self.eval_bool(code, *c)? { *a } else { *b };
                self.member_lazy(code, x, taken)
            }
            Some(Node::Case(arms, other)) => {
                for &(guard, value) in arms {
                    if self.eval_bool(code, guard)? {
                        return self.member_lazy(code, x, value);
                    }
                }
                match *other {
                    Some(value) => self.member_lazy(code, x, value),
                    None => Err(eval_err("TLC encountered a CASE with no conditions true")),
                }
            }
            // `UnionValue.member` asks the sets in TLC's order, which decides
            // between TRUE and an error.
            Some(&Node::BigUnion(sets)) => {
                let Some(Node::SetEnum(sets)) = code.nodes.get(sets as usize) else {
                    return self.member_whole(code, x, set);
                };
                let (mut found, mut failed) = (false, None);
                for &s in sets {
                    match self.member_lazy(code, x, s) {
                        Ok(held) => found |= held,
                        Err(e) if e.is_too_large() => return Err(e),
                        Err(e) => failed = failed.or(Some(e)),
                    }
                }
                match failed {
                    None => Ok(found),
                    Some(e) if !found => Err(e),
                    Some(_) => Err(Error::unsupported(UNION_PART_UNTESTED)),
                }
            }
            Some(Node::Memo { body, .. }) => {
                let value = self.eval(code, set)?;
                self.member_kept(code, x, *body, value)
            }
            _ => self.member_whole(code, x, set),
        }
    }

    /// Membership in the value of the set node `set`, or in its elements when
    /// it is too large to build.
    fn member_whole(&mut self, code: &Code, x: Handle, set: P) -> Result<bool, Error> {
        match self.eval(code, set).and_then(|s| self.member(x, s)) {
            Err(e) if e.is_too_large() => self.member_large(code, x, set, e),
            r => r,
        }
    }

    /// Evaluates a memo site's body through its table.
    fn memo_eval(&mut self, code: &Code, site: u32, body: P) -> Result<Handle, Error> {
        let Some(s) = code.sites.get(site as usize) else {
            return self.eval(code, body);
        };
        // A site that is off or bypassed evaluates its body at each use, and
        // a chain of such values multiplies the uses: the limits still hold.
        if s.candidate {
            self.charge(1)?;
        }
        // Step sites intern primed keys even when opts.memo is false. Candidate
        // spill owns transient values instead, so bypass before any promotion.
        if self.heap.speculative {
            return self.eval(code, body);
        }
        if !(self.opts.memo || s.step) || !self.memo.active(site) {
            return self.eval(code, body);
        }
        // A candidate site's persistent copies are charged to a bounded
        // budget; once it is spent the site is off (`Memo::charge_kept`).
        if s.candidate && !self.memo.may_keep() {
            self.memo.charge_kept(site, 0);
            return self.eval(code, body);
        }
        let added = self.heap.cache.added;
        let mut key = [Handle::EMPTY; MAX_KEY];
        let mut n = 0;
        for &v in &s.vars {
            let h = self
                .s0
                .get(usize::from(v))
                .copied()
                .unwrap_or(Handle::EMPTY);
            if h.is_transient() || h.is_empty() || n >= MAX_KEY {
                self.memo.bypass(site);
                return self.eval(code, body);
            }
            key[n] = h;
            n += 1;
        }
        for &v in &s.primed {
            let h = self
                .s1
                .get(usize::from(v))
                .copied()
                .unwrap_or(Handle::EMPTY);
            // The successor's value is keyed by an exact persistent copy
            // (`Heap::intern_exact`): equal keys are equal representations.
            // The successor itself is left as it is.
            let h = match self.heap.intern_exact(h) {
                Ok(k) if !h.is_empty() && n < MAX_KEY => k,
                _ => {
                    if s.candidate {
                        self.charge_kept(site, added);
                    }
                    self.memo.bypass(site);
                    return self.eval(code, body);
                }
            };
            key[n] = h;
            n += 1;
        }
        for &sl in &s.slots {
            let mut h = self.slot(sl);
            if s.candidate && h.is_transient() {
                // A bound value computed for this state, as in
                // `\E m \in {<<y, 1>>} : ..`, is keyed as a primed one is.
                h = self.heap.intern_exact(h).unwrap_or(h);
            }
            if h.is_transient() || h.is_empty() || n >= MAX_KEY {
                if s.candidate {
                    self.charge_kept(site, added);
                }
                self.memo.bypass(site);
                return self.eval(code, body);
            }
            key[n] = h;
            n += 1;
        }
        if s.candidate {
            self.charge_kept(site, added);
        }
        if let Some(r) = self.memo.get(site, &key[..n]) {
            return Ok(r);
        }
        let r = self.eval(code, body)?;
        let added = self.heap.cache.added;
        // A step site keeps an exact persistent copy of its result; one
        // that cannot be kept (lazy) is returned uncached.
        let kept = if s.step && r.is_transient() {
            self.heap.intern_exact(r).unwrap_or(r)
        } else {
            r
        };
        if s.candidate {
            self.charge_kept(site, added);
        }
        if !kept.is_transient() {
            self.memo.put(site, &key[..n], kept);
        }
        Ok(kept)
    }

    /// Charges a candidate site for the store bytes this heap has added
    /// since `since` (`InternCache::added`, `Memo::charge_kept`).
    fn charge_kept(&mut self, site: u32, since: u64) {
        let bytes = self.heap.cache.added.saturating_sub(since);
        self.memo.charge_kept(site, bytes);
    }

    fn call(&mut self, code: &Code, p: P, fun: u32, args: &[P]) -> Result<Handle, Error> {
        self.charge(1)?;
        if self.depth >= MAX_CALL_DEPTH {
            return Err(call_depth_limit());
        }
        // Arguments can recursively call the same function too. Count their
        // activations and restore the counter on every success/error path.
        self.depth += 1;
        let result = self.call_inner(code, p, fun, args);
        self.depth -= 1;
        result
    }

    fn call_inner(&mut self, code: &Code, p: P, fun: u32, args: &[P]) -> Result<Handle, Error> {
        let Some(f) = code.funs.get(fun as usize) else {
            return Err(Error::internal("call of an unknown function"));
        };
        let vals = self.arguments(code, f, args)?;
        let cached = match &mut self.calls {
            Some(cache) if !self.heap.speculative && f.late.is_empty() => {
                let revision = self.heap.arena.cache_revision();
                if cache.revision != revision {
                    cache.results.clear();
                    cache.revision = revision;
                }
                cache.key.clear();
                cache.key.push(u64::from(fun));
                cache.key.extend(vals.iter().map(|h| h.0));
                if let Some(&r) = cache.results.get(cache.key.as_slice()) {
                    cache.hits += 1;
                    self.give_scratch(vals);
                    return Ok(r);
                }
                Some(cache.key.clone().into_boxed_slice())
            }
            _ => None,
        };
        let old = self.enter_call(p, f, vals, Some(self.in_enabled));
        let r = self.eval(code, f.body);
        if !f.late.is_empty() {
            self.activations.pop();
        }
        self.leave(old);
        if let (Some(key), Ok(h), Some(cache)) = (cached, &r, &mut self.calls)
            && cache.revision == self.heap.arena.cache_revision()
        {
            if cache.results.len() >= CALL_CACHE_ENTRIES {
                cache.results.clear();
            }
            cache.results.insert(key, *h);
        }
        r
    }

    /// The values of a call's arguments; a lazy operand has none.
    fn arguments(&mut self, code: &Code, f: &Fun, args: &[P]) -> Result<Vec<Handle>, Error> {
        let mut vals = self.take_scratch();
        for (i, &a) in args.iter().enumerate() {
            if f.late.get(i) == Some(&true) {
                vals.push(Handle::EMPTY);
                continue;
            }
            match self.eval_norm(code, a) {
                Ok(v) => vals.push(v),
                Err(e) => {
                    self.give_scratch(vals);
                    return Err(e.of_part());
                }
            }
        }
        Ok(vals)
    }

    /// Enters the frame of the call `p` of `f` with the argument values
    /// `vals`, returning the caller's base. `settled` is
    /// [`Activation::settled`].
    fn enter_call(&mut self, p: P, f: &Fun, vals: Vec<Handle>, settled: Option<u32>) -> usize {
        let old = self.enter(f.frame);
        for (i, &v) in vals.iter().enumerate() {
            #[allow(
                clippy::cast_possible_truncation,
                reason = "parameter counts are small"
            )]
            let i = i as u32;
            let s = match i.checked_sub(f.params) {
                None => i,
                Some(c) => f.caps.get(c as usize).copied().unwrap_or(i),
            };
            self.set_slot(s, v);
        }
        self.give_scratch(vals);
        if !f.late.is_empty() {
            self.activations.push(Activation {
                base: self.base,
                caller: old,
                call: p,
                settled,
            });
        }
        old
    }

    /// Runs `generate` on the body, as an action, of the recursive operator
    /// the `Node::Call` `p` calls, in the frame of that call. `generate`
    /// also gets the caller's frame and call depth, to which the rest of the
    /// action belongs.
    pub(crate) fn in_action_call(
        &mut self,
        code: &Code,
        p: P,
        generate: impl FnOnce(&mut Self, G, usize, usize) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let Some(Node::Call { fun, args }) = code.nodes.get(p as usize) else {
            return Err(Error::internal("an action call of another node"));
        };
        let Some((f, action)) = code
            .funs
            .get(*fun as usize)
            .and_then(|f| Some((f, f.action?)))
        else {
            return Err(Error::internal("an action call of a predicate"));
        };
        self.charge(1)?;
        if self.depth >= MAX_CALL_DEPTH {
            return Err(call_depth_limit());
        }
        let depth = self.depth;
        self.depth += 1;
        let r = self.arguments(code, f, args).and_then(|vals| {
            // The body assigns the successor its operands read.
            let old = self.enter_call(p, f, vals, None);
            let r = generate(self, action, old, depth);
            if !f.late.is_empty() {
                self.activations.pop();
            }
            self.leave(old);
            r
        });
        self.depth = depth;
        r
    }

    /// The call with lazy operands whose frame is current.
    fn activation(&self) -> Result<Activation, Error> {
        self.activation_at(self.base)
    }

    fn activation_at(&self, base: usize) -> Result<Activation, Error> {
        self.activations
            .iter()
            .rev()
            .find(|a| a.base == base)
            .copied()
            .ok_or_else(|| Error::internal("a lazy operand outside its call"))
    }

    /// The expression of the running call's argument `arg`.
    fn operand(code: &Code, call: P, arg: u32) -> Result<P, Error> {
        match code.nodes.get(call as usize) {
            Some(Node::Call { args, .. }) => args.get(arg as usize).copied(),
            _ => None,
        }
        .ok_or_else(|| Error::internal("a lazy operand without its argument"))
    }

    /// `Node::Late`: the operand, evaluated in the caller's frame. Its value
    /// is kept while the successor is settled ([`Activation::settled`]).
    fn late(&mut self, code: &Code, slot: u32, arg: u32) -> Result<Handle, Error> {
        let a = self.activation()?;
        let kept = a.settled == Some(self.in_enabled);
        if kept {
            let v = self.slot(slot);
            if !v.is_empty() {
                return Ok(v);
            }
        }
        let operand = Self::operand(code, a.call, arg)?;
        self.base = a.caller;
        let r = self.eval_norm(code, operand);
        self.base = a.base;
        let v = r?;
        if kept {
            if v.is_transient() {
                self.transient_slots.push(self.base + slot as usize);
            }
            self.set_slot(slot, v);
        }
        Ok(v)
    }

    /// The generator of the lazy operand `arg` of the call running in the
    /// frame `base`, and the frame it runs in: that of the caller which wrote
    /// the operand, when several calls passed it on. `None` when it only
    /// tests.
    pub(crate) fn late_action(
        &self,
        code: &Code,
        mut base: usize,
        mut arg: u32,
    ) -> Result<Option<(usize, G)>, Error> {
        loop {
            let a = self.activation_at(base)?;
            let p = Self::operand(code, a.call, arg)?;
            base = a.caller;
            match code.nodes.get(p as usize) {
                Some(Node::Late { arg: next, .. }) => arg = *next,
                _ => return Ok(code.late_actions.get(&p).map(|&g| (base, g))),
            }
        }
    }

    /// The variable `x` when the lazy operand is `x'` itself, possibly
    /// passed on through several calls.
    pub(crate) fn late_variable(
        &mut self,
        code: &Code,
        mut arg: u32,
    ) -> Result<Option<u16>, Error> {
        let base = self.base;
        let found = loop {
            let a = match self.activation() {
                Ok(a) => a,
                Err(e) => break Err(e),
            };
            let operand = Self::operand(code, a.call, arg).map(|mut p| {
                loop {
                    match code.nodes.get(p as usize) {
                        Some(Node::Scope { body, .. } | Node::Memo { body, .. }) => p = *body,
                        node => break node,
                    }
                }
            });
            match operand {
                Ok(Some(Node::Primed(var))) => break Ok(Some(*var)),
                Ok(Some(Node::Late { arg: next, .. })) => {
                    self.base = a.caller;
                    arg = *next;
                }
                Ok(_) => break Ok(None),
                Err(e) => break Err(e),
            }
        };
        self.base = base;
        found
    }

    // ------------------------------------------------------------------
    // Sets
    // ------------------------------------------------------------------

    /// Refuses a just-built set whose elements TLC cannot all compare
    /// (`compare::check_set`).
    fn checked_set(&mut self, s: Handle) -> Result<Handle, Error> {
        compare::require_materialized(&self.heap, &[s])?;
        if s.is_compound() {
            if self.heap.store().semantics().tlc_comparisons {
                compare::check_set(&self.heap, self.heap.view(s).data)?;
            } else if let Some(mut kept) =
                compare::check_identity(&self.heap, self.heap.view(s).data)?
            {
                return Ok(self.heap.set_from(&mut kept));
            }
        }
        Ok(s)
    }

    /// The set `r` (just built by [`Heap::set_from`], unchecked) as the
    /// default profile keeps it: built when its element identity is
    /// settled, otherwise an unbuilt enumeration (ADR 0172 rule 1) of the
    /// same elements, which membership, `\A`/`\E` and the set operators
    /// read as written and any other use demands. Under TLC's comparisons,
    /// [`Self::checked_set`].
    fn built_or_unbuilt(&mut self, r: Handle) -> Result<Handle, Error> {
        if self.heap.store().semantics().tlc_comparisons || !r.is_compound() {
            return self.checked_set(r);
        }
        compare::require_comparable(&self.heap, &[r])?;
        // An enumeration whose identity needs an equality TLA+ leaves
        // open, or one the user's typing forbids, stays unbuilt.
        match compare::check_identity(&self.heap, self.heap.view(r).data) {
            Ok(None) => Ok(r),
            Ok(Some(mut kept)) => Ok(self.heap.set_from(&mut kept)),
            Err(_) => {
                let data = self.heap.view(r).data.to_vec();
                if !self.heap.arena.try_room(data.len()) {
                    return Err(Error::no_room());
                }
                Ok(self.heap.set_enum(&data))
            }
        }
    }

    /// The set of the normalized `elems`, as [`Self::built_or_unbuilt`]
    /// keeps it.
    fn written_set(&mut self, mut elems: Vec<Handle>) -> Result<Handle, Error> {
        compare::require_comparable(&self.heap, &elems)?;
        self.sort_distinct(&mut elems)?;
        let r = self.heap.set_sorted(&elems);
        self.built_or_unbuilt(r)
    }

    /// The elements of an unbuilt enumeration (ADR 0172 rule 1) as written:
    /// sorted and distinct as values. `None` for any other value, and under
    /// TLC's comparisons, which never leave one unbuilt.
    pub(crate) fn written(&self, h: Handle) -> Option<Vec<Handle>> {
        (!self.heap.store().semantics().tlc_comparisons
            && self.heap.kind(h) == Some(Kind::SetEnum)
            && !crate::eq3::reading_active())
        .then(|| self.heap.view(h).data.to_vec())
    }

    /// The elements of a finite set, an unbuilt enumeration's as written.
    pub(crate) fn written_elements(&mut self, h: Handle) -> Result<Vec<Handle>, Error> {
        match self.written(h) {
            Some(elems) => Ok(elems),
            None => self.work_elements(h),
        }
    }

    /// `a \in s` for a set `s` with an effect, which is evaluated once. Where
    /// the answer depends on an equality TLA+ leaves open, the readings compare
    /// the two values.
    fn member_once(&mut self, code: &Code, a: P, s: P) -> Result<bool, Error> {
        let x = self.eval(code, a)?;
        if self.written(x).is_none() {
            let x = self.work_norm(x)?;
            if let Some(found) = self.member_literal(code, x, s)? {
                return Ok(found);
            }
            return self.member_or_lazy(code, x, s);
        }
        let set = self.eval(code, s)?;
        let member = |m: &mut Self| {
            let x = m.work_norm(x)?;
            m.member(x, set)
        };
        match member(self) {
            Err(e) if crate::eq3::is_open(&e) => self
                .settle_jointly(e, member, |_, b| {
                    if b { "TRUE" } else { "FALSE" }.to_owned()
                })
                .map_err(Error::unproven),
            r => r,
        }
    }

    /// `x \in s`. Where a typed model value stops it beside a value that `s` may
    /// not hold, as `"a"` in `{k \in ({"a"} \ {1}) : "a" = 1}`, `x` is compared
    /// with the elements of `s` under each reading of what TLA+ leaves open. The
    /// error stands unless all of them give one answer.
    fn member_or_lazy(&mut self, code: &Code, x: Handle, s: P) -> Result<bool, Error> {
        match self.member_or_built(code, x, s) {
            Err(e) if crate::eq3::is_typed(&e) => self.member_of_listed(code, x, s, e),
            answer => answer,
        }
    }

    fn member_of_listed(
        &mut self,
        code: &Code,
        x: Handle,
        s: P,
        error: Error,
    ) -> Result<bool, Error> {
        if !self.kleene() || self.debugger.is_some() || crate::eq3::reading_active() {
            return Err(error);
        }
        let run = |m: &mut Self| {
            let set = m.eval(code, s)?;
            m.member(x, set)
        };
        match self.under_readings(run, |_, _| String::new())?.0 {
            dive_value::readings::Verdict::Agreed(Shown(found, _)) => Ok(found),
            _ => Err(error),
        }
    }

    /// `x \in s`. In the default profile, when building `s` stops on an
    /// identity TLA+ leaves open, membership is decided on the set's
    /// expression instead ([`Self::member_built`]): `TRUE \in {y \in {TRUE,
    /// 1} : y = TRUE}` holds whatever `TRUE = 1` means (ADR 0172 rule 1).
    fn member_or_built(&mut self, code: &Code, x: Handle, s: P) -> Result<bool, Error> {
        let tested = match code.nodes.get(s as usize) {
            Some(Node::Powerset(base)) => *base,
            _ => s,
        };
        if self.filters_large(code, tested)? {
            match self.member_large(code, x, s, large::unlisted()) {
                Err(e) if e.is_too_large() => {}
                r => return r,
            }
        }
        let set = match self.eval(code, s) {
            Ok(set) => set,
            Err(e)
                if crate::eq3::is_open(&e)
                    && self.debugger.is_none()
                    && !self.heap.store().semantics().tlc_comparisons =>
            {
                return self.member_built(code, x, s);
            }
            Err(e) if e.is_too_large() => return self.member_large(code, x, s, e),
            Err(e) => return Err(e),
        };
        self.member(x, set)
    }

    /// A filter's predicate on `x`, with the bound slots restored after.
    fn filter_pred(&mut self, code: &Code, bind: &Bind, pred: P, x: Handle) -> Result<bool, Error> {
        let mark = self.saved.len();
        for &s in &bind.slots {
            let v = self.slot(s);
            self.saved.push(v);
        }
        let r = self
            .bind_one(bind, x)
            .and_then(|()| self.eval_bool(code, pred));
        for (k, &s) in bind.slots.iter().enumerate() {
            let v = self.saved.get(mark + k).copied().unwrap_or(Handle::EMPTY);
            self.set_slot(s, v);
        }
        self.saved.truncate(mark);
        r
    }

    /// Strong-Kleene `a \/ b` over two membership tests (ADR 0172): TRUE
    /// when either side is TRUE, whatever the other; FALSE when both are;
    /// otherwise open, as a connective's open operands are ([`Open`]).
    fn kleene_or(
        &mut self,
        a: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
        b: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        self.kleene_pair(a, b, true)
    }

    /// Strong-Kleene `a /\ b` over two membership tests (ADR 0172), as
    /// [`Self::kleene_or`].
    fn kleene_and(
        &mut self,
        a: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
        b: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        self.kleene_pair(a, b, false)
    }

    /// `a \/ b` (`or`) or `a /\ b`: the first side that decides wins, the
    /// right side evaluated only when the left one does not.
    fn kleene_pair(
        &mut self,
        a: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
        b: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
        or: bool,
    ) -> Result<bool, Error> {
        let mut open = Open::default();
        match self.kleene_try(&mut open, |m| a(m)) {
            Err(e) if or && crate::eq3::is_typed(&e) => {
                return if b(self)? { Ok(true) } else { Err(e) };
            }
            Err(e) => return Err(e),
            Ok(Some(held)) if held == or => return Ok(or),
            Ok(_) => {}
        }
        if self.kleene_try(&mut open, |m| b(m))? == Some(or) {
            return Ok(or);
        }
        open.error().map_or(Ok(!or), Err)
    }

    /// `x \in S` in the default profile for a function `x` and a set `S` of
    /// functions on the domain `names` whose value at `names[i]` lies in
    /// `set_at(i)`, where the domains of `x` and `S` may be one set only
    /// under an identification TLA+ leaves open (`<<1>> \in [a : {1}]`
    /// holds iff `1 = "a"`).
    fn open_fcn_member(
        &mut self,
        x: Handle,
        names: &[Handle],
        set_at: &dyn Fn(usize) -> Handle,
        what: &str,
    ) -> Result<bool, Error> {
        compare::require_materialized(&self.heap, &[x])?;
        let v = self.heap.view(x);
        let (keys, vals): (Vec<Handle>, Vec<Handle>) = if v.kind == Kind::IntFcn {
            (v.lo..)
                .zip(v.data.iter().copied())
                .filter_map(|(k, x)| Handle::int(k).map(|k| (k, x)))
                .unzip()
        } else {
            (v.keys().to_vec(), v.values().to_vec())
        };
        let (atoms, domain, matrix) = {
            let mut kernel = crate::eq3::Kernel::new(&self.heap);
            let (domain, matrix) = kernel.domain_match(&keys, names)?;
            (kernel.into_atoms(), domain, matrix)
        };
        if domain == crate::eq3::Form::F {
            return Ok(false);
        }
        let mut parts = vec![domain];
        for (j, row) in matrix.into_iter().enumerate() {
            for (i, k) in row.into_iter().enumerate() {
                if k == crate::eq3::Form::F {
                    continue;
                }
                let inside = self.member(vals[j], set_at(i))?;
                parts.push(crate::eq3::Form::or(vec![
                    k.not(),
                    crate::eq3::Form::of(inside),
                ]));
            }
        }
        let form = crate::eq3::Form::and(parts);
        let mut kernel = crate::eq3::Kernel::with_atoms(&self.heap, atoms);
        compare::settle(
            &mut kernel,
            &form,
            &|| format!("{} \\in {what}", crate::eq3::show(&self.heap, x)),
            crate::TlcClass::GENERAL,
        )
    }

    /// `x \in {e1, ..., en}` in the default profile without building the
    /// set (ADR 0172 rule 1): `TRUE \in {1, TRUE}` holds whatever `TRUE = 1`
    /// means, although the set's own identity is open. `None` when `s` is
    /// not a set enumeration, under TLC's comparisons, or while a debugger
    /// observes the evaluation.
    fn member_literal(&mut self, code: &Code, x: Handle, s: P) -> Result<Option<bool>, Error> {
        if self.debugger.is_some() || self.heap.store().semantics().tlc_comparisons {
            return Ok(None);
        }
        let Some(Node::SetEnum(items)) = code.nodes.get(s as usize) else {
            return Ok(None);
        };
        let mut v = Vec::with_capacity(items.len());
        for &i in items {
            let e = self.eval_component(code, i)?;
            v.push(self.work_norm(e)?);
        }
        compare::require_materialized(&self.heap, &v)?;
        compare::require_materialized(&self.heap, &[x])?;
        if v.iter().any(|&e| self.heap.eq(e, x)) {
            return Ok(Some(true));
        }
        v.sort_unstable_by(|&a, &b| self.heap.cmp(a, b));
        v.dedup_by(|a, b| self.heap.eq(*a, *b));
        compare::member3(&self.heap, x, &v).map(Some)
    }

    /// A membership test of a value that is not a function in `set`, a set
    /// of functions, records, tuples or sequences: TLC's error under
    /// `--compat=tlc`, otherwise [`Self::open_kind_member`].
    fn non_fcn_member(&mut self, x: Handle, set: Handle, what: &str) -> Result<bool, Error> {
        if x.is_compound() && self.heap.view(x).kind.is_fcn() {
            return Ok(false);
        }
        if x.as_model_id().is_some() {
            return self.mv_member(x);
        }
        if !self.heap.store().semantics().tlc_comparisons {
            return self.open_kind_member(x, set, what, crate::eq3::Apart::Function);
        }
        Err(eval_err(&format!(
            "Attempted to check if a value that is not a function is in {what}"
        )))
    }

    /// `x \in set` in the default profile (ADR 0172), where `x` is of
    /// another kind than every element of `set` (a value that is not a
    /// function in a set of functions, or not a set in `SUBSET S`). FALSE
    /// when `set` is empty. Otherwise TLA+ does not say: `x` may be one of
    /// the elements or none of them, so the answer is `unspecified-value`.
    /// A string, or a set that holds a function or a string through a
    /// chain of set memberships (which foundation may separate from an
    /// element), is left to the readings ([`Self::reading_kind_member`]).
    fn open_kind_member(
        &mut self,
        x: Handle,
        set: Handle,
        what: &str,
        kind: crate::eq3::Apart,
    ) -> Result<bool, Error> {
        if self.member_set_empty(set, 0)? {
            return Ok(false);
        }
        if crate::eq3::reading_active() {
            return self.reading_kind_member(x, set, what, kind);
        }
        let shown = crate::eq3::show(&self.heap, x);
        let class = compare::class(&self.heap, x);
        if class == compare::Class::Str
            || (class == compare::Class::Set && self.holds_fcn_or_str(x, 0))
        {
            return Err(crate::eq3::undecided(&format!(
                "membership of {shown} in {what}"
            )));
        }
        let noun = match kind {
            crate::eq3::Apart::Function => "function",
            crate::eq3::Apart::Set => "set",
        };
        Err(crate::eq3::unspecified(
            crate::TlcClass::GENERAL,
            &format!(
                "membership of {shown} in {what} is TRUE if {shown}, which is not a {noun}, equals one of its elements and FALSE otherwise; TLA+ does not say which"
            ),
        ))
    }

    /// [`Self::open_kind_member`] under an assumed reading, which decides
    /// whether `x` is each element of the nonempty `set`. Past a list of
    /// elements that is not complete (`Seq(S)`, or more than 64 elements),
    /// a run that freely decides `x` is not an element assumes `x` is of no
    /// such kind at all, as `x \in Nat` assumes `x` is no integer: a
    /// partial run, which can witness an unspecified value but not an
    /// agreement. The validator decides the same.
    fn reading_kind_member(
        &mut self,
        x: Handle,
        set: Handle,
        what: &str,
        kind: crate::eq3::Apart,
    ) -> Result<bool, Error> {
        const LISTED: usize = 64;
        let shown = crate::eq3::show(&self.heap, x);
        let undecided = || crate::eq3::undecided(&format!("membership of {shown} in {what}"));
        let (candidates, complete) = match self.heap.kind(set) {
            // `Seq({})` is `{<<>>}`.
            Some(Kind::SeqSet) => {
                let base = self.heap.view(set).data[0];
                let only_empty = self.member_set_empty(base, 0)?;
                (vec![self.heap.tuple(&[])], only_empty)
            }
            // `{}` as a value: `Handle::EMPTY` names no value, and a library
            // call under the reading writes the candidate into its arguments.
            Some(Kind::Subset) if !self.heap.is_finite(set) => (vec![self.heap.empty_set()], false),
            _ if !self.heap.is_finite(set) => return Err(undecided()),
            _ => {
                let mut cursor = self.work_cursor(set)?;
                let mut listed = Vec::new();
                let mut complete = true;
                while let Some(e) = self.work_next(&mut cursor)? {
                    if listed.len() == LISTED {
                        complete = false;
                        break;
                    }
                    listed.push(e);
                }
                (listed, complete)
            }
        };
        let none = match kind {
            crate::eq3::Apart::Function => format!("{shown} is no function"),
            crate::eq3::Apart::Set => format!("{shown} is no set"),
        };
        if !complete {
            if crate::eq3::assumed(&none) {
                return Ok(false);
            }
            if crate::eq3::identified_inside(&self.heap, x) {
                return Err(undecided());
            }
        }
        for k in candidates {
            let mut kernel = crate::eq3::Kernel::new(&self.heap);
            let form = kernel.eq(x, k)?;
            match form.constant() {
                Some(false) => continue,
                Some(true) => return Ok(true),
                None => {}
            }
            let atom = || {
                format!(
                    "{} = {}",
                    crate::eq3::show(&self.heap, x),
                    crate::eq3::show(&self.heap, k)
                )
            };
            let before = crate::eq3::decision_count();
            if compare::settle(&mut kernel, &form, &atom, crate::TlcClass::GENERAL)? {
                return Ok(true);
            }
            if !complete && crate::eq3::free_since(before) {
                crate::eq3::assume_apart(x, kind, none);
                return Ok(false);
            }
        }
        if complete {
            Ok(false)
        } else {
            Err(undecided())
        }
    }

    /// Whether the set `h` is empty, for [`Self::open_kind_member`]: from
    /// the operands of a function, record, product, sequence or powerset
    /// set, otherwise by looking for a first element.
    fn member_set_empty(&mut self, h: Handle, depth: u8) -> Result<bool, Error> {
        if !h.is_compound() {
            return Ok(compare::class(&self.heap, h) == compare::Class::Set);
        }
        if depth >= 64 {
            return Err(crate::eq3::undecided(
                "the emptiness of a deeply nested set",
            ));
        }
        self.once(crate::walk::Question::MemberEmpty, h, |m| {
            m.member_set_empty_whole(h, depth)
        })
    }

    fn member_set_empty_whole(&mut self, h: Handle, depth: u8) -> Result<bool, Error> {
        let view = self.heap.view(h);
        let (kind, lo, data) = (view.kind, view.lo, view.data.to_vec());
        match kind {
            Kind::Set | Kind::SetEnum => Ok(data.is_empty()),
            Kind::Interval if data.first().and_then(|v| v.as_int()).is_some() => {
                Ok(data.first().and_then(|v| v.as_int()) < Some(lo))
            }
            Kind::Nat | Kind::Int | Kind::Subset | Kind::SeqSet => Ok(false),
            Kind::Minus => match self.minus_extent(h, 0)? {
                Extent::Empty => Ok(true),
                Extent::Infinite => Ok(false),
                Extent::Unknown => Err(crate::eq3::undecided(
                    "the emptiness of a difference of infinite sets",
                )),
            },
            Kind::FcnSet => Ok(!self.member_set_empty(data[0], depth + 1)?
                && self.member_set_empty(data[1], depth + 1)?),
            Kind::Product | Kind::RecSet => {
                let start = if kind == Kind::RecSet {
                    data.len() / 2
                } else {
                    0
                };
                for &factor in &data[start..] {
                    if self.member_set_empty(factor, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => {
                let mut cursor = self.work_cursor(h)?;
                Ok(self.work_next(&mut cursor)?.is_none())
            }
        }
    }

    /// Whether the set `h` holds a function or a string through a chain of
    /// set memberships; TRUE for a set whose elements it does not list.
    fn holds_fcn_or_str(&self, h: Handle, depth: u8) -> bool {
        match compare::class(&self.heap, h) {
            compare::Class::Fcn | compare::Class::Str => true,
            compare::Class::Set if h.is_compound() => {
                let view = self.heap.view(h);
                match view.kind {
                    Kind::Set | Kind::SetEnum if depth < 64 => view
                        .data
                        .iter()
                        .any(|&e| self.holds_fcn_or_str(e, depth + 1)),
                    Kind::Interval | Kind::BigRange | Kind::Nat | Kind::Int => false,
                    _ => true,
                }
            }
            _ => false,
        }
    }

    /// The values of `x` when it is a function over exactly `dom`, which
    /// `SetOfFcnsValue.member` then tests against the range one by one;
    /// `None` when `x` is in no set of functions over `dom`.
    ///
    /// `rng` gives the range on demand, for the default profile's answer
    /// when `x` is no function ([`Self::non_fcn_member`]); under a reading
    /// that makes `x` a member, there are no values left to test.
    fn fcn_set_values(
        &mut self,
        x: Handle,
        dom: Handle,
        rng: &mut dyn FnMut(&mut Self) -> Result<Handle, Error>,
    ) -> Result<Option<Vec<Handle>>, Error> {
        if !x.is_compound() || !self.heap.view(x).kind.is_fcn() {
            let set = if self.heap.store().semantics().tlc_comparisons {
                Handle::EMPTY
            } else {
                let rng = rng(self)?;
                self.heap.symbolic(Kind::FcnSet, 0, &[dom, rng])
            };
            // A member with nothing left to test has no values to test.
            return self
                .non_fcn_member(x, set, "a set of functions")
                .map(|member| member.then(Vec::new));
        }
        let d = self.domain(x)?;
        let d = self.work_norm(d)?;
        let dom = self.work_norm(dom)?;
        if !self.heap.eq(d, dom) {
            // TLC compares the domains with `equals`, which may fail.
            if self.heap.store().semantics().tlc_comparisons {
                compare::equals(&self.heap, d, dom)?;
                return Ok(None);
            }
            if self.difference_domain(d, dom)? != Some(true) {
                return Ok(None);
            }
        }
        Ok(Some(self.heap.view(x).values().to_vec()))
    }

    /// `x \in [dom -> rng]` when `x` is a function whose domain is seen to be
    /// `dom` without building it as a set; `None` leaves the test to the
    /// general case.
    fn fcn_on_domain_in(
        &mut self,
        x: Handle,
        dom: Handle,
        rng: Handle,
    ) -> Result<Option<bool>, Error> {
        if self.fuel != u64::MAX || !x.is_compound() || !dom.is_compound() {
            return Ok(None);
        }
        let (f, keys) = (self.heap.view(x), self.heap.view(dom));
        let n = f.len();
        let same = match (f.kind, keys.kind) {
            (Kind::IntFcn, Kind::Interval) if n > 0 => {
                let last = i64::try_from(n).ok().and_then(|n| f.lo.checked_add(n - 1));
                keys.lo == f.lo && last.is_some() && keys.data[0].as_int() == last
            }
            (Kind::IntFcn, Kind::Set) if n > 0 => {
                keys.data.len() == n && (f.lo..).zip(keys.data).all(|(k, e)| e.as_int() == Some(k))
            }
            (Kind::Fcn, Kind::Set) => f.keys() == keys.data,
            _ => false,
        };
        if !same {
            return Ok(None);
        }
        if rng.is_compound() {
            let range = self.heap.view(rng);
            if range.kind == Kind::Interval
                && let Some(hi) = range.data[0].as_int()
                && f.values().iter().all(|e| e.as_int().is_some())
            {
                let inside = |e: &Handle| e.as_int().is_some_and(|i| range.lo <= i && i <= hi);
                let member = f.values().iter().all(inside);
                self.charge(n)?;
                return Ok(Some(member));
            }
        }
        self.charge(n)?;
        for i in 0..n {
            let e = self.heap.view(x).values()[i];
            if !self.member(e, rng)? {
                if self.values_move(x) {
                    let rest = self.heap.view(x).values()[i + 1..].to_vec();
                    self.try_rest(&rest, |m, e| m.member(e, rng))?;
                }
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// `ModelValue.modelValueMember`: an untyped model value is in no set of
    /// another kind; a typed one is TLC's error.
    fn mv_member(&self, x: Handle) -> Result<bool, Error> {
        if compare::mv_type(&self.heap, x).is_none() {
            return Ok(false);
        }
        Err(general(
            "Attempted to check if the typed model value is an element of a set of another kind",
        ))
    }

    /// Whether `x` (normalized) is in `set`.
    ///
    /// # Errors
    /// `set` is not a set, or membership is undefined.
    pub fn member(&mut self, x: Handle, set: Handle) -> Result<bool, Error> {
        if !set.is_compound() {
            return Err(eval_err("membership in a value that is not a set"));
        }
        let kind = self.heap.view(set).kind;
        if x.is_compound()
            && matches!(
                kind,
                Kind::Product | Kind::RecSet | Kind::FcnSet | Kind::SeqSet | Kind::Subset
            )
            && !self.heap.is_lazy(x)
            && !self.heap.is_lazy(set)
        {
            if let Some(found) = self.heap.walks.enter_pair(x, set) {
                return Ok(found);
            }
            let found = self.member_within(kind, x, set);
            self.heap.walks.leave_pair(x, set, found.as_ref().ok());
            return found;
        }
        self.member_within(kind, x, set)
    }

    /// [`Self::member`] in `set`, which is of `kind`.
    #[allow(clippy::too_many_lines, reason = "one arm per set kind")]
    fn member_within(&mut self, kind: Kind, x: Handle, set: Handle) -> Result<bool, Error> {
        if self.fuel != u64::MAX && kind == Kind::SetEnum {
            self.domain_work(set, false, 0)?;
        }
        if kind == Kind::SetEnum && !self.heap.store().semantics().tlc_comparisons {
            // An unbuilt enumeration (ADR 0172 rule 1): its elements are
            // sorted and distinct as values, and membership needs no
            // identity between them.
            compare::require_comparable(&self.heap, &[x])?;
            let data = self.heap.view(set).data.to_vec();
            compare::require_comparable(&self.heap, &data)?;
            if data.iter().any(|&e| self.heap.eq(e, x)) {
                return Ok(true);
            }
            return compare::member3(&self.heap, x, &data);
        }
        // A union over an unbuilt enumeration (ADR 0172 rule 1) is tested
        // side by side, never built.
        let unbuilt_union = kind == Kind::Union
            && self
                .heap
                .view(set)
                .data
                .iter()
                .any(|&h| self.written(h).is_some());
        if kind != Kind::Set
            && kind != Kind::Product
            && kind != Kind::Subset
            && !unbuilt_union
            && !self.opts.symbolic_member
            && self.heap.is_finite(set)
            && !self.heap.is_lazy(set)
        {
            let m = self.work_materialize_cached(set)?;
            return self.member(x, m);
        }
        let v = self.heap.view(set);
        // Where the reading makes `x` an integer, the set is asked for that.
        if matches!(v.kind, Kind::Interval | Kind::Nat | Kind::Int)
            && !self.heap.is_int(x)
            && let Some(integer) = crate::eq3::reading_integer(&self.heap, x)
        {
            return self.member(integer, set);
        }
        match v.kind {
            Kind::Set => {
                let indexed = if self.fuel == u64::MAX && !v.is_lazy() {
                    self.memo.member_index.search(&self.heap, set, x, v.data)?
                } else {
                    None
                };
                if indexed.is_none() {
                    for (h, flags) in [
                        (x, x.is_compound().then(|| self.heap.view(x).flags)),
                        (set, Some(v.flags)),
                    ] {
                        // A node carrying the cached proof is materialized
                        // (`compare::materialized` accepts it at once), and so
                        // is a recorded proven handle; only the others walk.
                        let proved = flags.is_some_and(|flags| {
                            flags & crate::node::flags::CONCRETE != 0 || self.proven(h)
                        });
                        if !proved {
                            compare::require_comparable(&self.heap, &[h])?;
                        }
                    }
                }
                let found = match indexed {
                    Some(found) => found,
                    // Both sides were proven materialized above, where equal
                    // values have equal hashes (the member index's
                    // admission). A small set is scanned by hash, and each
                    // hash match is confirmed by the canonical comparison.
                    None if x.is_compound()
                        && v.data.len() < SMALL_MEMBER_SCAN
                        && !self.heap.store.semantics().tlc_comparisons =>
                    {
                        let hash = self.heap.hash(x);
                        v.data
                            .iter()
                            .any(|&e| self.heap.hash(e) == hash && self.heap.cmp(e, x).is_eq())
                    }
                    None => v.data.binary_search_by(|&e| self.heap.cmp(e, x)).is_ok(),
                };
                if found {
                    return Ok(true);
                }
                if !self.heap.store().semantics().tlc_comparisons {
                    return compare::member3_cached(&self.heap, &mut self.memo, x, set, v.data);
                }
                self.heap.scan_poll(v.data.len())?;
                compare::miss_cached(&self.heap, &mut self.memo, x, set, v.data)?;
                Ok(false)
            }
            Kind::Interval => {
                let hi = v.data[0].as_int().unwrap_or(v.lo - 1);
                let lo = v.lo;
                match x.as_int() {
                    Some(i) => Ok(lo <= i && i <= hi),
                    // TLC answers FALSE for an empty interval, and for an
                    // untyped model value.
                    None if lo > hi => Ok(false),
                    None if x.as_model_id().is_some()
                        && compare::mv_type(&self.heap, x).is_none() =>
                    {
                        Ok(false)
                    }
                    // Bounds are inline, so a big integer is outside.
                    None if self.heap.is_int(x) => Ok(false),
                    None if !self.heap.store().semantics().tlc_comparisons => compare::int_member3(
                        &self.heap,
                        x,
                        (lo..=hi).take(64).filter_map(Handle::int),
                        &format!("{lo}..{hi}"),
                        hi.saturating_sub(lo) < 64,
                        crate::TlcClass::GENERAL,
                    ),
                    None => Err(general(
                        "Attempted to check if the value:\na value that is not an integer\nis in the integer interval",
                    )),
                }
            }
            Kind::BigRange => {
                let (lo, hi) = (v.data[0], v.data[1]);
                if self.heap.is_int(x) {
                    use std::cmp::Ordering::Greater;
                    return Ok(self.heap.int_cmp(lo, x) != Some(Greater)
                        && self.heap.int_cmp(x, hi) != Some(Greater));
                }
                // As for a nonempty interval.
                if x.as_model_id().is_some() {
                    return self.mv_member(x);
                }
                Err(general(
                    "Attempted to check if the value:\na value that is not an integer\nis in the integer interval",
                ))
            }
            Kind::Nat | Kind::Int if self.heap.is_int(x) => Ok(match x.as_int() {
                Some(i) => v.kind == Kind::Int || i >= 0,
                // A big integer: in `Int`, and in `Nat` when positive.
                None => {
                    v.kind == Kind::Int
                        || self
                            .heap
                            .int_cmp(x, Handle::int(0).unwrap_or(Handle::EMPTY))
                            == Some(std::cmp::Ordering::Greater)
                }
            }),
            Kind::Nat | Kind::Int if x.as_model_id().is_some() => self.mv_member(x),
            Kind::Nat | Kind::Int if !self.heap.store().semantics().tlc_comparisons => {
                compare::int_member3(
                    &self.heap,
                    x,
                    (0..64).filter_map(Handle::int),
                    if v.kind == Kind::Nat { "Nat" } else { "Int" },
                    false,
                    crate::TlcClass::eval_exception(2158),
                )
            }
            Kind::Nat | Kind::Int => Err(eval_exc(
                2158,
                "Attempted to check if the value:\na value that is not an integer\nis an element of Nat or Int.",
            )),
            Kind::Subset => {
                let base = v.data[0];
                let query_kind = self.heap.kind(x);
                if !matches!(query_kind, Some(Kind::Set | Kind::SetEnum | Kind::Interval)) {
                    if !self.heap.store().semantics().tlc_comparisons
                        && compare::class(&self.heap, x) != compare::Class::Set
                    {
                        if x.as_model_id().is_some() {
                            return self.mv_member(x);
                        }
                        return self.open_kind_member(x, set, "a powerset", crate::eq3::Apart::Set);
                    }
                    return Err(eval_err(
                        "Attempted to check if a non-enumerable value is an element of SUBSET",
                    ));
                }
                // SubsetValue.member demands the query's Enumerable.elements.
                // SetEnumValue's enumerator normalizes that actual receiver
                // before the first member call; it does not normalize the base.
                let mut elements = self.work_cursor(x)?;
                while let Some(e) = self.work_next(&mut elements)? {
                    if !self.member(e, base)? {
                        if self.order_moves(&[x]) {
                            let mut decided = self.decided();
                            while let Some(e) = self.work_next(&mut elements)? {
                                self.attempt(&mut decided, |m| m.member(e, base))?;
                            }
                        }
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Kind::SeqSet => {
                let base = v.data[0];
                if !x.is_compound() || !self.heap.view(x).kind.is_fcn() {
                    return self.non_fcn_member(x, set, "a set of sequences");
                }
                let xv = self.heap.view(x);
                if (xv.kind != Kind::IntFcn || xv.lo != 1)
                    && !self.heap.store().semantics().tlc_comparisons
                {
                    let n = xv.len();
                    let names: Vec<Handle> = (1..=n)
                        .filter_map(|i| i64::try_from(i).ok().and_then(Handle::int))
                        .collect();
                    return self.open_fcn_member(x, &names, &|_| base, "Seq");
                }
                let xv = self.heap.view(x);
                if xv.kind != Kind::IntFcn || xv.lo != 1 {
                    // TLC fails on a function it cannot view as a tuple.
                    compare::guard_kind_member(
                        &self.heap,
                        "a membership test of a function that is not a sequence in Seq(S)",
                    )?;
                    return Ok(false);
                }
                let vals = xv.data.to_vec();
                for e in vals {
                    if !self.member(e, base)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Kind::FcnSet => {
                let (dom, rng) = (v.data[0], v.data[1]);
                if let Some(member) = self.fcn_on_domain_in(x, dom, rng)? {
                    return Ok(member);
                }
                if !self.heap.store().semantics().tlc_comparisons
                    && x.is_compound()
                    && self.heap.view(x).kind.is_fcn()
                {
                    let d = self.domain(x)?;
                    let d = self.work_norm(d)?;
                    if self.heap.kind(dom) == Some(Kind::SetEnum) {
                        // An unbuilt domain (ADR 0172 rule 1): the kernel
                        // compares `DOMAIN x` with it as written.
                        if !compare::equals(&self.heap, d, dom)? {
                            return Ok(false);
                        }
                        // `x` is itself a function over that domain, which
                        // the trace validator does not compare.
                        return Err(Error::unsupported(OPEN_DOMAIN_FUNCTIONS));
                    }
                    let dom_n = self.work_norm(dom)?;
                    let apart = !self.heap.eq(d, dom_n);
                    if apart && self.difference_domain(d, dom_n)? == Some(false) {
                        return Ok(false);
                    }
                    if apart && !self.heap.mentions_minus(dom_n) {
                        let names = self.work_elements(dom_n)?;
                        return self.open_fcn_member(x, &names, &|_| rng, "a set of functions");
                    }
                }
                let Some(vals) = self.fcn_set_values(x, dom, &mut |_: &mut Self| Ok(rng))? else {
                    return Ok(false);
                };
                for (i, &e) in vals.iter().enumerate() {
                    if !self.member(e, rng)? {
                        if self.values_move(x) {
                            self.try_rest(&vals[i + 1..], |m, e| m.member(e, rng))?;
                        }
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Kind::RecSet => {
                let n = v.data.len() / 2;
                let (names, sets) = (v.data[..n].to_vec(), v.data[n..].to_vec());
                if !x.is_compound() || !self.heap.view(x).kind.is_fcn() {
                    return self.non_fcn_member(x, set, "a set of records");
                }
                let xv = self.heap.view(x);
                if (xv.kind != Kind::Fcn || xv.keys().iter().any(|k| k.as_str_id().is_none()))
                    && xv.len() == names.len()
                    && !self.heap.store().semantics().tlc_comparisons
                {
                    let sets_at = sets.clone();
                    return self.open_fcn_member(x, &names, &|i| sets_at[i], "a set of records");
                }
                let xv = self.heap.view(x);
                if xv.kind != Kind::Fcn || xv.keys().iter().any(|k| k.as_str_id().is_none()) {
                    // TLC fails on a function it cannot view as a record.
                    compare::guard_kind_member(
                        &self.heap,
                        "a membership test of a function that is not a record in a set of records",
                    )?;
                    return Ok(false);
                }
                let keys = xv.keys().to_vec();
                if keys.len() != names.len()
                    || (!self.heap.store().semantics().tlc_comparisons && keys != names)
                {
                    return Ok(false);
                }
                let vals = xv.values().to_vec();
                for ((k, name), (e, s)) in
                    keys.into_iter().zip(names).zip(vals.into_iter().zip(sets))
                {
                    if k != name || !self.member(e, s)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Kind::Product => {
                let sets = v.data.to_vec();
                if !x.is_compound() || !self.heap.view(x).kind.is_fcn() {
                    return self.non_fcn_member(x, set, "a set of tuples");
                }
                let xv = self.heap.view(x);
                if xv.kind == Kind::Fcn
                    && xv.keys().iter().any(|k| k.as_int().is_none())
                    && xv.len() == sets.len()
                    && !self.heap.store().semantics().tlc_comparisons
                {
                    let names: Vec<Handle> = (1..=sets.len())
                        .filter_map(|i| i64::try_from(i).ok().and_then(Handle::int))
                        .collect();
                    let sets_at = sets.clone();
                    return self.open_fcn_member(x, &names, &|i| sets_at[i], "a set of tuples");
                }
                let xv = self.heap.view(x);
                if xv.kind == Kind::Fcn && xv.keys().iter().any(|k| k.as_int().is_none()) {
                    // TLC fails on a function over other values than integers.
                    compare::guard_kind_member(
                        &self.heap,
                        "a membership test of a function over non-integers in a set of tuples",
                    )?;
                }
                if xv.kind != Kind::IntFcn || xv.lo != 1 || xv.data.len() != sets.len() {
                    return Ok(false);
                }
                let vals = xv.data.to_vec();
                for (e, s) in vals.into_iter().zip(sets) {
                    if !self.member(e, s)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Kind::IntFcn | Kind::Fcn | Kind::Lambda => Err(eval_err("membership in a function")),
            Kind::BigInt => Err(eval_err("membership in a value that is not a set")),
            // TLC's `SetCupValue.member`: either side, left first.
            Kind::Union if v.lo == crate::convert::BOUND_RECORD_UNION => {
                match self.record_union_member(x, set) {
                    Err(e)
                        if e.kind() == crate::ErrorKind::Eval
                            && !self.heap.store().semantics().tlc_comparisons =>
                    {
                        // A field comparison may be undefined before another arm's
                        // label distinguishes it. Use the original concrete-set
                        // membership in that case, including its comparison policy.
                        let concrete = self.work_materialize_cached(set)?;
                        self.member(x, concrete)
                    }
                    result => result,
                }
            }
            Kind::Union if !self.heap.store().semantics().tlc_comparisons => {
                // Strong-Kleene in the default profile (ADR 0172): a side
                // that holds `x` decides it, whatever the other side says.
                let (a, b) = (v.data[0], v.data[1]);
                self.kleene_or(&mut |m| m.member(x, a), &mut |m| m.member(x, b))
            }
            Kind::Union => {
                let (a, b) = (v.data[0], v.data[1]);
                Ok(self.member(x, a)? || self.member(x, b)?)
            }
            // TLC's `SetDiffValue.member`: the left side first.
            Kind::Minus => {
                let (a, b) = (v.data[0], v.data[1]);
                if self.heap.store().semantics().tlc_comparisons {
                    return Ok(self.member(x, a)? && !self.member(x, b)?);
                }
                self.kleene_and(&mut |m| m.member(x, a), &mut |m| {
                    m.member(x, b).map(|found| !found)
                })
            }
            Kind::SetPred => Err(Error::unsupported(
                "membership in a lazy set predicate (the evaluator side is not built)",
            )),
            // TLC's unnormalized `SetEnumValue.member` is a linear scan whose
            // errors differ from a sorted search; its compat-order
            // comparison is not built.
            Kind::SetEnum => Err(Error::unsupported(
                "membership in a set enumeration TLC has not normalized (--compat=tlc)",
            )),
        }
    }

    fn record_union_member(&mut self, x: Handle, domain: Handle) -> Result<bool, Error> {
        if self.heap.kind(domain) == Some(Kind::Union) {
            let v = self.heap.view(domain);
            if v.lo == crate::convert::BOUND_RECORD_UNION {
                let [a, b] = *v.data else {
                    return Err(Error::internal("invalid closed record union"));
                };
                return Ok(self.record_union_member(x, a)? || self.record_union_member(x, b)?);
            }
        }
        self.member(x, domain)
    }

    fn set_bin(&mut self, op: SetOp, x: Handle, y: Handle) -> Result<Handle, Error> {
        if self.written(x).is_some() || self.written(y).is_some() {
            return self.set_bin_written(op, x, y);
        }
        let (x, y) = (self.work_norm(x)?, self.work_norm(y)?);
        let fx = self.heap.is_finite(x);
        let fy = self.heap.is_finite(y);
        for (s, finite) in [(x, fx), (y, fy)] {
            if finite && s.is_compound() {
                let n = self.heap.view(s).len();
                self.charge(n)?;
            }
        }
        match op {
            SetOp::Cup => {
                // TLC's `SetCupValue` stays lazy: membership is either
                // side's, and enumerating it fails as TLC's does.
                if !fx || !fy {
                    return Ok(self.heap.union(x, y));
                }
                if let Some(union) = self.union_concrete(x, y)? {
                    // Two sets of flat functions whose summaries agree: the
                    // union is settled and every element is materialized,
                    // so [`Self::built_or_unbuilt`] would keep it as built.
                    if union.is_compound()
                        && compare::union_settled(&self.heap, &mut self.union_memo, x, y)
                    {
                        return Ok(union);
                    }
                    return self.built_or_unbuilt(union);
                }
                let mut v = self.work_elements(x)?;
                for e in self.work_elements(y)? {
                    crate::heap::push_in_room(&mut v, e)?;
                }
                self.sort_distinct(&mut v)?;
                let r = self.heap.build_sorted(&v)?;
                drop(v);
                self.built_or_unbuilt(r)
            }
            SetOp::Cap => {
                let (a, b) = if fx {
                    (x, y)
                } else if fy {
                    (y, x)
                } else {
                    return Err(Error::unsupported("intersection of infinite sets"));
                };
                let mut out = Vec::new();
                for e in self.work_elements(a)? {
                    if self.member(e, b)? {
                        crate::heap::push_in_room(&mut out, e)?;
                    }
                }
                self.heap.build_sorted(&out)
            }
            SetOp::Minus => {
                if !fx {
                    return self.minus_symbolic(x, y);
                }
                if let Some(r) = self.minus_small(x, y)? {
                    return Ok(r);
                }
                let mut out = Vec::new();
                for e in self.work_elements(x)? {
                    if !self.member(e, y)? {
                        crate::heap::push_in_room(&mut out, e)?;
                    }
                }
                self.heap.build_sorted(&out)
            }
        }
    }

    /// Why the set `s` the heap cannot enumerate has no cardinality: a
    /// difference may be finite, so only it refuses.
    fn not_counted(&self, s: Handle) -> Error {
        if self.heap.holds_minus(s) {
            crate::heap::minus_enumerated()
        } else {
            cardinality_error()
        }
    }

    /// `x \ y` for an `x` that is not enumerable: TLC's `SetDiffValue`,
    /// which only answers membership.
    fn minus_symbolic(&mut self, x: Handle, y: Handle) -> Result<Handle, Error> {
        for h in [x, y] {
            if !h.is_compound() && compare::class(&self.heap, h) != compare::Class::Set
                || h.is_compound() && !self.heap.view(h).kind.is_set()
            {
                return Err(eval_err("a set difference with a value that is not a set"));
            }
            if self.heap.is_lazy(h) {
                return Err(Error::unsupported(
                    "the difference of an infinite set and a filter of an infinite set",
                ));
            }
        }
        Ok(self.heap.minus(x, y))
    }

    /// `UNION x` where `x` or one of its members is an unbuilt enumeration
    /// (ADR 0172 rule 1), read as written: the enumeration of the members'
    /// elements, kept as a union while some member is infinite.
    fn big_union_written(&mut self, x: Handle) -> Result<Handle, Error> {
        let mut members = Vec::new();
        for m in self.written_elements(x)? {
            members.push(if self.written(m).is_some() {
                m
            } else {
                self.work_norm(m)?
            });
        }
        if members.iter().any(|&m| !self.heap.is_finite(m)) {
            let mut it = members.into_iter();
            let Some(first) = it.next() else {
                return Err(Error::internal("an empty UNION with an infinite member"));
            };
            return Ok(it.fold(first, |acc, m| self.heap.union(acc, m)));
        }
        let mut out = Vec::new();
        for m in members {
            let es = self.written_elements(m)?;
            self.charge(es.len())?;
            out.extend(es);
        }
        self.written_set(out)
    }

    /// [`Self::set_bin`] with an unbuilt enumeration (ADR 0172 rule 1) among
    /// its operands, read as written: a union of finite sets is the
    /// enumeration of both operands' elements, and `\cap` and `\` keep the
    /// elements of a finite operand by their membership in the other. The
    /// result is built when its identity is settled, else left unbuilt.
    fn set_bin_written(&mut self, op: SetOp, x: Handle, y: Handle) -> Result<Handle, Error> {
        let x = if self.written(x).is_some() {
            x
        } else {
            self.work_norm(x)?
        };
        let y = if self.written(y).is_some() {
            y
        } else {
            self.work_norm(y)?
        };
        let (fx, fy) = (self.heap.is_finite(x), self.heap.is_finite(y));
        let (keep, a, b) = match op {
            SetOp::Cup if fx && fy => {
                let mut v = self.written_elements(x)?;
                v.extend(self.written_elements(y)?);
                self.charge(v.len())?;
                return self.written_set(v);
            }
            // Membership is either side's (`Machine::member`).
            SetOp::Cup => return Ok(self.heap.union(x, y)),
            SetOp::Cap if fx => (true, x, y),
            SetOp::Cap if fy => (true, y, x),
            SetOp::Cap => return Err(Error::unsupported("intersection of infinite sets")),
            SetOp::Minus if fx => (false, x, y),
            SetOp::Minus => return self.minus_symbolic(x, y),
        };
        let mut out = Vec::new();
        for e in self.written_elements(a)? {
            self.charge(1)?;
            if self.member(e, b)? == keep {
                out.push(e);
            }
        }
        self.written_set(out)
    }

    /// Merge canonical explicit operands; the caller retains identity/class checks.
    fn union_concrete(&mut self, x: Handle, y: Handle) -> Result<Option<Handle>, Error> {
        if !x.is_compound() || !y.is_compound() {
            return Ok(None);
        }
        let (left_view, right_view) = (self.heap.view(x), self.heap.view(y));
        if left_view.kind != Kind::Set
            || right_view.kind != Kind::Set
            || left_view.is_lazy()
            || right_view.is_lazy()
        {
            return Ok(None);
        }
        let capacity = left_view
            .data
            .len()
            .checked_add(right_view.data.len())
            .ok_or_else(|| Error::unsupported("set union address space"))?;
        let mut out = crate::heap::room_for(capacity)?;
        let (mut i, mut j) = (0, 0);
        while i < left_view.data.len() || j < right_view.data.len() {
            self.heap.work_poll()?;
            let value = match (left_view.data.get(i), right_view.data.get(j)) {
                (Some(&left), Some(&right)) => match self.heap.cmp(left, right) {
                    std::cmp::Ordering::Less => {
                        i += 1;
                        left
                    }
                    std::cmp::Ordering::Greater => {
                        j += 1;
                        right
                    }
                    std::cmp::Ordering::Equal => {
                        i += 1;
                        j += 1;
                        left
                    }
                },
                (Some(&left), None) => {
                    i += 1;
                    left
                }
                (None, Some(&right)) => {
                    j += 1;
                    right
                }
                (None, None) => return Err(Error::internal("union cursor past both operands")),
            };
            out.push(value);
        }
        self.heap.build_sorted(&out).map(Some)
    }

    /// `x \ y` for enumerated sets with `y` smaller than `x` (`S \ {e}` in
    /// a recursive fold): each element of `y` is looked up in `x`, instead
    /// of each element of `x` in `y`. The elements of `x` kept are checked
    /// against `y` as a failed membership test checks them
    /// ([`compare::miss`]), so errors are those of the general path.
    fn minus_small(&mut self, x: Handle, y: Handle) -> Result<Option<Handle>, Error> {
        if !x.is_compound() || !y.is_compound() {
            return Ok(None);
        }
        let (vx, vy) = (self.heap.view(x), self.heap.view(y));
        if vx.kind != Kind::Set || vy.kind != Kind::Set || vy.data.len() >= vx.data.len() {
            return Ok(None);
        }
        // The lookup below finds an element by its representation, and a
        // reading may make two of them one value.
        if crate::eq3::reading_active() {
            return Ok(None);
        }
        let (xs, ys) = (vx.data, vy.data);
        let mut drop = Vec::with_capacity(ys.len());
        for &z in ys {
            if let Ok(i) = xs.binary_search_by(|&e| self.heap.cmp(e, z)) {
                drop.push(i);
            }
        }
        drop.sort_unstable();
        let mut out = crate::heap::room_for(xs.len() - drop.len())?;
        for (i, &e) in xs.iter().enumerate() {
            if drop.binary_search(&i).is_err() {
                self.heap.scan_poll(ys.len())?;
                compare::miss(&self.heap, e, ys)?;
                out.push(e);
            }
        }
        self.heap.build_sorted(&out).map(Some)
    }

    /// `{x \in S : P}`. An element for which `P` is open leaves the filter open,
    /// once `P` has a value or is open for every other one.
    pub(crate) fn filter(
        &mut self,
        code: &Code,
        bind: &Bind,
        pred: P,
        subset: Option<P>,
    ) -> Result<Handle, Error> {
        self.building(|m| m.filter_built(code, bind, pred, subset))
    }

    fn filter_built(
        &mut self,
        code: &Code,
        bind: &Bind,
        pred: P,
        subset: Option<P>,
    ) -> Result<Handle, Error> {
        if let Some((mut cur, _)) = self.subset_cursor(code, subset)? {
            let room = self.heap.room();
            let mut out = Vec::new();
            while let Some(e) = self.work_next(&mut cur)? {
                self.charge(1)?;
                self.heap.keep(&room, &mut out, e)?;
            }
            return self.heap.build_sorted(&out);
        }
        // The cursor enumerates a symbolic domain in canonical order without
        // materializing it.
        let dom = match self.eval(code, bind.domain) {
            Err(e) if e.is_too_large() => return self.filter_large(code, bind, pred),
            r => r?,
        };
        if let Some(elems) = self.written(dom) {
            // An unbuilt domain (ADR 0172 rule 1) is filtered as written.
            let mut out = Vec::new();
            let mut open = Open::default();
            for e in elems {
                self.charge(1)?;
                let before = self.heap.mark();
                let forced = self.thunk_mark();
                self.bind_one(bind, e)?;
                let keep = self.kleene_try(&mut open, |m| m.eval_bool(code, pred))? == Some(true);
                if self.thunks_released(forced) {
                    self.heap.rollback(before);
                }
                if keep {
                    out.push(e);
                }
            }
            return open.error().map_or_else(|| self.written_set(out), Err);
        }
        if self.heap.interval_exceeds(dom, MAX_ENUMERATE) {
            return Err(Error::unsupported(
                "filtering an interval larger than dive's enumeration limit of 2147483647 elements",
            ));
        }
        let mut cur = self.work_cursor(dom)?;
        let room = self.heap.room();
        let mut out = Vec::new();
        let mut open = Open::default();
        loop {
            // Free a rejected candidate, and the predicate's transients, by
            // arena rollback. Only when no thunk was forced to a
            // transient meanwhile: its slot may hold a value built after the
            // mark.
            let before = self.heap.mark();
            let Some(e) = self.work_next(&mut cur)? else {
                break;
            };
            self.charge(1)?;
            let after = self.heap.mark();
            let forced = self.thunk_mark();
            self.bind_one(bind, e)?;
            let keep = self.kleene_try(&mut open, |m| m.eval_bool(code, pred))? == Some(true);
            if self.thunks_released(forced) {
                if keep {
                    self.heap.rollback(after);
                } else {
                    self.heap.rollback(before);
                }
            }
            if keep {
                self.heap.keep(&room, &mut out, e)?;
            }
        }
        match open.error() {
            Some(e) => Err(e),
            None => self.heap.build_sorted(&out),
        }
    }

    /// The cursor over `SUBSET F`, and `F`, of a proven filter rewrite
    /// (`Node::Filter::subset`), whose elements are exactly the filter's,
    /// in the same canonical order (the subsets of `F` keep their relative
    /// order among those of its superset). An evaluation error while
    /// building `F` declines, so that the filter itself raises the error
    /// TLC raises, where it raises it; `F`'s predicate is pure, so
    /// evaluating it again is unobservable.
    pub(crate) fn subset_cursor(
        &mut self,
        code: &Code,
        subset: Option<P>,
    ) -> Result<Option<(Cursor, Handle)>, Error> {
        let Some(set) = subset else {
            return Ok(None);
        };
        let before = self.heap.mark();
        let forced = self.thunk_mark();
        match self.eval_norm(code, set) {
            // An unbuilt literal (ADR 0172 rule 1) is bound as written.
            Ok(f)
                if self.heap.kind(f) == Some(Kind::SetEnum)
                    && !self.heap.store().semantics().tlc_comparisons =>
            {
                Ok(None)
            }
            Ok(f) => {
                let powerset = self.heap.symbolic(Kind::Subset, 0, &[f]);
                let cursor = self.work_cursor(powerset)?;
                Ok(Some((cursor, f)))
            }
            Err(e) if e.kind() == crate::ErrorKind::Eval => {
                if self.thunks_released(forced) {
                    self.heap.rollback(before);
                }
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// Binds one domain element to a bound group of one variable or a tuple
    /// pattern.
    pub(crate) fn bind_one(&mut self, bind: &Bind, e: Handle) -> Result<(), Error> {
        if bind.tuple {
            // Only a compound handle has a node to view: viewing a scalar
            // poisons the heap.
            let Some(v) = e.is_compound().then(|| self.heap.view(e)).filter(|v| {
                v.kind == Kind::IntFcn && v.lo == 1 && v.data.len() == bind.slots.len()
            }) else {
                return Err(eval_err("a tuple pattern does not match the element"));
            };
            let parts = v.data.to_vec();
            for (&s, p) in bind.slots.iter().zip(parts) {
                self.set_slot(s, p);
            }
        } else if let Some(&s) = bind.slots.first() {
            self.set_slot(s, e);
        }
        Ok(())
    }

    /// Binds the variables of `f[a \in S, <<b, c>> \in T]` to the parts of
    /// its argument, which is in the function's domain. Such an argument is
    /// the tuple of one value per variable or pattern, or the value itself
    /// when there is one pattern alone.
    fn bind_argument(&mut self, binds: &[Bind], x: Handle) -> Result<(), Error> {
        if let [bind] = binds
            && bind.tuple
        {
            return self.bind_one(bind, x);
        }
        if binds.is_empty() {
            return Ok(());
        }
        let mut parts = self.seq_vals(x)?.into_iter();
        let mut part = || {
            parts
                .next()
                .ok_or_else(|| Error::internal("an argument with too few parts"))
        };
        for bind in binds {
            if bind.tuple {
                let value = part()?;
                self.bind_one(bind, value)?;
            } else {
                for &slot in &bind.slots {
                    let value = part()?;
                    self.set_slot(slot, value);
                }
            }
        }
        Ok(())
    }

    /// The binding units of bound groups: one per variable of a plain group,
    /// one per tuple-pattern group; each with its domain's elements.
    /// The axes of a product, record set or function set whose value is
    /// empty whatever an unbuilt axis's identity (ADR 0172 rule 1), with each
    /// unbuilt axis built as written, so enumeration and size need no
    /// identity: `{1, TRUE} \X {}` and `[a : {1, TRUE}, b : {}]` are empty,
    /// and `[{} -> {1, TRUE}]` is `{<<>>}`. An unbuilt literal is never empty.
    fn settle_empty_axes(&mut self, axes: &mut [Handle], function_set: bool) {
        if self.heap.store().semantics().tlc_comparisons {
            return;
        }
        let unbuilt = |m: &Self, h: Handle| m.heap.kind(h) == Some(Kind::SetEnum);
        if !axes.iter().any(|&h| unbuilt(self, h)) {
            return;
        }
        let empty = |m: &Self, h: Handle| match m.heap.kind(h) {
            Some(Kind::Set) => m.heap.view(h).data.is_empty(),
            Some(Kind::Interval) => {
                let v = m.heap.view(h);
                v.data
                    .first()
                    .and_then(|hi| hi.as_int())
                    .is_some_and(|hi| hi < v.lo)
            }
            _ => false,
        };
        let settled = if function_set {
            empty(self, axes[0]) || (empty(self, axes[1]) && unbuilt(self, axes[0]))
        } else {
            axes.iter().any(|&h| empty(self, h))
        };
        if !settled {
            return;
        }
        for axis in axes.iter_mut() {
            if unbuilt(self, *axis) {
                let mut data = self.heap.view(*axis).data.to_vec();
                *axis = self.heap.set_from(&mut data);
            }
        }
    }

    /// Whether a `\A` binds over unbuilt enumerations: the default profile
    /// outside folding.
    fn unbuilt_domains(&self) -> bool {
        self.fuel == u64::MAX && !self.heap.store().semantics().tlc_comparisons
    }

    /// [`Self::units`] for a `\A` or `\E`, whose answer does not depend on
    /// whether two elements of a domain are one value: an unbuilt
    /// enumeration (ADR 0172 rule 1) binds its elements as written.
    fn units_unbuilt(
        &mut self,
        code: &Code,
        binds: &[Bind],
    ) -> Result<Vec<(Unit, Vec<Handle>)>, Error> {
        // Under an assumed reading every enumeration is built: the reading
        // decides which written elements are one.
        self.units_as(code, binds, !crate::eq3::reading_active())
    }

    pub(crate) fn units(
        &mut self,
        code: &Code,
        binds: &[Bind],
    ) -> Result<Vec<(Unit, Vec<Handle>)>, Error> {
        self.units_as(code, binds, false)
    }

    fn units_as(
        &mut self,
        code: &Code,
        binds: &[Bind],
        unbuilt: bool,
    ) -> Result<Vec<(Unit, Vec<Handle>)>, Error> {
        let mut out = Vec::new();
        for (bi, b) in binds.iter().enumerate() {
            let d = match code.nodes.get(b.domain as usize) {
                // A plan constant's enumeration is built once (bosco's
                // `\E r \in SUBSET (P \X M)`).
                Some(Node::Const(h)) if unbuilt && self.heap.kind(*h) == Some(Kind::SetEnum) => *h,
                Some(Node::Const(h)) if self.fuel == u64::MAX => {
                    self.heap.enumerate_constant(*h)?
                }
                _ => {
                    let d = self.eval(code, b.domain)?;
                    if unbuilt && self.heap.kind(d) == Some(Kind::SetEnum) {
                        d
                    } else {
                        self.work_norm(d)?
                    }
                }
            };
            let elems = if unbuilt && self.heap.kind(d) == Some(Kind::SetEnum) {
                let data = self.heap.view(d).data.to_vec();
                self.charge(data.len())?;
                data
            } else {
                self.work_elements(d)?
            };
            if b.tuple {
                out.push((
                    Unit {
                        bind: bi,
                        var: None,
                    },
                    elems,
                ));
            } else {
                for vi in 0..b.slots.len() {
                    self.charge(elems.len() + 1)?;
                    out.push((
                        Unit {
                            bind: bi,
                            var: Some(vi),
                        },
                        elems.clone(),
                    ));
                }
            }
        }
        Ok(out)
    }

    pub(crate) fn bind_unit(&mut self, binds: &[Bind], u: Unit, e: Handle) -> Result<(), Error> {
        let b = &binds[u.bind];
        match u.var {
            Some(vi) => {
                self.set_slot(b.slots[vi], e);
                Ok(())
            }
            None => self.bind_one(b, e),
        }
    }

    /// Visits every binding of the bound groups, the first variable fastest
    /// (TLC's `ContextEnumerator`), until `f` returns `false`.
    pub(crate) fn for_each_binding(
        &mut self,
        code: &Code,
        binds: &[Bind],
        f: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        if self.fuel != u64::MAX {
            return self.binding_stream(code, binds, f);
        }
        match self.units(code, binds) {
            Err(e) if e.is_too_large() => self.each_kept_binding(code, binds, f),
            units => self.each_unit_binding(binds, &units?, f),
        }
    }

    /// The bindings of a `\A`: in the default profile outside folding an
    /// unbuilt enumeration (ADR 0172 rule 1) binds its elements as written,
    /// since the answer does not depend on whether two are one value.
    ///
    /// # Errors
    /// As [`Self::for_each_binding`].
    pub(crate) fn forall_bindings(
        &mut self,
        code: &Code,
        binds: &[Bind],
        f: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        if self.unbuilt_domains() {
            return match self.units_unbuilt(code, binds) {
                Err(e) if e.is_too_large() => self.each_kept_binding(code, binds, f),
                units => self.each_unit_binding(binds, &units?, f),
            };
        }
        self.for_each_binding(code, binds, f)
    }

    /// Runs `f`, which keeps nothing it is given, under every binding of a
    /// `\A` or `\E`, until it returns `false`. A domain too large to list is
    /// visited instead.
    fn each_freed_binding(
        &mut self,
        code: &Code,
        binds: &[Bind],
        f: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        let units = if binds.iter().any(|b| self.large.contains(&b.domain)) {
            Err(large::unlisted())
        } else if self.unbuilt_domains() {
            self.units_unbuilt(code, binds)
        } else {
            self.units(code, binds)
        };
        match units {
            Err(e) if e.is_too_large() => self.each_binding(code, binds, &mut |m| {
                Ok(if f(m)? {
                    large::Visit::Next
                } else {
                    large::Visit::Stop
                })
            }),
            units => self.each_unit_binding(binds, &units?, f),
        }
    }

    /// Runs `f` under each combination of `units`' elements, the first unit
    /// varying fastest; `f` returns `false` to stop. Where a permutation can
    /// move the elements, `f` also runs, without effect, for those after a
    /// `false` ([`Self::attempt`]).
    pub(crate) fn each_unit_binding(
        &mut self,
        binds: &[Bind],
        units: &[(Unit, Vec<Handle>)],
        f: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        if units.iter().any(|(_, e)| e.is_empty()) {
            return Ok(true);
        }
        let mut idx = vec![0usize; units.len()];
        let mut decided: Option<Decided> = None;
        loop {
            self.charge(1)?;
            for (k, (u, elems)) in units.iter().enumerate() {
                self.bind_unit(binds, *u, elems[idx[k]])?;
            }
            if let Some(decided) = &mut decided {
                self.attempt(decided, &mut *f)?;
            } else if !f(self)? {
                let last = units.iter().zip(&idx).all(|((_, e), &i)| i + 1 == e.len());
                if last || !units.iter().any(|(_, e)| self.order_moves(e)) {
                    return Ok(false);
                }
                decided = Some(self.decided());
            }
            let mut k = 0;
            loop {
                if k == units.len() {
                    return Ok(decided.is_none());
                }
                idx[k] += 1;
                if idx[k] < units[k].1.len() {
                    break;
                }
                idx[k] = 0;
                k += 1;
            }
        }
    }

    pub(crate) fn existential_bindings(
        &mut self,
        code: &Code,
        binds: &[Bind],
        visit: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        if self.fuel == u64::MAX
            && let [bind] = binds
            && let Some(set) = bind.eligible
        {
            // The first guard is pure. If preparing its restricted domain
            // cannot be evaluated, let ordinary enumeration determine whether
            // and when the original action actually observes that failure.
            let cursor = match self.subset_cursor(code, Some(set)) {
                Err(e) if e.kind() == crate::ErrorKind::Unsupported => None,
                result => result?,
            };
            if let Some((mut cursor, base)) = cursor {
                let mut decided: Option<Decided> = None;
                loop {
                    let before = self.heap.mark();
                    let Some(element) = self.work_next(&mut cursor)? else {
                        break;
                    };
                    let forced = self.thunk_mark();
                    self.bind_one(bind, element)?;
                    if let Some(decided) = &mut decided {
                        self.attempt(decided, &mut *visit)?;
                    } else if !visit(self)? {
                        if !self.order_moves(&[base]) {
                            return Ok(false);
                        }
                        decided = Some(self.decided());
                    }
                    if self.thunks_released(forced) {
                        self.heap.rollback(before);
                    }
                }
                return Ok(decided.is_none());
            }
        }
        if self.fuel != u64::MAX {
            return self.binding_stream(code, binds, visit);
        }
        self.each_freed_binding(code, binds, visit)
    }

    fn quant(
        &mut self,
        code: &Code,
        kind: Quant,
        binds: &[Bind],
        body: P,
    ) -> Result<Handle, Error> {
        let mut open = Open::default();
        self.quant_over(code, kind, binds, body, &mut open)
            .or_else(|e| {
                self.settle_past(
                    &mut open,
                    e,
                    |m| m.quant_over(code, kind, binds, body, &mut Open::default()),
                    |m, h| crate::eq3::show(&m.heap, h),
                )
            })
    }

    /// [`Self::quant`]. After a failure `open` holds the open bindings
    /// before it.
    fn quant_over(
        &mut self,
        code: &Code,
        kind: Quant,
        binds: &[Bind],
        body: P,
        open: &mut Open,
    ) -> Result<Handle, Error> {
        // In the default profile a body that depends on an equality TLA+
        // leaves open is U, and the quantifier is the strong-Kleene OR or
        // AND over its bindings (ADR 0172): a later determining binding
        // decides it, otherwise the first open one's error stands.
        let kleene = !self.heap.store().semantics().tlc_comparisons;
        let answer = match kind {
            Quant::Forall if self.fuel == u64::MAX => {
                self.each_freed_binding(code, binds, &mut |m: &mut Self| {
                    m.kleene_bool(code, body, kleene, open)
                        .map(|b| b.unwrap_or(true))
                })
            }
            Quant::Exists => {
                let mut found = false;
                self.existential_bindings(code, binds, &mut |m: &mut Self| {
                    if m.kleene_bool(code, body, kleene, open)? == Some(true) {
                        found = true;
                        return Ok(false);
                    }
                    Ok(true)
                })
                .map(|_| found)
            }
            Quant::Forall => self.for_each_binding(code, binds, &mut |m: &mut Self| {
                m.kleene_bool(code, body, kleene, open)
                    .map(|b| b.unwrap_or(true))
            }),
            Quant::Choose => {
                return self.choose(code, binds, body, None).map_err(Error::of_part);
            }
        }
        .map_err(Error::of_part)?;
        // FALSE decides `\A` and TRUE decides `\E` whatever the open
        // bindings mean; otherwise an open binding leaves the result open.
        let decided = match kind {
            Quant::Exists => answer,
            _ => !answer,
        };
        match std::mem::take(open).error() {
            Some(e) if !decided => Err(e),
            _ => Ok(Handle::bool(answer)),
        }
    }

    /// `CHOOSE x \in S : body`: the first element that satisfies `body` in
    /// canonical order, or with `field` that element's field.
    pub(crate) fn choose(
        &mut self,
        code: &Code,
        binds: &[Bind],
        body: P,
        field: Option<Handle>,
    ) -> Result<Handle, Error> {
        use dive_value::sortable::SortOrder::{Exists, Missing};
        if binds.len() != 1 || (!binds[0].tuple && binds[0].slots.len() != 1) {
            return Err(Error::unsupported("CHOOSE with several bound variables"));
        }
        let d = match self.eval(code, binds[0].domain) {
            Err(e) if e.is_too_large() && !crate::eq3::reading_active() => {
                let chosen = self
                    .choose_large(code, &binds[0], body)?
                    .ok_or_else(no_choice)?;
                return field.map_or(Ok(chosen), |f| self.select(chosen, f));
            }
            d => d?,
        };
        if crate::eq3::reading_active() && crate::eq3::identified_inside(&self.heap, d) {
            let chosen = self.choose_unique(code, &binds[0], d, body)?;
            return field.map_or(Ok(chosen), |f| self.select(chosen, f));
        }
        // An interval beyond dive's enumeration limit, or the
        // powerset of one (the empty set first, then singletons), is
        // searched in order for at most that many candidates.
        let base = if self.heap.kind(d) == Some(Kind::Subset) {
            self.heap.view(d).data[0]
        } else {
            d
        };
        let mut cap = CandidateCap::new(
            self.heap.interval_exceeds(base, MAX_ENUMERATE),
            MAX_ENUMERATE,
        );
        let mut cur = self.choice_cursor(d)?;
        let tlc = self.heap.store().semantics().tlc_comparisons;
        // The elements that satisfy the body, where the set's order compares
        // two kinds: their own order must not.
        let mut found: Vec<Handle> = Vec::new();
        loop {
            cap.take()?;
            // Free a rejected candidate, and the predicate's
            // transients, by arena rollback, as `filter` does.
            let before = self.heap.mark();
            let Some(e) = self.next_choice(&mut cur)? else {
                break;
            };
            self.charge(1)?;
            let forced = self.thunk_mark();
            self.bind_one(&binds[0], e)?;
            if self.eval_bool(code, body)? {
                match found.last() {
                    None if tlc || crate::mixed::of_set(&self.heap, d)? == Exists => {
                        if self.tests_permuted() {
                            let bind = (&binds[0], body);
                            return self.settled_choice(code, bind, (d, e), &mut cur, field);
                        }
                        return field.map_or(Ok(e), |f| self.select(e, f));
                    }
                    None if self
                        .heap
                        .listed_size(d, 0)
                        .is_some_and(|n| n > self.heap.set_limit.listed as u128) =>
                    {
                        return Err(crate::mixed::no_order_large());
                    }
                    Some(&last)
                        if crate::mixed::of_elements(&self.heap, &[last, e])? == Missing =>
                    {
                        return Err(crate::mixed::no_order());
                    }
                    _ => found.push(e),
                }
            } else if self.thunks_released(forced) {
                self.heap.rollback(before);
            }
        }
        crate::mixed::require(crate::mixed::of_elements(&self.heap, &found)?)?;
        let chosen = found.first().copied().ok_or_else(no_choice)?;
        if self.tests_permuted() && found.len() > 1 {
            // Again from the element after the first witness.
            let mut rest = self.choice_cursor(d)?;
            while let Some(e) = self.next_choice(&mut rest)? {
                if self.heap.eq(e, chosen) {
                    break;
                }
            }
            return self.settled_choice(code, (&binds[0], body), (d, chosen), &mut rest, field);
        }
        field.map_or(Ok(chosen), |f| self.select(chosen, f))
    }

    /// `CHOOSE x \in d : body` under an assumed reading that identifies
    /// some value in `d` with another: the canonical order of `d`'s
    /// elements then depends on which representative stands for each, so
    /// the choice is determined only when exactly one element satisfies
    /// `body`.
    fn choose_unique(
        &mut self,
        code: &Code,
        bind: &Bind,
        d: Handle,
        body: P,
    ) -> Result<Handle, Error> {
        let d = self.work_norm(d)?;
        let elems = self.work_elements(d)?;
        let mut found = None;
        for e in elems {
            self.charge(1)?;
            self.bind_one(bind, e)?;
            if self.eval_bool(code, body)? {
                if found.is_some() {
                    return Err(crate::eq3::undecided(
                        "a CHOOSE among several values whose order an assumed identification changes",
                    ));
                }
                found = Some(e);
            }
        }
        found.ok_or_else(no_choice)
    }

    /// A quantifier body: `Some` answer, or `None` when `kleene` and the
    /// body depends on an equality TLA+ leaves open, keeping the first such
    /// error in `open` and discarding the body's transients.
    fn kleene_bool(
        &mut self,
        code: &Code,
        body: P,
        kleene: bool,
        open: &mut Open,
    ) -> Result<Option<bool>, Error> {
        if !kleene {
            return self.eval_bool(code, body).map(Some);
        }
        self.kleene_try(open, |m| m.eval_bool(code, body))
    }

    /// An integer comparison in the default profile. An operand
    /// `Cardinality(S)` whose size depends on an equality TLA+ leaves open
    /// (ADR 0172) stands for every size `S` may have: the comparison is
    /// decided when they all give the same answer, and is otherwise the
    /// size's error.
    fn sized_cmp(&mut self, code: &Code, op: Cmp, lhs: P, rhs: P) -> Result<Handle, Error> {
        let mut ends = [(0i128, 0i128); 2];
        let mut open = None;
        for (k, p) in [lhs, rhs].into_iter().enumerate() {
            match self.eval(code, p) {
                Ok(value) => {
                    if let Some(n) = value.as_int() {
                        ends[k] = (i128::from(n), i128::from(n));
                        continue;
                    }
                    if open.is_none() {
                        // Not an inline integer: the ordinary comparison.
                        let x = if k == 0 { value } else { self.eval(code, lhs)? };
                        let y = if k == 1 { value } else { self.eval(code, rhs)? };
                        let o = self
                            .heap
                            .int_cmp(x, y)
                            .ok_or_else(|| eval_err("expected an integer"))?;
                        return Ok(Handle::bool(cmp_holds(op, o)));
                    }
                    return Err(open.unwrap_or_else(|| Error::internal("an open size")));
                }
                Err(err) if crate::eq3::is_open(&err) => {
                    let Some(Node::Std(StdFn::Cardinality, args)) = code.nodes.get(p as usize)
                    else {
                        return Err(err);
                    };
                    let Some(&set) = args.first() else {
                        return Err(err);
                    };
                    let set = self.eval(code, set)?;
                    let Some((lo, hi)) = self.size_bounds(set, 0) else {
                        // A stop leaves no bounds either.
                        self.poll_work()?;
                        return Err(err);
                    };
                    ends[k] = (i128::from(lo), i128::from(hi));
                    open.get_or_insert(err);
                }
                Err(err) => return Err(err),
            }
        }
        let ((xl, xh), (yl, yh)) = (ends[0], ends[1]);
        let Some(err) = open else {
            return Ok(Handle::bool(cmp_holds(op, xl.cmp(&yl))));
        };
        let decided = match op {
            Cmp::Lt => decide(xh < yl, xl >= yh),
            Cmp::Le => decide(xh <= yl, xl > yh),
            Cmp::Gt => decide(xl > yh, xh <= yl),
            Cmp::Ge => decide(xl >= yh, xh < yl),
        };
        decided.map(Handle::bool).ok_or(err)
    }

    /// The least and greatest sizes a finite set may have whatever TLA+
    /// leaves open (ADR 0172): exact for a built set or interval; for an
    /// unbuilt literal, its certainly distinct and its written elements;
    /// for products, record sets, function sets and powersets, their
    /// operands' bounds combined. `None` when no bound is known.
    fn size_bounds(&mut self, h: Handle, depth: u8) -> Option<(u64, u64)> {
        if depth > 16 {
            return None;
        }
        if !h.is_compound() {
            // The empty set.
            return Some((0, 0));
        }
        let view = self.heap.view(h);
        let (kind, data) = (view.kind, view.data.to_vec());
        let product = |m: &mut Self, sets: &[Handle]| {
            let (mut lo, mut hi) = (1u64, 1u64);
            for &c in sets {
                let (l, h) = m.size_bounds(c, depth + 1)?;
                lo = lo.checked_mul(l)?;
                hi = hi.checked_mul(h)?;
            }
            Some((lo, hi))
        };
        match kind {
            Kind::Set => {
                let n = u64::try_from(data.len()).ok()?;
                Some((n, n))
            }
            Kind::SetEnum => {
                let kernel = crate::eq3::Kernel::new(&self.heap);
                let (lo, hi) = kernel.size_bounds(&data, true).ok()?;
                Some((u64::try_from(lo).ok()?, u64::try_from(hi).ok()?))
            }
            Kind::Interval | Kind::BigRange => {
                let n = self.range_cardinality(h)?.as_int()?;
                let n = u64::try_from(n).ok()?;
                Some((n, n))
            }
            Kind::Product => product(self, &data),
            Kind::RecSet => product(self, &data[data.len() / 2..]),
            Kind::FcnSet => {
                let (dl, dh) = self.size_bounds(data[0], depth + 1)?;
                let (rl, rh) = self.size_bounds(data[1], depth + 1)?;
                if rl == 1 && rh == 1 {
                    return Some((1, 1));
                }
                // `|R|^|D|` is monotone in each once `R` is nonempty.
                if rl == 0 {
                    return None;
                }
                let (dl, dh) = (u32::try_from(dl).ok()?, u32::try_from(dh).ok()?);
                Some((rl.checked_pow(dl)?, rh.checked_pow(dh)?))
            }
            Kind::Subset => {
                let (bl, bh) = self.size_bounds(data[0], depth + 1)?;
                Some((
                    2u64.checked_pow(u32::try_from(bl).ok()?)?,
                    2u64.checked_pow(u32::try_from(bh).ok()?)?,
                ))
            }
            _ => None,
        }
    }

    /// `x \subseteq y` in the default profile: each element of `x`, as
    /// written for an unbuilt literal (ADR 0172 rule 1), is a Kleene
    /// operand, and one outside `y` decides FALSE.
    fn subseteq_kleene(&mut self, code: &Code, x: Handle, b: P) -> Result<Handle, Error> {
        let elems = if self.heap.kind(x) == Some(Kind::SetEnum) {
            self.heap.view(x).data.to_vec()
        } else {
            let x = self.work_norm(x)?;
            self.work_elements(x)?
        };
        // A `y` whose building stops on an open identity is tested on its
        // expression, as `x \in y` is ([`Self::member_or_lazy`]).
        let y = match self.eval(code, b) {
            Ok(y) => Ok(y),
            Err(e) if crate::eq3::is_open(&e) && self.debugger.is_none() => {
                Err(self.build_lazy(code, b)?)
            }
            Err(e) => return Err(e),
        };
        self.charge(elems.len())?;
        let mut open = Open::default();
        let member = |m: &mut Self, e: Handle| match &y {
            Ok(y) => m.member(e, *y),
            Err(built) => match m.member_of(code, e, built) {
                Err(error) if crate::eq3::is_typed(&error) => m.member_of_listed(code, e, b, error),
                held => held,
            },
        };
        for (i, &e) in elems.iter().enumerate() {
            if self.kleene_try(&mut open, |m| member(m, e))? == Some(false) {
                if self.order_moves(&elems) {
                    self.try_rest(&elems[i + 1..], |m, e| {
                        m.kleene_try(&mut Open::default(), |m| member(m, e))
                    })?;
                }
                return Ok(Handle::FALSE);
            }
        }
        open.error().map_or(Ok(Handle::TRUE), Err)
    }

    /// `IF c THEN a ELSE b` whose condition is open: the branches' common
    /// value when they are equal whatever TLA+ leaves open, else the
    /// condition's error (the result then differs as the condition does).
    fn open_if(&mut self, code: &Code, a: P, b: P, open: Open) -> Result<Handle, Error> {
        let cond = open
            .error()
            .unwrap_or_else(|| Error::internal("an open condition without an error"));
        self.open_branches += 1;
        let (x, y) = (self.eval(code, a), self.eval(code, b));
        self.open_branches -= 1;
        // An effect in a branch would depend on which branch TLA+ leaves
        // open: the refusal stands, before any effect ran.
        for r in [&x, &y] {
            if let Err(e) = r
                && crate::stdlib::is_effect_in_open_branch(e)
            {
                return Err(e.clone());
            }
        }
        let boolean = cond.is_boolean() && gives_boolean(&x) && gives_boolean(&y);
        let cond = cond.boolean(boolean);
        let (Ok(x), Ok(y)) = (x, y) else {
            return Err(cond);
        };
        if self.heap.eq(x, y) {
            return Ok(x);
        }
        let (Ok(x), Ok(y)) = (self.work_norm(x), self.work_norm(y)) else {
            return Err(cond);
        };
        match compare::equals(&self.heap, x, y) {
            Ok(true) => Ok(x),
            Ok(false) => Err(cond),
            // Both the condition and the branches' equality are open: the
            // value depends on both, settled jointly when they relate
            // known scalars.
            Err(branches) if crate::eq3::is_open(&branches) => {
                let mut both = Open::default();
                both.note(cond);
                both.note(branches);
                Err(both
                    .error()
                    .unwrap_or_else(|| Error::internal("an open condition without an error")))
            }
            Err(_) => Err(crate::eq3::undecided(
                "an IF whose condition and branches compare values",
            )),
        }
    }

    /// Whether connectives and `IF` are strong-Kleene in their open
    /// operands (ADR 0172): the default profile, outside folding.
    pub(crate) fn kleene(&self) -> bool {
        self.unbuilt_domains()
    }

    /// One conjunct of a check whose conjuncts are evaluated in order:
    /// `None` when, in the default profile, it depends on an equality TLA+
    /// leaves open (ADR 0172), its error kept in `open`. A later FALSE
    /// conjunct decides the check; otherwise `open`'s error is its result.
    ///
    /// # Errors
    /// As [`Self::eval_bool`], for any other error.
    pub fn eval_conjunct(
        &mut self,
        code: &Code,
        p: P,
        open: &mut Open,
    ) -> Result<Option<bool>, Error> {
        let kleene = self.kleene();
        self.kleene_bool(code, p, kleene, open)
    }

    /// A node whose value depends on an equality TLA+ leaves open, settled
    /// under each reading ([`Self::settle_jointly`]). Only a scalar value
    /// can be compared across readings; a compound one keeps the error.
    /// Where the node fails under a reading, as `IF 1 = "a" THEN 1 ELSE
    /// Head(<<>>)` does, the error stands for that failure, and nothing
    /// around the node decides past it. The same holds where a reading was not
    /// finished, unless no reading can make the node fail: its operands show
    /// it ([`passes_on`]) or its form does ([`Self::certain_kind`]).
    ///
    /// Under a reading the same proof is asked for ([`Self::judged`]).
    fn settle_node(&mut self, code: &Code, p: P, error: Error) -> Result<Handle, Error> {
        if self.debugger.is_some() || crate::eq3::reading_active() {
            return Err(error);
        }
        let proven = error.is_boolean() && passes_on(code, p);
        let mut compound = false;
        let mut boolean = true;
        // Whether a reading makes another value a Boolean.
        let mut identified = false;
        let (mut verdict, mut met) = self.under_readings(
            |m| {
                let h = m.eval_scalar(code, p)?;
                let b = crate::eq3::reading_boolean(&m.heap, h);
                boolean &= b.is_some();
                identified |= b.is_some() && h.as_bool().is_none();
                compound |= h.is_empty();
                Ok(h)
            },
            shown_scalar,
        )?;
        if boolean && identified {
            let asked = self.under_readings(
                |m| {
                    let h = m.eval_scalar(code, p)?;
                    Ok(crate::eq3::reading_boolean(&m.heap, h).map_or(h, Handle::bool))
                },
                shown_scalar,
            )?;
            // Where a reading fails, the two values found stay two.
            if asked.1.fails == Fails::No && !asked.1.refused {
                (verdict, met) = asked;
            }
        }
        let settled = match verdict {
            dive_value::readings::Verdict::Error(Failure(e)) => Err(e),
            _ if compound => Err(error),
            verdict => concluded(error, false, verdict, &met),
        };
        settled.map_err(|e| {
            if !crate::eq3::is_open(&e) {
                return e.of_part();
            }
            let finished = met.fails == Fails::No && !met.refused && !met.incomplete;
            let kind = if proven {
                Some(true)
            } else if finished {
                Some(boolean)
            } else {
                self.certain_kind(code, p)
                    .map(|kind| kind == dive_ir::certain::Kind::Bool)
            };
            match kind {
                _ if met.fails == Fails::Seen => e.failing(),
                Some(boolean) => e.valued(boolean),
                // The value is not one that the readings compare.
                None if compound => crate::eq3::undecided_after(&e).unproven(),
                None => e.unproven(),
            }
        })
    }

    /// The value of the node `p` as readings compare it: `EMPTY` for a
    /// compound one.
    fn eval_scalar(&mut self, code: &Code, p: P) -> Result<Handle, Error> {
        let h = self.eval_inner(code, p)?;
        Ok(if h.is_compound() { Handle::EMPTY } else { h })
    }

    /// The error of the computation `run`, a part of which stopped with `e`. A
    /// possible failure of the part ([`Error::unproven`]) is that of the whole
    /// only if two readings give the whole two values. Else the whole may have
    /// a value, as `IF e THEN x > 5 ELSE FALSE` does where `x` is 0, and the
    /// answer is a refusal.
    pub(crate) fn past_part<T: Copy + PartialEq>(
        &mut self,
        e: Error,
        run: impl FnMut(&mut Self) -> Result<T, Error>,
        show: impl Fn(&Self, T) -> String,
    ) -> Result<T, Error> {
        if self.debugger.is_none()
            && e.is_unproven()
            && crate::eq3::is_unspecified(&e)
            && !crate::eq3::reading_active()
        {
            // An effect that happened must not happen again.
            let _passed_over = dive_value::readings::PassedOver::new();
            let (verdict, _) = self.under_readings(run, show)?;
            if matches!(verdict, dive_value::readings::Verdict::Unspecified(..)) {
                return Err(e);
            }
        }
        Err(e.beside_others())
    }

    /// The error of the node `p`, which stays open under the reading being
    /// run. The reading stands for several, and `p` may fail in one of them
    /// unless it is proven that none can make it. Without the proof nothing
    /// around `p` decides past it, as in `("b" = 1 /\ "b" \in Nat /\
    /// Fails(1)) \/ TRUE` where `"b"` is 1.
    fn judged(&self, code: &Code, p: P, error: Error) -> Error {
        if error.is_boolean() && passes_on(code, p) {
            return error;
        }
        match self.certain_kind(code, p) {
            Some(kind) => error.valued(kind == dive_ir::certain::Kind::Bool),
            None => error.unproven(),
        }
    }

    /// A CASE test with an open guard can be passed over by a deciding
    /// operand only if it gives a Boolean under every reading. Two different
    /// Booleans alone do not prove that a third reading cannot fail.
    pub(crate) fn settle_case_test(
        &mut self,
        error: Error,
        run: impl FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        use dive_value::readings::Verdict;
        if self.debugger.is_some() || crate::eq3::reading_active() {
            return Err(crate::eq3::undecided_after(&error).failing());
        }
        let (verdict, met) =
            self.under_readings(run, |_, b| if b { "TRUE" } else { "FALSE" }.to_owned())?;
        match verdict {
            Verdict::Error(Failure(e)) => Err(e),
            Verdict::Agreed(Shown(b, _)) => Ok(b),
            Verdict::Unspecified(..)
                if !met.incomplete && met.fails == Fails::No && !met.refused =>
            {
                concluded(error, false, verdict, &met)
            }
            _ => Err(crate::eq3::undecided_after(&error).failing()),
        }
    }

    /// Settles `error`, an open result of the computation `run`, by running
    /// it under every consistent reading of the equalities it meets (see
    /// [`dive_value::readings`]), with nothing it computes kept: the frame's
    /// thunks, the heap and the caches are as before. One value under every
    /// reading is the result; one error under every reading is that error;
    /// two values under two readings shown realizable are the
    /// `unspecified-value` error naming both readings; anything else is the
    /// undecided refusal.
    ///
    /// # Errors
    /// The common error, `unspecified-value`, or the undecided refusal.
    pub fn settle_jointly<T: Copy + PartialEq>(
        &mut self,
        error: Error,
        run: impl FnMut(&mut Self) -> Result<T, Error>,
        show: impl Fn(&Self, T) -> String,
    ) -> Result<T, Error> {
        if self.debugger.is_some() || crate::eq3::reading_active() {
            return Err(error);
        }
        let (verdict, met) = self.under_readings(run, show)?;
        concluded(error, false, verdict, &met)
    }

    /// Runs `run` under every consistent reading of the equalities it meets.
    ///
    /// # Errors
    /// The stop of the run or the end of its memory, met under a reading.
    fn under_readings<T: Copy + PartialEq>(
        &mut self,
        mut run: impl FnMut(&mut Self) -> Result<T, Error>,
        show: impl Fn(&Self, T) -> String,
    ) -> Result<(dive_value::readings::Verdict<Shown<T>, Failure>, Met), Error> {
        use dive_value::readings::{Leaf, Outcome};
        let frame = self.frame.clone();
        let slots = self.transient_slots.len();
        let mark = self.heap.mark();
        let speculative = self.heap.set_speculative(true);
        let mut met = Met::default();
        // Whether readings are left after the last one.
        let mut more = false;
        let mut stopped = None;
        let verdict = dive_value::readings::explore(|prefix| {
            crate::eq3::begin_reading(prefix);
            let defer = std::mem::replace(&mut self.heap.defer_reclamation, true);
            // One reading may be too short to ask for a stop, and all of
            // them together long.
            let r = self.poll_work().and_then(|()| run(self));
            let mut fails = Fails::No;
            let outcome = match r {
                Ok(v) => Outcome::Value(Shown(v, show(self, v))),
                Err(e) if e.kind() == crate::ErrorKind::Stop || e.is_no_room() => {
                    stopped = Some(e);
                    Outcome::Abort
                }
                Err(e) if crate::eq3::is_open(&e) => Outcome::Open,
                Err(e) if e.fails() => {
                    fails = Fails::Perhaps;
                    Outcome::Open
                }
                Err(e) => {
                    if e.kind() == crate::ErrorKind::Eval {
                        fails = Fails::Seen;
                    } else {
                        met.refused = true;
                    }
                    Outcome::Error(Failure(e))
                }
            };
            let finished = crate::eq3::end_reading(&self.heap);
            met.incomplete |=
                !finished.dead && (finished.partial || matches!(outcome, Outcome::Open));
            if !finished.dead {
                met.fails = met.fails.max(fails);
            }
            more = dive_value::readings::next_prefix(&finished.decisions).is_some();
            self.heap.defer_reclamation = defer;
            self.frame.clone_from(&frame);
            self.transient_slots.truncate(slots);
            self.heap.rollback(mark);
            Leaf {
                outcome,
                decisions: finished.decisions,
                realizable: finished.realizable,
                dead: finished.dead,
                partial: finished.partial,
                reading: finished.reading,
            }
        });
        met.incomplete |= more;
        self.heap.set_speculative(speculative);
        // The stop of the run is no answer under a reading.
        if let Some(stop) = stopped {
            return Err(stop);
        }
        Ok((verdict, met))
    }

    /// The result of a conjunction whose conjunct failed with `e` after the
    /// conjuncts in `open`. `run` evaluates the conjunction. It is what every
    /// reading makes it, `FALSE` for a contradiction before the failure.
    /// If all readings give values but disagree, the result stays open.
    /// Otherwise it stops with the first open conjunct's error, where TLC
    /// stops (D-062), and nothing around it decides past that, as nothing
    /// decides past `e` alone.
    ///
    /// # Errors
    /// `e` when no conjunct was open, else as above.
    pub fn settle_failure<T: Copy + PartialEq>(
        &mut self,
        open: &mut Open,
        e: Error,
        run: impl FnMut(&mut Self) -> Result<T, Error>,
        show: impl Fn(&Self, T) -> String,
    ) -> Result<T, Error> {
        let Some(first) = open.before_failure(&e) else {
            return self.past_part(e, run, show);
        };
        if self.debugger.is_some() || crate::eq3::reading_active() {
            return Err(first.failing());
        }
        let (verdict, met) = self.under_readings(run, show)?;
        let open = matches!(verdict, dive_value::readings::Verdict::Unspecified(..))
            && !(met.incomplete || met.fails != Fails::No || met.refused);
        concluded(first, !open, verdict, &met).map_err(|e| match met.fails {
            _ if open => e.of_part(),
            Fails::Seen => e.failing(),
            _ => e.unproven(),
        })
    }

    /// The result of a disjunction, an implication or a quantifier in which
    /// an operand failed with `e` after the operands in `open`. `run`
    /// evaluates the whole. The open ones may rule the failure out, as in
    /// `1 # "a" \/ (IF 2 = "a" THEN Head(<<>>) = 1 ELSE TRUE)`: a value it has
    /// under every reading is the result. If all readings give values but
    /// disagree, the result stays open. Otherwise `e` stands.
    ///
    /// # Errors
    /// `e`, or the stop of a run under a reading.
    fn settle_past<T: Copy + PartialEq>(
        &mut self,
        open: &mut Open,
        e: Error,
        run: impl FnMut(&mut Self) -> Result<T, Error>,
        show: impl Fn(&Self, T) -> String,
    ) -> Result<T, Error> {
        use dive_value::readings::Verdict;
        let Some(first) = open.before_failure(&e) else {
            return Err(e);
        };
        if self.debugger.is_some() || crate::eq3::reading_active() {
            return Err(e);
        }
        let (verdict, met) = self.under_readings(run, show)?;
        match verdict {
            Verdict::Agreed(Shown(value, _)) => Ok(value),
            Verdict::Unspecified(..)
                if !met.incomplete && met.fails == Fails::No && !met.refused =>
            {
                concluded(first, false, verdict, &met)
            }
            _ => Err(e),
        }
    }

    /// Runs `f`, which decides a boolean: an error that depends on an
    /// equality TLA+ leaves open is kept in `open` and gives `None`, its
    /// transients discarded. Folding does not tell such an error from one
    /// with a failure after it (`1 = TRUE /\ Head(<<>>)`), so there it
    /// stands, and the expression is evaluated where it is used.
    pub(crate) fn kleene_try(
        &mut self,
        open: &mut Open,
        f: impl FnOnce(&mut Self) -> Result<bool, Error>,
    ) -> Result<Option<bool>, Error> {
        let before = self.heap.mark();
        let forced = self.thunk_mark();
        match f(self) {
            Ok(b) => Ok(Some(b)),
            Err(e) if self.kleene() && crate::eq3::is_open(&e) => {
                if self.thunks_released(forced) {
                    self.heap.rollback(before);
                }
                open.note(e);
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// `a /\ b /\ ...` (`conj`) or `a \/ b \/ ...`: the first determining
    /// operand decides; an open one leaves the result open only when no
    /// later operand determines it.
    fn junction(&mut self, code: &Code, items: &[P], conj: bool) -> Result<Handle, Error> {
        let kleene = self.kleene();
        let mut open = Open::default();
        for &i in items {
            match self.kleene_bool(code, i, kleene, &mut open) {
                Ok(Some(b)) if b != conj => return Ok(Handle::bool(b)),
                Ok(_) => {}
                Err(e) if conj => {
                    return self.settle_failure(
                        &mut open,
                        e,
                        |m| m.junction(code, items, conj),
                        |m, h| crate::eq3::show(&m.heap, h),
                    );
                }
                Err(e) => {
                    return self.settle_past(
                        &mut open,
                        e,
                        |m| m.junction(code, items, conj),
                        |m, h| crate::eq3::show(&m.heap, h),
                    );
                }
            }
        }
        match open.error() {
            Some(e) => Err(e),
            None => Ok(Handle::bool(conj)),
        }
    }

    fn fcn_cons(&mut self, code: &Code, binds: &[Bind], body: P) -> Result<Handle, Error> {
        let units = self.units(code, binds)?;
        if units.len() == 1 {
            let (u, keys) = units
                .into_iter()
                .next()
                .unwrap_or((Unit { bind: 0, var: None }, Vec::new()));
            self.charge(keys.len())?;
            let mut vals = Vec::with_capacity(keys.len());
            for &k in &keys {
                self.bind_unit(binds, u, k)?;
                vals.push(self.eval_component(code, body)?);
            }
            return Ok(self.heap.fcn_sorted(&keys, &vals));
        }
        // Keys are tuples of the units' values, in canonical order (last
        // component fastest). A tuple pattern's value is its tuple.
        let mut keys = Vec::new();
        let mut vals = Vec::new();
        if units.iter().any(|(_, e)| e.is_empty()) {
            return Ok(self.heap.fcn_sorted(&[], &[]));
        }
        let mut idx = vec![0usize; units.len()];
        'outer: loop {
            self.charge(1)?;
            let comps: Vec<Handle> = idx.iter().zip(&units).map(|(&i, (_, e))| e[i]).collect();
            for (k, (u, _)) in units.iter().enumerate() {
                self.bind_unit(binds, *u, comps[k])?;
            }
            keys.push(self.heap.tuple(&comps));
            vals.push(self.eval_component(code, body)?);
            let mut k = units.len();
            loop {
                if k == 0 {
                    break 'outer;
                }
                k -= 1;
                idx[k] += 1;
                if idx[k] < units[k].1.len() {
                    break;
                }
                idx[k] = 0;
            }
        }
        Ok(self.heap.fcn_sorted(&keys, &vals))
    }

    fn prefix_fcn(
        &mut self,
        code: &Code,
        bind: &Bind,
        function: u32,
        body: P,
    ) -> Result<Handle, Error> {
        let binds = std::slice::from_ref(bind);
        let mut units = self.units(code, binds)?;
        let (unit, keys) = units
            .pop()
            .ok_or_else(|| Error::internal("prefix function without a unit"))?;
        if keys.iter().any(|key| key.as_int().is_none())
            || keys
                .windows(2)
                .any(|pair| pair[0].as_int() >= pair[1].as_int())
        {
            return Err(Error::unsupported(
                "finite function equation requires an ordered small-integer domain",
            ));
        }
        self.charge(keys.len())?;
        let mut values = Vec::with_capacity(keys.len());
        for (index, &key) in keys.iter().enumerate() {
            self.bind_unit(binds, unit, key)?;
            let start = index.saturating_sub(1);
            let prefix = self
                .heap
                .fcn_sorted(&keys[start..index], &values[start..index]);
            self.set_slot(function, prefix);
            values.push(self.eval_component(code, body)?);
        }
        Ok(self.heap.fcn_sorted(&keys, &values))
    }

    // ------------------------------------------------------------------
    // Functions and records
    // ------------------------------------------------------------------

    /// A direct table and already-ground scalar index are effect-free.
    /// Values behind unforced thunks and misses still run the original code.
    fn direct_cell(&self, code: &Code, table: P, key: P) -> Option<Handle> {
        let raw = |p: P| match *code.nodes.get(p as usize)? {
            Node::Var(i) => self.s0.get(usize::from(i)).copied(),
            Node::Const(h) => Some(h),
            Node::Slot(s) => Some(self.slot(s)),
            _ => None,
        };
        let table = raw(table)?;
        let key = raw(key)?;
        if !table.is_compound() || key.is_compound() || key.is_empty() {
            return None;
        }
        let view = self.heap.view(table);
        if !view.kind.is_fcn() {
            return None;
        }
        let index = self.fcn_index(view, key).ok()??;
        Some(view.values()[index])
    }

    /// Look up a key in an already borrowed compound.
    fn fcn_index(&self, v: View<'_>, key: Handle) -> Result<Option<usize>, Error> {
        match v.kind {
            Kind::IntFcn => Ok(key.as_int().and_then(|k| {
                let i = k.checked_sub(v.lo)?;
                usize::try_from(i).ok().filter(|&i| i < v.data.len())
            })),
            Kind::Fcn => {
                let keys = v.keys();
                if self.opts.actor_rows
                    && let Some(id) = key.as_str_id().or_else(|| key.as_model_id())
                {
                    Ok(self.heap.name_position(keys, key, id))
                } else if key.as_str_id().is_some() || keys.len() <= 8 {
                    Ok(keys.iter().position(|&k| self.heap.eq(k, key)))
                } else if let Some(i) = self.grid_index(keys, key) {
                    Ok(Some(i))
                } else {
                    Ok(keys.binary_search_by(|&k| self.heap.cmp(k, key)).ok())
                }
            }
            _ => Err(eval_err("application of a set as a function")),
        }
    }

    /// The position of the pair `<<a, b>>` of integers in the keys of a
    /// function whose domain is a dense rectangle `l1..h1 \X l2..h2` in
    /// canonical order (`grid` and `sc` in `GameOfLife`): computed, then
    /// checked against the key found there. `None` sends the caller to the
    /// binary search, so a domain of another shape is still exact.
    fn grid_index(&self, keys: &[Handle], key: Handle) -> Option<usize> {
        let (row, col) = self.int_pair(key)?;
        let (l1, l2) = self.int_pair(*keys.first()?)?;
        let (h1, h2) = self.int_pair(*keys.last()?)?;
        let rows = usize::try_from(h1.checked_sub(l1)?.checked_add(1)?).ok()?;
        let width = usize::try_from(h2.checked_sub(l2)?.checked_add(1)?).ok()?;
        if rows.checked_mul(width)? != keys.len()
            || !(l1..=h1).contains(&row)
            || !(l2..=h2).contains(&col)
        {
            return None;
        }
        let at = usize::try_from(row - l1).ok()? * width + usize::try_from(col - l2).ok()?;
        let k = *keys.get(at)?;
        self.heap.eq(k, key).then_some(at)
    }

    /// `<<a, b>>` for a pair of small integers.
    fn int_pair(&self, h: Handle) -> Option<(i64, i64)> {
        if !h.is_compound() {
            return None;
        }
        let v = self.heap.view(h);
        match (v.kind, v.lo, v.data) {
            (Kind::IntFcn, 1, &[a, b]) => Some((a.as_int()?, b.as_int()?)),
            _ => None,
        }
    }

    /// The domain of an explicit function, as keys in canonical order.
    fn domain_keys(&self, f: Handle) -> Vec<Handle> {
        let v = self.heap.view(f);
        match v.kind {
            Kind::IntFcn => (v.lo..)
                .take(v.data.len())
                .filter_map(Handle::int)
                .collect(),
            _ => v.keys().to_vec(),
        }
    }

    /// Refuses a key that a lookup by how it is written missed, but that may
    /// equal a key of the function because it mentions a [`Kind::Minus`].
    fn require_key(&self, key: Handle) -> Result<(), Error> {
        if self.heap.mentions_minus(key) {
            compare::require_materialized(&self.heap, &[key])?;
        }
        Ok(())
    }

    /// `f[a]`.
    ///
    /// # Errors
    /// `a` is not in the domain of `f`.
    pub fn apply(&mut self, f: Handle, a: Handle) -> Result<Handle, Error> {
        if !f.is_compound() {
            return Err(eval_err("application of a value that is not a function"));
        }
        let v = self.heap.view(f);
        if let Some(i) = self.fcn_index(v, a)? {
            return Ok(v.values()[i]);
        }
        let msg = "Attempted to apply function to an argument not in its domain";
        if crate::eq3::reading_active() && matches!(v.kind, Kind::Fcn | Kind::IntFcn) {
            let keys = self.domain_keys(f);
            if let Some(i) = compare::reading_key(&self.heap, a, &keys)? {
                return Ok(self.heap.view(f).values()[i]);
            }
        }
        let v = self.heap.view(f);
        match v.kind {
            // TLC compares the argument with the domain on the way: a value
            // of another class fails that comparison first.
            Kind::Fcn => {
                self.require_key(a)?;
                compare::miss(&self.heap, a, v.keys())?;
                Err(general(msg))
            }
            Kind::IntFcn if a.as_int().is_some() => Err(general(msg)),
            _ => Err(eval_err(msg)),
        }
    }

    pub(crate) fn select(&mut self, r: Handle, field: Handle) -> Result<Handle, Error> {
        if !r.is_compound() {
            return Err(eval_err("field selection on a value that is not a record"));
        }
        let v = self.heap.view(r);
        if v.kind == Kind::Fcn {
            let index = if self.opts.actor_rows
                && let Some(id) = field.as_str_id()
            {
                self.heap.name_position(v.keys(), field, id)
            } else {
                v.keys().iter().position(|&k| k == field)
            };
            if let Some(i) = index {
                return Ok(v.values()[i]);
            }
        }
        Err(eval_err(
            "Attempted to access a record field that does not exist",
        ))
    }

    // The unique function with an empty domain has two representations
    // (ADR 0172). No operation here needs to expose a character.
    fn empty_sequence(&self, value: Handle) -> bool {
        value
            .as_str_id()
            .and_then(|id| self.heap.store().strings().text(id))
            .is_some_and(|text| text.is_empty())
            || self.heap.kind(value) == Some(Kind::IntFcn) && self.heap.view(value).data.is_empty()
    }

    fn domain(&mut self, f: Handle) -> Result<Handle, Error> {
        if !self.heap.store().semantics().tlc_comparisons && self.empty_sequence(f) {
            return Ok(self.heap.empty_set());
        }
        if !f.is_compound() {
            return Err(eval_err("DOMAIN of a value that is not a function"));
        }
        let len = self.heap.view(f).len();
        self.charge(len.saturating_mul(2))?;
        let v = self.heap.view(f);
        match v.kind {
            #[allow(clippy::cast_possible_wrap, reason = "domains fit in i64")]
            Kind::IntFcn => {
                let (lo, n) = (v.lo, v.data.len() as i64);
                if n == 0 {
                    return Ok(self.heap.empty_set());
                }
                let mut out = Vec::with_capacity(v.data.len());
                for k in lo..lo + n {
                    out.push(mk_int(k)?);
                }
                Ok(self.heap.set_sorted(&out))
            }
            Kind::Fcn => {
                let keys = v.keys().to_vec();
                Ok(self.heap.set_sorted(&keys))
            }
            _ => Err(eval_err("DOMAIN of a set")),
        }
    }

    /// Only complete persistent operands enter a bounded row site. The outer
    /// table must be a canonical identity so reusing an unchanged row cannot
    /// retain a literal's different representation bits. Every slot, including
    /// external actor and RHS inputs, participates in exact handle comparison.
    fn row_memo_key(
        &self,
        code: &Code,
        site: Option<u32>,
        table: Handle,
        row: Handle,
    ) -> Option<(u32, [Handle; MAX_KEY], usize)> {
        let site = site?;
        if self.heap.speculative
            || self.refuse_unrecorded_warnings
            || !self.memo.active(site)
            || !self.memo.may_keep()
            || !table.is_persistent()
            || table.is_lazy_persistent()
            || row.is_transient()
        {
            return None;
        }
        let meta = code.sites.get(site as usize)?;
        let len = meta.key_len();
        if !meta.row_input || len > MAX_KEY || !meta.primed.is_empty() {
            return None;
        }
        let mut key = [Handle::EMPTY; MAX_KEY];
        key[0] = row;
        for (i, &var) in meta.vars.iter().enumerate() {
            key[1 + i] = *self.s0.get(usize::from(var))?;
        }
        for (i, &slot) in meta.slots.iter().enumerate() {
            key[1 + meta.vars.len() + i] = self.slot(slot);
        }
        key[..len]
            .iter()
            .all(|h| !h.is_transient() && !h.is_empty())
            .then_some((site, key, len))
    }

    /// Resolve every selector against the actual carrier before evaluating
    /// any RHS. Missing keys, unsupported operand shapes and unbound slots
    /// then take the original path with its exact demands and diagnostics.
    fn except_row(
        &mut self,
        code: &Code,
        table: Handle,
        updates: &[Update],
        plan: &crate::plan::RowUpdate,
    ) -> Result<Option<Handle>, Error> {
        let Some(first) = updates
            .first()
            .and_then(|u| u.path.first())
            .and_then(|&p| code.nodes.get(p as usize))
        else {
            return Ok(None);
        };
        if updates.len() != plan.fields.len() || updates.len() > crate::plan::MAX_ROW_FIELDS {
            return Ok(None);
        }
        let key = match *first {
            Node::Const(h) => h,
            Node::Slot(s) => self.slot(s),
            _ => return Ok(None),
        };
        if key.is_empty() || key.is_compound() || !table.is_compound() {
            return Ok(None);
        }
        let outer = self.heap.view(table);
        if !outer.kind.is_fcn() {
            return Ok(None);
        }
        let Some(index) = self.fcn_index(outer, key)? else {
            return Ok(None);
        };
        let row = outer.values()[index];
        if !row.is_compound() {
            return Ok(None);
        }
        let record = self.heap.view(row);
        if record.kind != Kind::Fcn {
            return Ok(None);
        }
        let mut slots = [(0, Handle::EMPTY); crate::plan::MAX_ROW_FIELDS];
        for (slot, &field) in slots.iter_mut().zip(&plan.fields) {
            let Some(pos) = field
                .as_str_id()
                .and_then(|id| self.heap.name_position(record.keys(), field, id))
            else {
                return Ok(None);
            };
            *slot = (pos, record.values()[pos]);
        }
        let lookups = outer.len().saturating_add(record.len());
        let copies = outer.data.len().saturating_add(record.data.len());
        let memo = if outer.is_lazy() || record.is_lazy() {
            None
        } else {
            self.row_memo_key(code, plan.site, table, row)
        };
        if let Some((site, key, len)) = &memo
            && let Some(result) = self.memo.get(*site, &key[..*len])
        {
            self.charge(lookups)?;
            return Ok(Some(if result == row {
                table
            } else {
                self.heap.fcn_with(table, index, result)
            }));
        }

        let mut changed = 0;
        for (i, u) in updates.iter().enumerate() {
            self.charge(lookups)?;
            let (position, old) = slots[i];
            let new = if u.path.len() == 2 {
                self.set_slot(u.at, old);
                self.eval_component(code, u.value)?
            } else {
                self.except(code, old, u, 2)?
            };
            if new != old {
                self.charge(copies)?;
                slots[changed] = (position, new);
                changed += 1;
            }
        }
        let result = self
            .heap
            .replace_row_fields(table, index, row, &slots[..changed]);
        if let Some((site, key, len)) = memo
            && slots[..changed].iter().all(|&(_, v)| !self.heap.is_lazy(v))
        {
            let output = self.heap.view(result).values()[index];
            let added = self.heap.cache.added;
            if let Ok(value) = self.heap.intern_exact(output)
                && (value != row || result == table)
            {
                self.memo.put(site, &key[..len], value);
            }
            self.charge_kept(site, added);
        }
        Ok(Some(result))
    }

    fn except(
        &mut self,
        code: &Code,
        f: Handle,
        u: &Update,
        depth: usize,
    ) -> Result<Handle, Error> {
        let Some(&step) = u.path.get(depth) else {
            return Err(Error::internal("EXCEPT path out of range"));
        };
        let key = self.eval_norm(code, step)?;
        if !f.is_compound() {
            return Err(eval_err("EXCEPT on a value that is not a function"));
        }
        let view = self.heap.view(f);
        if !view.kind.is_fcn() {
            return Err(eval_err("EXCEPT on a value that is not a function"));
        }
        let data_len = view.data.len();
        let entries = view.len();
        // Copy the selected handle before a work checkpoint or recursive
        // evaluation can mutate the machine. A dense lookup has constant cost.
        let dense = if view.kind == Kind::IntFcn {
            Some(self.fcn_index(view, key)?.map(|i| (i, view.data[i])))
        } else {
            None
        };
        self.charge(entries)?;
        let entry = if let Some(entry) = dense {
            entry
        } else {
            let view = self.heap.view(f);
            self.fcn_index(view, key)?.map(|i| (i, view.values()[i]))
        };
        let entry = match entry {
            None if crate::eq3::reading_active()
                && matches!(self.heap.kind(f), Some(Kind::Fcn | Kind::IntFcn)) =>
            {
                let keys = self.domain_keys(f);
                compare::reading_key(&self.heap, key, &keys)?
                    .map(|i| (i, self.heap.view(f).values()[i]))
            }
            entry => entry,
        };
        let Some((i, old)) = entry else {
            // TLC leaves the function unchanged when the key is outside its
            // domain, but fails when it had to compare the key with a domain
            // value of another class on the way.
            let v = self.heap.view(f);
            if v.kind == Kind::IntFcn {
                // An untyped model value differs from every integer (D-070).
                // Treat it as a miss, including the usual warning below.
                let outside = !self.heap.store().semantics().tlc_comparisons
                    && key.as_model_id().is_some()
                    && compare::mv_type(&self.heap, key).is_none();
                if key.as_int().is_none() && !v.data.is_empty() && !outside {
                    return Err(eval_err(
                        "Attempted to apply EXCEPT to a tuple at a non-integral index",
                    ));
                }
            } else {
                self.require_key(key)?;
                compare::miss(&self.heap, key, v.keys())?;
            }
            self.heap.store().note_missing_update();
            if self.refuse_unrecorded_warnings {
                return Err(Error::unsupported(
                    "an EXCEPT key outside the function's domain, where the reference prints warning 2144",
                ));
            }
            return Ok(f);
        };
        let new = if depth + 1 == u.path.len() {
            self.set_slot(u.at, old);
            self.eval_component(code, u.value)?
        } else {
            self.except(code, old, u, depth + 1)?
        };
        if new == old {
            return Ok(f);
        }
        self.charge(data_len)?;
        Ok(self.heap.fcn_with(f, i, new))
    }

    // ------------------------------------------------------------------
    // Standard operators
    // ------------------------------------------------------------------

    fn seq_vals(&mut self, s: Handle) -> Result<Vec<Handle>, Error> {
        if !s.is_compound() {
            return Err(eval_err("expected a sequence"));
        }
        let v = self.heap.view(s);
        if v.kind != Kind::IntFcn || v.lo != 1 {
            return Err(eval_err("expected a sequence"));
        }
        let len = v.data.len();
        self.charge(len)?;
        Ok(self.heap.view(s).data.to_vec())
    }

    /// Bags (`tlc2.module.Bags`; as in `dive-eval`'s `community` module).
    fn bag(&mut self, op: StdFn, args: &[Handle]) -> Result<Handle, Error> {
        let arg = |i: usize| {
            args.get(i)
                .copied()
                .ok_or_else(|| Error::internal("missing argument"))
        };
        match op {
            StdFn::EmptyBag => Ok(self.heap.fcn_sorted(&[], &[])),
            StdFn::SetToBag => {
                let set = arg(0)?;
                if !set.is_compound()
                    || matches!(self.heap.view(set).kind, Kind::Fcn | Kind::IntFcn)
                {
                    return Err(eval_err(
                        "The argument of SetToBag should be a finite set, but instead it is not",
                    ));
                }
                let keys = self.work_elements(set)?;
                let one = mk_int(1)?;
                let ones = vec![one; keys.len()];
                Ok(self.heap.fcn_sorted(&keys, &ones))
            }
            StdFn::BagToSet => {
                let bag = arg(0)?;
                if !bag.is_compound()
                    || !matches!(self.heap.view(bag).kind, Kind::Fcn | Kind::IntFcn)
                {
                    return Err(eval_err(
                        "The argument of BagToSet should be a function with a finite domain",
                    ));
                }
                self.domain(bag)
            }
            StdFn::BagIn | StdFn::CopiesIn => {
                let (elem, bag) = (arg(0)?, arg(1)?);
                if !bag.is_compound()
                    || !matches!(self.heap.view(bag).kind, Kind::Fcn | Kind::IntFcn)
                {
                    return Err(eval_err("BagIn or CopiesIn of a value that is not a bag"));
                }
                // TLC compares the element with the bag's domain in order:
                // an element of another class is an error.
                let dom = self.domain(bag)?;
                if !self.member(elem, dom)? {
                    return Ok(if op == StdFn::BagIn {
                        Handle::bool(false)
                    } else {
                        mk_int(0)?
                    });
                }
                let count = self.apply(bag, elem)?;
                let n = count
                    .as_int()
                    .ok_or_else(|| eval_err("The second argument of BagIn should be a bag"))?;
                Ok(if op == StdFn::BagIn {
                    Handle::bool(n > 0)
                } else {
                    count
                })
            }
            _ => Err(Error::internal("not a Bags operator")),
        }
    }

    /// The text of a string value. Its reading is charged by its length in
    /// UTF-8, which bounds its length in UTF-16.
    fn string_text(&mut self, s: Handle) -> Result<Option<std::sync::Arc<str>>, Error> {
        let Some(id) = s.as_str_id() else {
            return Ok(None);
        };
        let text = self
            .heap
            .store()
            .strings()
            .text(id)
            .ok_or_else(|| Error::internal("unknown string"))?;
        self.charge(text.len())?;
        Ok(Some(text))
    }

    /// The UTF-16 units `begin..end` of `text`, which lie within it, as
    /// Java's `substring` cuts them.
    fn substring(&mut self, text: &str, begin: usize, end: usize) -> Result<Handle, Error> {
        match dive_value::utf16_substring(text, begin, end) {
            Some(part) => self.heap.string(part),
            None => Err(Error::unsupported(dive_value::SPLIT_CHARACTER)),
        }
    }

    /// `Len(s)`: a sequence's length, or a string's in UTF-16 units, as
    /// Java counts.
    fn len(&mut self, s: Handle) -> Result<Handle, Error> {
        if let Some(text) = self.string_text(s)? {
            return mk_int(i64::try_from(text.encode_utf16().count()).unwrap_or(i64::MAX));
        }
        // Only a compound handle has a node to view.
        if !s.is_compound() {
            return Err(one_arg("Len", "sequence"));
        }
        let v = self.heap.view(s);
        if v.kind != Kind::IntFcn || v.lo != 1 {
            return Err(one_arg("Len", "sequence"));
        }
        mk_int(i64::try_from(v.data.len()).unwrap_or(i64::MAX))
    }

    fn string_member(&self, value: Handle) -> Result<Handle, Error> {
        if value.as_str_id().is_some() {
            return Ok(Handle::TRUE);
        }
        if value.as_model_id().is_some() {
            return self.mv_member(value).map(Handle::bool);
        }
        if !self.heap.store().semantics().tlc_comparisons {
            if self.empty_sequence(value) {
                return Ok(Handle::TRUE);
            }
            return Err(Error::unsupported(
                "STRING membership of a non-string value",
            ));
        }
        Err(eval_exc(
            2158,
            "Attempted to check if the value is an element of STRING.",
        ))
    }

    fn concat(&mut self, left: Handle, right: Handle) -> Result<Handle, Error> {
        for (string, other) in [(left, right), (right, left)] {
            if string.as_str_id().is_none() {
                continue;
            }
            if other.as_str_id().is_some() {
                if self.empty_sequence(other) {
                    return Ok(string);
                }
            } else if !self.heap.store().semantics().tlc_comparisons
                && self.heap.kind(other) == Some(Kind::IntFcn)
                && self.heap.view(other).lo == 1
            {
                // Keep the string spelling if both operands are empty.
                if self.empty_sequence(other) {
                    return Ok(string);
                }
                if self.empty_sequence(string) {
                    return Ok(other);
                }
            }
        }
        if right.as_str_id().is_some()
            && let Some(first) = self.string_text(left)?
            && let Some(second) = self.string_text(right)?
        {
            let bytes = first.len() + second.len();
            dive_value::text_room(bytes as u64).map_err(|error| {
                if error.is_memory_cap() {
                    Error::no_room()
                } else {
                    Error::unsupported(error.message().to_owned())
                }
            })?;
            return self.heap.string(&format!("{first}{second}"));
        }
        let mut vals = self.seq_vals(left)?;
        let more = self.seq_vals(right)?;
        if !self.heap.arena.try_room(vals.len() + more.len()) {
            return Err(Error::no_room());
        }
        vals.extend(more);
        Ok(self.heap.tuple(&vals))
    }

    fn std_arg(&mut self, code: &Code, f: StdFn, index: usize, x: P) -> Result<Handle, Error> {
        // Finiteness dispatch must inspect the original receiver before an
        // eager projection can erase its range methods or their demand.
        let value = if matches!(f, StdFn::IsFiniteSet | StdFn::Cardinality | StdFn::Seq) {
            self.eval(code, x)?
        } else {
            self.eval_component(code, x)?
        };
        let product = self.heap.kind(value) == Some(Kind::Product);
        // An interval's size is its ends' difference.
        let range = self.by_ends(value);
        // `Cardinality` sizes these from their operands before any
        // normalization would materialize them.
        let composite = matches!(
            self.heap.kind(value),
            Some(Kind::FcnSet | Kind::RecSet | Kind::Subset)
        );
        if matches!(f, StdFn::Seq | StdFn::IsFiniteSet)
            || (f == StdFn::Append && index == 1)
            || (product && matches!(f, StdFn::Cardinality | StdFn::IsFiniteSet | StdFn::Seq))
            || (range && f == StdFn::Cardinality)
            || (composite && f == StdFn::Cardinality)
        {
            Ok(value)
        } else {
            self.work_norm(value)
        }
    }

    /// `Tail(s)` of a sequence or a string.
    fn tail(&mut self, s: Handle) -> Result<Handle, Error> {
        let empty = || eval_exc(2184, "Attempted to apply Tail to the empty sequence.");
        if let Some(text) = self.string_text(s)? {
            if text.is_empty() {
                return Err(empty());
            }
            return self.substring(&text, 1, text.encode_utf16().count());
        }
        let vals = self.seq_vals(s)?;
        let rest = vals.get(1..).ok_or_else(empty)?;
        Ok(self.heap.tuple(rest))
    }

    /// `SubSeq(s, m, n)` of a sequence or a string.
    fn sub_seq(&mut self, s: Handle, m: Handle, n: Handle) -> Result<Handle, Error> {
        let text = self.string_text(s)?;
        let vals = if text.is_some() {
            Vec::new()
        } else {
            self.seq_vals(s)?
        };
        let (m, n) = (int_of(m)?, int_of(n)?);
        if m > n {
            return if text.is_some() {
                self.heap.string("")
            } else {
                Ok(self.heap.tuple(&[]))
            };
        }
        let len = text
            .as_ref()
            .map_or(vals.len(), |text| text.encode_utf16().count());
        let (Ok(first), Ok(end)) = (usize::try_from(m), usize::try_from(n)) else {
            return Err(eval_err("SubSeq indices out of range"));
        };
        if first == 0 || end > len {
            return Err(eval_err("SubSeq indices out of range"));
        }
        let begin = first - 1;
        match text {
            Some(text) => self.substring(&text, begin, end),
            None => Ok(self.heap.tuple(&vals[begin..end])),
        }
    }

    fn std(&mut self, code: &Code, f: StdFn, args: &[P]) -> Result<Handle, Error> {
        let mut a = Vec::with_capacity(args.len());
        for (index, &x) in args.iter().enumerate() {
            a.push(self.std_arg(code, f, index, x)?);
        }
        let arg = |i: usize| {
            a.get(i)
                .copied()
                .ok_or_else(|| Error::internal("missing argument"))
        };
        match f {
            StdFn::StringMember => self.string_member(arg(0)?),
            StdFn::Len => self.len(arg(0)?),
            StdFn::Head => {
                let vals = self.seq_vals(arg(0)?)?;
                vals.first()
                    .copied()
                    .ok_or_else(|| eval_exc(2184, "Attempted to apply Head to the empty sequence."))
            }
            StdFn::Tail => self.tail(arg(0)?),
            StdFn::Append => {
                let s = arg(0)?;
                if s.as_str_id().is_some()
                    && !self.heap.store().semantics().tlc_comparisons
                    && self.empty_sequence(s)
                {
                    return Ok(self.heap.tuple(&[arg(1)?]));
                }
                let mut vals = self.seq_vals(s)?;
                vals.push(arg(1)?);
                Ok(self.heap.tuple(&vals))
            }
            StdFn::Concat => self.concat(arg(0)?, arg(1)?),
            StdFn::SubSeq => self.sub_seq(arg(0)?, arg(1)?, arg(2)?),
            StdFn::Cardinality => {
                let s = match self.composite_cardinality(arg(0)?)? {
                    Ok(n) => return Ok(n),
                    Err(s) => s,
                };
                if self.heap.kind(s) == Some(Kind::Set) {
                    compare::require_comparable(&self.heap, &[s])?;
                }
                if self.heap.kind(s) == Some(Kind::Product) {
                    return self.product_cardinality(s);
                }
                let kind = self.heap.kind(s);
                match kind {
                    // Not enumerable in TLC.
                    None | Some(Kind::IntFcn | Kind::Fcn | Kind::Nat | Kind::Int) => {
                        return Err(cardinality_error());
                    }
                    Some(Kind::SeqSet) => {
                        return Err(Error::unsupported("Cardinality of Seq(S) (M1 core)"));
                    }
                    Some(_) if !self.heap.is_finite(s) => return Err(self.not_counted(s)),
                    Some(_) => {}
                }
                if let Some(n) = self.range_cardinality(s) {
                    self.charge(1)?;
                    return Ok(n);
                }
                let n = self.work_cardinality(s)?;
                mk_int(i64::try_from(n).unwrap_or(i64::MAX))
            }
            StdFn::Seq => {
                let s = arg(0)?;
                Ok(self.heap.symbolic(Kind::SeqSet, 0, &[s]))
            }
            StdFn::IsFiniteSet => self.symbolic_finiteness(arg(0)?).map(Handle::bool),
            StdFn::EmptyBag
            | StdFn::SetToBag
            | StdFn::BagToSet
            | StdFn::BagIn
            | StdFn::CopiesIn => self.bag(f, &a),
        }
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

/// Whether a node gives a Boolean under every reading if the error of its open
/// result says so ([`Error::boolean`]). The forms it was compiled from decide
/// ([`dive_ir::certain::passes_on`]), and the node must evaluate its operands
/// as they do. An effect that an open operand may leave out is refused, and so
/// the operand with it says nothing.
fn passes_on(code: &Code, p: P) -> bool {
    code.certain.passes_on(p)
        && matches!(
            code.nodes.get(p as usize),
            Some(
                Node::And(_)
                    | Node::Or(_)
                    | Node::Implies(..)
                    | Node::Not(_)
                    | Node::Equiv(..)
                    | Node::If(..)
                    | Node::Case(..)
                    | Node::Quant {
                        kind: Quant::Exists | Quant::Forall,
                        ..
                    }
                    | Node::Call { .. }
                    | Node::Late { .. }
                    | Node::Spec(_)
            )
        )
}

/// Whether an operand has a Boolean value or gives one under every reading.
fn gives_boolean(operand: &Result<Handle, Error>) -> bool {
    match operand {
        Ok(value) => value.tag() == crate::handle::Tag::Bool,
        Err(error) => error.is_boolean(),
    }
}

/// The text of a value of [`Machine::eval_scalar`].
fn shown_scalar(m: &Machine, h: Handle) -> String {
    if h.is_empty() {
        return String::new();
    }
    crate::eq3::show(&m.heap, h)
}

/// The error `e` of the node `p`. An open node that gives a Boolean under every
/// reading had its effects once. Another one may be evaluated again, as the set
/// of a membership test is, so nothing around it decides past its effect.
fn after_effect(code: &Code, p: P, e: Error) -> Error {
    if !crate::eq3::is_open(&e) || e.is_boolean() || !code.acts(p) {
        return e;
    }
    match code.nodes.get(p as usize) {
        // A call was not settled.
        Some(Node::Lib { op, .. }) if op.impure() => crate::eq3::undecided_after(&e).failing(),
        _ => e.unproven(),
    }
}

/// The open operands of a strong-Kleene connective or quantifier
/// (ADR 0172): the first one's error, and whether there were several. One
/// open operand beside determined ones decides the result as it does, so
/// its proof of dependence carries over; with several, dive has no such
/// proof, and the result is the undecided refusal, which the evaluator
/// settles by running the whole judgment under each reading
/// ([`Machine::settle_jointly`]).
#[derive(Debug, Default)]
pub struct Open {
    /// Held from the first open operand on, with its error.
    first: Option<(Error, dive_value::readings::PassedOver)>,
    several: bool,
    /// Whether an operand may give no Boolean under some reading.
    unproven: bool,
}

impl Open {
    /// Records an open operand's error.
    pub fn note(&mut self, e: Error) {
        self.unproven |= !e.is_boolean();
        if self.first.is_some() {
            self.several = true;
        } else {
            self.first = Some((e, dive_value::readings::PassedOver::new()));
        }
    }

    /// The first open operand's error, when `e` is the failure of a later
    /// one: an evaluation error, which a run where the open operand is false
    /// would not have met.
    #[must_use]
    pub fn before_failure(&mut self, e: &Error) -> Option<Error> {
        if (e.kind() == crate::ErrorKind::Eval || e.fails()) && !crate::eq3::is_open(e) {
            let (first, _) = self.first.take()?;
            Some(first.first_opened().of_part())
        } else {
            None
        }
    }

    /// The error of an undecided result, if any operand was open.
    #[must_use]
    pub fn error(self) -> Option<Error> {
        let (first, _) = self.first?;
        let boolean = !self.unproven;
        if !self.several {
            return Some(first.boolean(boolean));
        }
        let several = crate::eq3::undecided("a result that combines several comparisons");
        Some(several.opened_by(first).boolean(boolean))
    }
}

/// The result of an open computation whose first error was `error`, from its
/// runs under each reading ([`Machine::settle_jointly`]). With `failed`, they
/// met a failure after `error`: a value under one reading and an error under
/// another are then `error`, where the computation stops.
fn concluded<T>(
    error: Error,
    failed: bool,
    verdict: dive_value::readings::Verdict<Shown<T>, Failure>,
    met: &Met,
) -> Result<T, Error> {
    use dive_value::readings::Verdict;
    match verdict {
        Verdict::Agreed(Shown(v, _)) => Ok(v),
        Verdict::Error(Failure(e)) => Err(e),
        // The readings show the result depends; the comparison's own
        // `unspecified-value` names the cause and both of its outcomes.
        Verdict::Unspecified(..) if crate::eq3::is_unspecified(&error) => Err(error),
        Verdict::Unspecified((Shown(_, va), ra), (Shown(_, vb), rb)) => {
            Err(crate::eq3::unspecified(
                error.tlc().unwrap_or(crate::TlcClass::GENERAL),
                &format!("the result is {va} if {ra} and {vb} if {rb}; TLA+ does not say which"),
            ))
        }
        Verdict::Mixed if failed && !met.refused && crate::eq3::is_unspecified(&error) => {
            Err(error)
        }
        Verdict::Mixed | Verdict::Undecided => Err(crate::eq3::undecided_after(&error)),
    }
}

/// A value of a run under one reading, with its text; runs compare by
/// value.
#[derive(Clone)]
struct Shown<T>(T, String);

impl<T: PartialEq> PartialEq for Shown<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

/// An error of a run under one reading; runs compare by class and text.
/// A reading's error. Two readings that stop alike stop in one class: the
/// same kind and TLC error class. Their messages may differ, as when each
/// prints its own representative; the combined result is the first
/// reading's (ADR 0172).
#[derive(Clone)]
struct Failure(Error);

impl PartialEq for Failure {
    fn eq(&self, other: &Self) -> bool {
        self.0.kind() == other.0.kind() && self.0.tlc() == other.0.tlc()
    }
}

/// Whether the comparison `op` holds for an ordering `o` of its operands.
const fn cmp_holds(op: Cmp, o: std::cmp::Ordering) -> bool {
    match op {
        Cmp::Lt => o.is_lt(),
        Cmp::Le => o.is_le(),
        Cmp::Gt => o.is_gt(),
        Cmp::Ge => o.is_ge(),
    }
}

/// TRUE when `yes` holds, FALSE when `no` does, else undecided.
const fn decide(yes: bool, no: bool) -> Option<bool> {
    if yes {
        Some(true)
    } else if no {
        Some(false)
    } else {
        None
    }
}

/// Whether a product, record set, function set or powerset has an unbuilt
/// literal ([`Kind::SetEnum`]) among its axes, at some depth.
pub(crate) fn axes_unbuilt(heap: &Heap, h: Handle, depth: u8) -> bool {
    if depth == 64 || !h.is_compound() {
        return false;
    }
    let v = heap.view(h);
    match v.kind {
        Kind::SetEnum => true,
        Kind::Product | Kind::FcnSet | Kind::RecSet | Kind::Subset => {
            v.data.iter().any(|&c| axes_unbuilt(heap, c, depth + 1))
        }
        _ => false,
    }
}

/// Whether an explicit set, function or record holds an unbuilt literal
/// ([`Kind::SetEnum`]) at some depth.
pub(crate) fn holds_unbuilt(heap: &Heap, h: Handle) -> bool {
    unbuilt_in(heap, h, 0, &mut crate::walk::Memo::default())
}

fn unbuilt_in(heap: &Heap, h: Handle, depth: u8, met: &mut crate::walk::Memo<u8>) -> bool {
    if depth == 64 || !h.is_compound() || met.again_at(h, depth) {
        return false;
    }
    let v = heap.view(h);
    match v.kind {
        Kind::SetEnum => true,
        Kind::Set | Kind::IntFcn | Kind::Fcn => {
            v.data.iter().any(|&c| unbuilt_in(heap, c, depth + 1, met))
        }
        _ => false,
    }
}

/// A binding unit (see [`Machine::units`]).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Unit {
    pub(crate) bind: usize,
    pub(crate) var: Option<usize>,
}

/// The plan's operator as the heap's.
const fn int_op(op: Arith) -> IntOp {
    match op {
        Arith::Add => IntOp::Add,
        Arith::Sub => IntOp::Sub,
        Arith::Mul => IntOp::Mul,
        Arith::Div => IntOp::Div,
        Arith::DivNaturals => IntOp::DivNaturals,
        Arith::Mod => IntOp::Mod,
        Arith::Pow => IntOp::Pow,
    }
}

/// Integer arithmetic on inline operands when its result is certain to be
/// inline and error-free in `mode`; `None` sends it to
/// [`crate::Heap::int_arith`], which handles every other case exactly.
fn fast_arith(op: Arith, x: i64, y: i64, mode: IntMode) -> Option<Handle> {
    let r = match op {
        Arith::Add => x.checked_add(y)?,
        Arith::Sub => x.checked_sub(y)?,
        Arith::Mul => x.checked_mul(y)?,
        // Floored division; in TLC mode only where `Naturals` and
        // `Integers` agree.
        Arith::Div | Arith::DivNaturals if y > 0 && (mode == IntMode::Big || x >= 0) => {
            x.div_euclid(y)
        }
        Arith::Mod if y > 0 => x.rem_euclid(y),
        _ => return None,
    };
    if mode == IntMode::Tlc && i32::try_from(r).is_err() {
        return None;
    }
    Handle::int(r)
}

#[cfg(test)]
#[path = "eval_large_tests.rs"]
mod large_tests;

#[cfg(test)]
#[path = "eval_union_tests.rs"]
mod union_tests;

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, reason = "tests")]
    use super::*;
    use crate::TlcClass;

    /// A primed definition's site (`MemoSite::candidate`) sees a new
    /// primed key value for every enumeration candidate. Its persistent
    /// copies are bounded by the memo cap (#869 review), never one per
    /// candidate, and its results are those of the body throughout.
    #[test]
    fn candidate_site_copies_stay_within_the_memo_cap() {
        use crate::plan::{Code, MemoSite};
        let cap = 64 << 10;
        let store = Arc::new(Store::new(true));
        let opts = Opts {
            memo_cap: cap,
            ..Opts::default()
        };
        let mut m = Machine::new(Arc::clone(&store), 1, opts, Memo::new(&[1]));
        let code = Code {
            nodes: vec![
                Node::Primed(0),
                Node::Tuple(vec![0, 0].into()),
                Node::Memo { site: 0, body: 1 },
            ],
            sites: vec![MemoSite {
                row_input: false,
                name: "F (Primed, action)".into(),
                vars: vec![].into(),
                slots: vec![].into(),
                primed: vec![0].into(),
                step: true,
                candidate: true,
            }],
            ..Code::default()
        };
        let before = store.stats().nodes;
        let candidates: i64 = 20_000;
        for i in 0..candidates {
            let items: Vec<Handle> = (0..6).map(|k| Handle::int(i * 8 + k).unwrap()).collect();
            let x = m.heap.tuple(&items);
            m.s1[0] = x;
            let expected = m.heap.tuple(&[x, x]);
            for _ in 0..4 {
                let r = m.eval(&code, 2).unwrap();
                assert!(
                    compare::equals(&m.heap, r, expected).unwrap(),
                    "candidate {i}"
                );
            }
            m.s1[0] = Handle::EMPTY;
            m.heap.reset();
        }
        let added = store.stats().nodes - before;
        // Each candidate's key and result are two nodes of 6 and 2 handles:
        // copying every one would add `2 * candidates` nodes.
        assert!(
            added < 2 * candidates.unsigned_abs() / 4,
            "{added} persistent nodes"
        );
        assert!(!m.memo.may_keep());
        assert!(m.memo.stats()[0].off);
        assert!(m.memo.stats()[0].hits > 0);
    }

    #[test]
    fn a_transient_bound_stops_an_evaluation_by_name() {
        let mut m = Machine::new(
            Arc::new(Store::with_semantics(true, crate::Semantics::default())),
            0,
            Opts::default(),
            Memo::new(&[]),
        );
        let one = Handle::int(1).unwrap();
        assert_eq!(m.charge(1), Ok(()));
        m.set_transient_bound(4096);
        while m.heap.arena.footprint() <= 4096 {
            m.heap.tuple(&[one, one, one, one]);
        }
        let error = m.charge(1).unwrap_err();
        assert_eq!(error.kind(), crate::ErrorKind::Unsupported);
        assert!(error.message().contains("start-up evaluation memory bound"));
        m.set_transient_bound(usize::MAX);
        assert_eq!(m.charge(1), Ok(()));
        m.heap.reset();
        m.heap.arena.release();
        assert_eq!(m.heap.arena.footprint(), 0);
    }

    #[test]
    fn sequences_keep_the_original_product_range_and_its_member_demand() {
        for tlc in [false, true] {
            let semantics = if tlc {
                crate::Semantics::tlc()
            } else {
                crate::Semantics::default()
            };
            let mut m = Machine::new(
                Arc::new(Store::with_semantics(true, semantics)),
                1,
                Opts::default(),
                Memo::new(&[]),
            );
            let zero = Handle::int(0).unwrap();
            let empty = m.heap.interval(0, -1);
            let product = m.heap.symbolic(Kind::Product, 0, &[empty, zero]);
            let code = Code {
                nodes: vec![Node::Const(product), Node::Std(StdFn::Seq, vec![0].into())],
                ..Code::default()
            };
            let sequences = m.eval(&code, 1).unwrap();
            assert_eq!(m.heap.view(sequences).kind, Kind::SeqSet);
            assert_eq!(m.heap.view(sequences).data, &[product]);
            assert_eq!(m.heap.view(product).data, &[empty, zero]);
            let empty_sequence = m.heap.tuple(&[]);
            assert_eq!(m.member(empty_sequence, sequences), Ok(true));
            let scalar_sequence = m.heap.tuple(&[zero]);
            if tlc {
                let error = m.member(scalar_sequence, sequences).unwrap_err();
                assert_eq!(error.kind(), crate::ErrorKind::Eval);
                assert!(error.message().contains("not a function"));
            } else {
                // A product with an empty factor is empty (ADR 0172).
                assert_eq!(m.member(scalar_sequence, sequences), Ok(false));
            }
            assert_eq!(m.heap.view(sequences).data, &[product]);

            let mut values = vec![zero];
            let nonempty = m.heap.set_from(&mut values);
            let malformed = m.heap.symbolic(Kind::Product, 0, &[nonempty, zero]);
            let code = Code {
                nodes: vec![
                    Node::Const(malformed),
                    Node::Std(StdFn::Seq, vec![0].into()),
                ],
                ..Code::default()
            };
            let sequences = m.eval(&code, 1).unwrap();
            assert_eq!(m.member(empty_sequence, sequences), Ok(true));
            let element = m.heap.tuple(&[zero, zero]);
            let nonempty_sequence = m.heap.tuple(&[element]);
            let error = m.member(nonempty_sequence, sequences).unwrap_err();
            assert_eq!(error.kind(), crate::ErrorKind::Eval);
            assert!(error.message().contains("not a set"));
            assert_eq!(m.heap.view(sequences).data, &[malformed]);
        }
    }

    #[test]
    fn public_cap_shrink_and_memo_move_cannot_add_over_budget_certificates() {
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        for warm_first in [false, true] {
            let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
            let mut m = Machine::new(
                store.clone(),
                0,
                Opts {
                    memo_cap: 2048,
                    ..Opts::default()
                },
                Memo::new(&[]),
            );
            let vertex = m.heap.tuple(&[one]);
            let set = m.heap.set_from(&mut vec![vertex]);
            let set = m.heap.intern_exact(set).unwrap();
            let query = m.heap.tuple(&[two]);
            if warm_first {
                assert_eq!(m.member(query, set), Ok(false));
                assert_eq!(m.memo.bytes(), 128);
                assert_eq!(Arc::weak_count(&store), 1);
            }
            m.memo.set_cap(64);
            assert_eq!(m.memo.bytes(), 0);
            assert_eq!(Arc::weak_count(&store), 0, "release the certificate owner");
            let expected = compare::miss(&m.heap, query, m.heap.view(set).data).map(|()| false);
            assert_eq!(m.member(query, set), expected);
            assert!(m.memo.bytes() <= 64);
            assert!(!m.memo.members_active());

            let memo = std::mem::take(&mut m.memo);
            let mut moved = Machine::new(
                store,
                0,
                Opts {
                    memo_cap: 64,
                    ..Opts::default()
                },
                memo,
            );
            let query = moved.heap.tuple(&[two]);
            assert_eq!(moved.member(query, set), expected);
            assert!(moved.memo.bytes() <= 64);
            assert!(!moved.heap.poisoned());
        }
    }

    #[test]
    fn default_tuple_membership_certificate_preserves_open_values() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::default()));
        let mut m = Machine::new(store, 0, Opts::default(), Memo::new(&[]));
        let mut members: Vec<_> = (1..=4)
            .map(|n| m.heap.tuple(&[Handle::int(n).unwrap()]))
            .collect();
        let set = m.heap.set_from(&mut members);
        let set = m.heap.intern_exact(set).unwrap();
        let absent = m.heap.tuple(&[Handle::int(5).unwrap()]);
        assert_eq!(m.member(absent, set), Ok(false));
        assert!(m.memo.member_witness(m.heap.store(), set).is_some());
        assert_eq!(m.member(absent, set), Ok(false));
        let open = m.heap.tuple(&[Handle::TRUE]);
        assert!(
            m.member(open, set)
                .is_err_and(|error| crate::eq3::is_unspecified(&error))
        );

        let mut members: Vec<_> = (1..=4)
            .map(|n| {
                let singleton = m.heap.set_from(&mut vec![Handle::int(n).unwrap()]);
                m.heap.tuple(&[singleton])
            })
            .collect();
        let nested = m.heap.set_from(&mut members);
        let nested = m.heap.intern_exact(nested).unwrap();
        let singleton = m.heap.set_from(&mut vec![Handle::int(5).unwrap()]);
        let absent = m.heap.tuple(&[singleton]);
        assert_eq!(m.member(absent, nested), Ok(false));
        assert_eq!(m.memo.member_witness(m.heap.store(), nested), None);

        let mut members: Vec<_> = (1..=4)
            .map(|n| m.heap.tuple(&[Handle::int(n).unwrap(); 64]))
            .collect();
        let wide = m.heap.set_from(&mut members);
        let wide = m.heap.intern_exact(wide).unwrap();
        let absent = m.heap.tuple(&[Handle::int(5).unwrap(); 64]);
        assert_eq!(m.member(absent, wide), Ok(false));
        assert_eq!(m.memo.member_witness(m.heap.store(), wide), None);
    }

    #[test]
    fn prepopulated_public_memo_keeps_membership_allocation_within_its_cap() {
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        for cap in [2048, 2079, 2112, 4096, 1 << 20, crate::memo::DEFAULT_CAP] {
            for (semantics, memo_enabled) in [
                (crate::Semantics::tlc(), true),
                (crate::Semantics::default(), true),
                (crate::Semantics::tlc(), false),
                (crate::Semantics::default(), false),
            ] {
                let mut memo = Memo::new(&[1]);
                memo.set_cap(cap);
                memo.put(0, &[one], two);
                assert_eq!(memo.bytes(), 2048);
                let body_bytes = memo.bytes();
                let store = Arc::new(Store::with_semantics(true, semantics));
                let opts = Opts {
                    memo_cap: cap,
                    memo: memo_enabled,
                    ..Opts::default()
                };
                let mut m = Machine::new(store, 0, opts, memo);
                let mut vertices: Vec<_> = (1..=4)
                    .map(|n| m.heap.tuple(&[Handle::int(n).unwrap()]))
                    .collect();
                let set = m.heap.set_from(&mut vertices);
                let set = m.heap.intern_exact(set).unwrap();
                let query = m.heap.tuple(&[Handle::int(5).unwrap()]);
                assert_eq!(m.member(query, set), Ok(false));
                assert!(m.memo.bytes() <= cap);
                assert_eq!(m.memo.get(0, &[one]), Some(two), "keep the body result");
                if cap == 2048 || cap == 2079 || !memo_enabled {
                    assert!(!m.memo.members_active());
                    assert_eq!(m.memo.bytes(), body_bytes);
                } else {
                    assert!(m.memo.members_active());
                    assert!(m.memo.bytes() > body_bytes);
                    if cap == 2112 {
                        assert_eq!(m.memo.bytes(), 2112, "only 64 bytes remain");
                    }
                }
                if cap == 2048 {
                    m.memo.set_cap(64);
                    assert_eq!(m.memo.bytes(), body_bytes, "retain existing body storage");
                    assert_eq!(m.memo.get(0, &[one]), Some(two));
                    assert_eq!(m.member(query, set), Ok(false));
                    assert_eq!(m.memo.bytes(), body_bytes, "add no certificate bytes");
                }
                // Subsequent ordinary table growth must respect the reduced
                // allowance as well as the pre-existing table allocation.
                for i in 1..1000 {
                    m.memo.put(0, &[Handle::int(i).unwrap()], two);
                    assert!(m.memo.bytes() <= cap);
                }
                assert!(!m.heap.poisoned());
            }
        }
    }

    #[test]
    fn public_heap_replacement_cannot_reuse_another_stores_membership_proof() {
        fn values(heap: &mut Heap, name: &str) -> (Handle, Handle) {
            let one = Handle::int(1).unwrap();
            let model = Handle::model(heap.store().strings().intern(name).unwrap());
            let witness = heap.tuple(&[one]);
            let witness = heap.intern_exact(witness).unwrap();
            let other = heap.tuple(&[model]);
            let other = heap.intern_exact(other).unwrap();
            let set = heap.set_from(&mut vec![witness, other]);
            let set = heap.intern_exact(set).unwrap();
            (set, witness)
        }

        for hashcons in [true, false] {
            let store = Arc::new(Store::with_semantics(hashcons, crate::Semantics::tlc()));
            let old_owner = Arc::downgrade(&store);
            let mut m = Machine::new(store, 0, Opts::default(), Memo::new(&[]));
            let (old_set, old_witness) = values(&mut m.heap, "u");
            let two = Handle::int(2).unwrap();
            let query = m.heap.tuple(&[two]);
            assert_eq!(m.member(query, old_set), Ok(false));
            assert!(m.memo.bytes() > 0);

            let store = Arc::new(Store::with_semantics(hashcons, crate::Semantics::tlc()));
            let mut replacement = Heap::new(store, false, false);
            let (set, witness) = values(&mut replacement, "T_x");
            assert_eq!(old_set, set, "complete set handles collide across stores");
            assert_eq!(old_witness, witness, "witness handles also collide");
            m.heap = replacement;
            assert!(
                old_owner.upgrade().is_none(),
                "a certificate does not retain Store"
            );
            let query = m.heap.tuple(&[two]);
            let expected = compare::miss(&m.heap, query, m.heap.view(set).data).map(|()| false);
            assert!(expected.is_err(), "typed versus integer constraints refuse");
            assert_eq!(m.member(query, set), expected, "warm equals the full miss");
            assert_eq!(m.memo.bytes(), 0, "rebind drops the old entries");
            m.memo.clear();
            assert_eq!(m.member(query, set), expected, "cold equals the full miss");
            assert!(!m.heap.poisoned());
        }
    }

    #[test]
    fn membership_certificates_respect_profiles_epochs_and_machine_stores() {
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        for hashcons in [false, true] {
            let store = Arc::new(Store::with_semantics(hashcons, crate::Semantics::tlc()));
            let opts = Opts {
                memo_cap: 512,
                ..Opts::default()
            };
            let mut m = Machine::new(store.clone(), 0, opts, Memo::new(&[]));
            let u = Handle::model(store.strings().intern("u").unwrap());
            let genesis = m.heap.tuple(&[]);
            let vertex = m.heap.tuple(&[u, one]);
            let set = m.heap.set_from(&mut vec![genesis, vertex]);
            let set = m.heap.intern_exact(set).unwrap();
            let query = m.heap.tuple(&[u, two]);
            assert_eq!(m.member(query, set), Ok(false));
            let vertex = m.memo.member_witness(m.heap.store(), set).unwrap();
            assert_eq!(m.memo.bytes(), 32);
            m.heap.reset();
            let mark = m.heap.mark();
            let query = m.heap.tuple(&[u, two]);
            assert_eq!(m.member(query, set), Ok(false));
            m.heap.rollback(mark);
            let query = m.heap.tuple(&[u, two]);
            assert_eq!(m.member(query, set), Ok(false));
            let ephemeral = m.heap.set_from(&mut vec![query]);
            assert_eq!(m.member(vertex, ephemeral), Ok(false));
            assert_eq!(m.memo.member_witness(m.heap.store(), ephemeral), None);
            assert!(!m.heap.poisoned());

            let mut worker = Machine::new(store, 0, opts, Memo::new(&[]));
            assert_eq!(worker.memo.member_witness(worker.heap.store(), set), None);
            let query = worker.heap.tuple(&[u, two]);
            assert_eq!(worker.member(query, set), Ok(false));
            assert!(
                worker
                    .memo
                    .member_witness(worker.heap.store(), set)
                    .is_some()
            );
            let reused = std::mem::take(&mut worker.memo);
            let other = Arc::new(Store::with_semantics(hashcons, crate::Semantics::tlc()));
            let mut worker = Machine::new(other, 0, opts, reused);
            assert_eq!(worker.memo.member_witness(worker.heap.store(), set), None);
            assert_eq!(worker.memo.bytes(), 0);
        }
        for (semantics, memo_enabled) in [
            (crate::Semantics::default(), true),
            (crate::Semantics::tlc(), false),
        ] {
            let store = Arc::new(Store::with_semantics(true, semantics));
            let mut m = Machine::new(
                store,
                0,
                Opts {
                    memo: memo_enabled,
                    ..Opts::default()
                },
                Memo::new(&[]),
            );
            assert_eq!(m.memo.members_active(), memo_enabled);
            let vertex = m.heap.tuple(&[one]);
            let set = m.heap.set_from(&mut vec![vertex]);
            let set = m.heap.intern_exact(set).unwrap();
            let query = m.heap.tuple(&[two]);
            assert_eq!(m.member(query, set), Ok(false));
            assert_eq!(m.memo.bytes(), 0);
        }
    }

    #[test]
    fn arithmetic_errors_carry_tlc_classes() {
        let exc = |c| Some(TlcClass::eval_exception(c));
        for mode in [crate::int::IntMode::Big, crate::int::IntMode::Tlc] {
            let mut h =
                crate::Heap::new(std::sync::Arc::new(crate::Store::default()), false, false);
            h.set_int_mode(mode);
            let n = |v| Handle::int(v).unwrap();
            let mut class = |op, x, y| h.int_arith(op, n(x), n(y)).unwrap_err().tlc();
            assert_eq!(class(IntOp::Div, 1, 0), exc(2179));
            assert_eq!(class(IntOp::Mod, 1, 0), exc(2169));
            assert_eq!(class(IntOp::Pow, 2, -1), exc(2169));
            assert_eq!(class(IntOp::Pow, 0, 0), exc(2180));
        }
        let mut h = crate::Heap::new(std::sync::Arc::new(crate::Store::default()), false, false);
        h.set_int_mode(crate::int::IntMode::Tlc);
        let big = h
            .int_arith(
                IntOp::Mul,
                Handle::int(1 << 20).unwrap(),
                Handle::int(1 << 20).unwrap(),
            )
            .unwrap_err();
        assert_eq!(big.tlc(), exc(2178));
    }
}

#[cfg(test)]
mod recursive_call_bounds {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Debug)]
    struct StopAfterOne(AtomicUsize);
    impl WorkControl for StopAfterOne {
        fn proceed(&self) -> bool {
            self.0.fetch_add(1, Ordering::Relaxed) == 0
        }
    }

    #[test]
    fn recursive_calls_poll_work_and_restore_depth_and_frames_after_stops()
    -> Result<(), Box<dyn std::error::Error>> {
        let code = Code {
            nodes: vec![Node::Call {
                fun: 0,
                args: Box::new([]),
            }],
            funs: vec![crate::plan::Fun {
                action: None,
                name: "loop".into(),
                params: 0,
                frame: 0,
                body: 0,
                caps: Box::new([]),
                late: Box::new([]),
            }],
            ..Default::default()
        };
        let mut m = Machine::new(
            Arc::new(Store::default()),
            0,
            Opts::default(),
            Memo::default(),
        );
        let control = Arc::new(StopAfterOne(AtomicUsize::new(0)));
        m.set_work_control(Some(control.clone()));
        let stopped = m.eval(&code, 0).err().ok_or("expected cooperative stop")?;
        assert_eq!(stopped.kind(), crate::ErrorKind::Stop);
        assert_eq!(control.0.load(Ordering::Relaxed), 2);
        assert_eq!(m.depth, 0);
        assert_eq!(m.frame, Vec::<Handle>::new());
        m.set_work_control(None);
        let bounded = m.eval(&code, 0).err().ok_or("expected depth refusal")?;
        assert_eq!(bounded.kind(), crate::ErrorKind::Unsupported);
        assert!(bounded.message().contains("recursive-call depth limit"));
        assert_eq!(m.depth, 0);
        assert_eq!(m.frame, Vec::<Handle>::new());
        Ok(())
    }
}

#[cfg(test)]
mod thunk_rollback {
    #![allow(clippy::unwrap_used, reason = "tests")]
    use super::*;

    /// Slot 0's thunk is a tuple of `x`: a transient.
    fn code() -> Code {
        Code {
            nodes: vec![
                Node::Var(0),
                Node::Tuple(Box::new([0, 0])),
                Node::Lazy { slot: 0, body: 1 },
            ],
            ..Default::default()
        }
    }

    fn machine() -> Machine {
        let mut m = Machine::new(
            Arc::new(Store::default()),
            1,
            Opts::default(),
            Memo::default(),
        );
        m.s0[0] = Handle::int(1).unwrap();
        m
    }

    #[test]
    fn a_thunk_forced_in_a_left_frame_releases_the_rollback() {
        let code = code();
        let mut m = machine();
        let outer = m.enter(1);
        let before = m.heap.mark();
        let since = m.thunk_mark();
        let inner = m.enter(1);
        let v = m.eval(&code, 2).unwrap();
        assert!(v.is_transient());
        // While the check's frame is live, its slot holds the value.
        assert!(!m.thunks_released(since));
        m.leave(inner);
        assert!(m.thunks_released(since));
        m.heap.rollback(before);
        assert!(!m.heap.poisoned());
        // The outer frame's own thunk is unforced and evaluates afresh.
        let w = m.eval(&code, 2).unwrap();
        assert!(compare::equals(&m.heap, w, w).unwrap());
        assert!(!m.heap.poisoned());
        m.leave(outer);
    }

    #[test]
    fn a_thunk_forced_in_a_live_frame_keeps_the_values_it_holds() {
        let code = code();
        let mut m = machine();
        let outer = m.enter(1);
        let since = m.thunk_mark();
        let v = m.eval(&code, 2).unwrap();
        let inner = m.enter(1);
        m.leave(inner);
        // The live slot holds a value built after the mark: no rollback.
        assert!(!m.thunks_released(since));
        // An enclosing scope still sees it, and a later scope does not.
        assert!(!m.thunks_released(0));
        let later = m.thunk_mark();
        assert!(m.thunks_released(later));
        assert_eq!(m.eval(&code, 2).unwrap(), v);
        assert!(!m.heap.poisoned());
        m.leave(outer);
        // Leaving the last frame drops every slot.
        assert!(m.thunks_released(0));
    }

    #[test]
    fn a_released_inner_scope_keeps_the_enclosing_scopes_live_slots() {
        let code = code();
        let mut m = machine();
        let outer = m.enter(1);
        let since = m.thunk_mark();
        m.eval(&code, 2).unwrap();
        let inner_since = m.thunk_mark();
        let inner = m.enter(1);
        m.eval(&code, 2).unwrap();
        m.leave(inner);
        assert!(m.thunks_released(inner_since));
        assert!(!m.thunks_released(since));
        m.leave(outer);
    }
}

#[cfg(test)]
mod work_poll_bound {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// Proceeds for the first `allow` polls, then refuses.
    #[derive(Debug)]
    struct Allow {
        allow: usize,
        polls: AtomicUsize,
    }
    impl WorkControl for Allow {
        fn proceed(&self) -> bool {
            self.polls.fetch_add(1, Ordering::Relaxed) < self.allow
        }
    }

    fn machine(allow: usize) -> (Machine, Arc<Allow>) {
        let mut m = Machine::new(
            Arc::new(Store::default()),
            0,
            Opts::default(),
            Memo::default(),
        );
        let control = Arc::new(Allow {
            allow,
            polls: AtomicUsize::new(0),
        });
        m.set_work_control(Some(control.clone()));
        (m, control)
    }

    fn polls(control: &Allow) -> usize {
        control.polls.load(Ordering::Relaxed)
    }

    #[test]
    fn the_first_charge_after_installation_polls() {
        let (mut m, control) = machine(0);
        let error = m.charge(1).err();
        assert!(error.is_some_and(|e| e.kind() == crate::ErrorKind::Stop));
        assert_eq!(polls(&control), 1);
        assert!(m.heap.work_interrupted());
    }

    #[test]
    fn a_stop_is_seen_within_the_documented_unit_bound() {
        let units = usize::try_from(WORK_POLL_UNITS).unwrap_or(usize::MAX);
        for n in [0, 1, 3] {
            let (mut m, control) = machine(1);
            let mut charged = 0usize;
            let mut calls = 0usize;
            let stopped = loop {
                let result = m.charge(n);
                calls += 1;
                if let Err(error) = result {
                    break error;
                }
                charged += n.max(1);
                assert!(calls <= units + 1, "no stop within the bound (n={n})");
            };
            assert_eq!(stopped.kind(), crate::ErrorKind::Stop);
            assert_eq!(polls(&control), 2);
            // The first charge polled; the refused poll came on the charge
            // that would carry the units since it to the bound.
            assert!(charged < units + n.max(1), "n={n} charged={charged}");
            assert!(calls <= units + 1, "n={n} calls={calls}");
            // Once refused, every later charge polls again.
            for _ in 0..3 {
                assert!(m.charge(1).is_err());
            }
            assert_eq!(polls(&control), 5);
        }
    }

    #[test]
    fn a_large_charge_polls_before_its_work() {
        let (mut m, control) = machine(1);
        assert_eq!(m.charge(1), Ok(()));
        let big = usize::try_from(WORK_POLL_UNITS).unwrap_or(usize::MAX);
        let error = m.charge(big).err();
        assert!(error.is_some_and(|e| e.kind() == crate::ErrorKind::Stop));
        assert_eq!(polls(&control), 2);
    }

    #[test]
    fn bounded_fuel_and_transients_are_checked_on_every_charge_and_polled_on_the_bound() {
        let units = usize::try_from(WORK_POLL_UNITS).unwrap_or(usize::MAX);
        let (mut m, control) = machine(usize::MAX);
        assert_eq!(m.charge(1), Ok(()));
        m.set_fuel(10);
        for spent in 1..=10 {
            assert_eq!(m.charge(1), Ok(()));
            assert_eq!(m.fuel, 10 - spent);
        }
        let error = m.charge(1).err();
        assert!(error.is_some_and(|e| e.kind() == crate::ErrorKind::Unsupported));
        assert_eq!(polls(&control), 1);
        m.set_fuel(u64::MAX);
        m.heap.tuple(&[Handle::TRUE]);
        m.set_transient_bound(0);
        let error = m.charge(1).err();
        assert!(error.is_some_and(|e| e.kind() == crate::ErrorKind::Unsupported));
        m.set_transient_bound(usize::MAX);
        // Twelve charges since the one that polled: the bound counts the
        // bounded and unbounded charges alike, so charge 33 polls.
        for _ in 13..units {
            assert_eq!(m.charge(1), Ok(()));
        }
        assert_eq!(polls(&control), 1);
        assert_eq!(m.charge(1), Ok(()));
        assert_eq!(polls(&control), 2);
        // A bounded machine still polls within the bound.
        m.set_fuel(u64::MAX - 1);
        for _ in 1..units {
            assert_eq!(m.charge(1), Ok(()));
        }
        assert_eq!(polls(&control), 2);
        assert_eq!(m.charge(1), Ok(()));
        assert_eq!(polls(&control), 3);
    }

    #[test]
    fn bounded_inline_charges_spend_fuel_and_poll_exactly_as_the_slow_path() {
        let units = WORK_POLL_UNITS;
        let (mut m, control) = machine(usize::MAX);
        m.set_fuel(100);
        // The first charge polls; each later poll comes after `units` poll
        // units, where a zero charge counts one unit and spends no fuel.
        let mut fuel = 100u64;
        let mut since_poll = 0u64;
        let mut expected_polls = 0usize;
        for n in [0usize, 1, 5, 0, 3, 7, 2, 0, 9, 4, 1, 6, 0, 8, 2, 5, 3] {
            let poll_units = (n as u64).max(1);
            if expected_polls == 0 || since_poll + poll_units >= units {
                expected_polls += 1;
                since_poll = 0;
            } else {
                since_poll += poll_units;
            }
            assert_eq!(m.charge(n), Ok(()));
            fuel -= n as u64;
            assert_eq!(m.fuel, fuel);
            assert_eq!(polls(&control), expected_polls);
        }
        // Fuel that does not cover a charge refuses it and is spent.
        let left = usize::try_from(fuel).unwrap_or(usize::MAX);
        let error = m.charge(left + 1).err();
        assert!(error.is_some_and(|e| e.kind() == crate::ErrorKind::Unsupported));
        assert!(m.fuel_exhausted());
    }

    #[test]
    fn reinstalling_a_control_polls_at_once() {
        let (mut m, control) = machine(usize::MAX);
        assert_eq!(m.charge(1), Ok(()));
        assert_eq!(polls(&control), 1);
        let deny = Arc::new(Allow {
            allow: 0,
            polls: AtomicUsize::new(0),
        });
        m.set_work_control(Some(deny.clone()));
        assert!(m.charge(1).is_err());
        assert_eq!(polls(&deny), 1);
    }
}

#[cfg(test)]
mod bounded_analysis_machine {
    #![allow(clippy::unwrap_used, reason = "tests")]
    use super::*;
    use crate::plan::MemoSite;

    fn memo_code(step: bool) -> Code {
        Code {
            nodes: vec![
                Node::Const(Handle::int(7).unwrap()),
                Node::Memo { site: 0, body: 0 },
            ],
            sites: vec![MemoSite {
                row_input: false,
                name: "site".into(),
                vars: Box::new([0]),
                slots: Box::new([]),
                primed: Box::new([]),
                step,
                candidate: false,
            }],
            ..Default::default()
        }
    }

    fn machine(memo_on: bool, memo: Memo) -> Machine {
        let opts = Opts {
            memo: memo_on,
            step_memo: memo_on,
            ..Opts::default()
        };
        let mut m = Machine::new(Arc::new(Store::default()), 1, opts, memo);
        m.s0[0] = Handle::int(1).unwrap();
        m
    }

    #[test]
    fn memo_off_machines_evaluate_memo_bodies_without_reading_or_filling_a_site() {
        // Control: with memoization on, the site is looked up and filled.
        let mut on = machine(true, Memo::new(&[1]));
        assert_eq!(
            on.eval(&memo_code(false), 1).unwrap(),
            Handle::int(7).unwrap()
        );
        assert_eq!(on.memo.stats()[0].lookups, 1);
        assert!(on.memo.bytes() > 0);
        // memo = step_memo = false: even a site with a table is never used.
        let mut off = machine(false, Memo::new(&[1]));
        for _ in 0..2 {
            assert_eq!(
                off.eval(&memo_code(false), 1).unwrap(),
                Handle::int(7).unwrap()
            );
        }
        assert_eq!(off.memo.stats()[0].lookups, 0);
        assert_eq!(off.memo.bytes(), 0);
        // An analysis machine owns a table-less Memo, so not even a step
        // site (which ignores Opts::memo) can read or fill one.
        let mut analysis = machine(false, Memo::default());
        for step in [false, true] {
            assert_eq!(
                analysis.eval(&memo_code(step), 1).unwrap(),
                Handle::int(7).unwrap()
            );
        }
        assert_eq!(analysis.memo.stats(), Vec::new());
        assert_eq!(analysis.memo.bytes(), 0);
    }

    #[test]
    fn bounded_machines_precharge_big_powers_before_allocating() {
        let pow = |x: i64, y: i64| Code {
            nodes: vec![
                Node::Const(Handle::int(x).unwrap()),
                Node::Const(Handle::int(y).unwrap()),
                Node::Arith(Arith::Pow, 0, 1),
            ],
            ..Default::default()
        };
        let mut m = machine(false, Memo::default());
        // 3^100000 has about 158,497 bits (2,476 words): more than the fuel.
        m.set_fuel(1000);
        let nodes = m.heap.arena().peak().0;
        let error = m.eval(&pow(3, 100_000), 2).unwrap_err();
        assert_eq!(error.kind(), crate::ErrorKind::Unsupported);
        assert!(m.fuel_exhausted());
        assert_eq!(m.heap.arena().peak().0, nodes, "no digits allocated");
        // Within the fuel the exact big result is built.
        m.set_fuel(1 << 20);
        let big = m.eval(&pow(3, 100_000), 2).unwrap();
        assert_eq!(
            m.heap.big(big).unwrap(),
            num_traits::Pow::pow(num_bigint::BigInt::from(3), 100_000_u32)
        );
        assert!(!m.fuel_exhausted());
        // Small and TLC-mode powers cost no digit fuel.
        m.set_fuel(4);
        assert_eq!(m.eval(&pow(2, 10), 2).unwrap(), Handle::int(1024).unwrap());
        m.heap.set_int_mode(crate::int::IntMode::Tlc);
        m.set_fuel(4);
        assert_eq!(m.eval(&pow(2, 10), 2).unwrap(), Handle::int(1024).unwrap());
    }
}

#[cfg(test)]
mod same_vars {
    #![allow(clippy::unwrap_used, reason = "tests")]
    use super::*;

    /// `<<x, <<y, z>>>> = <<x', <<y', z'>>>>` behind a thunk (node 8), and
    /// its `SameVars` (node 15).
    fn code() -> Code {
        Code {
            nodes: vec![
                Node::Var(0),
                Node::Var(1),
                Node::Var(2),
                Node::Tuple(Box::new([1, 2])),
                Node::Tuple(Box::new([0, 3])),
                Node::Lazy { slot: 0, body: 4 },
                Node::Primed(0),
                Node::Primed(1),
                Node::Eq(5, 13),
                Node::Primed(2),
                Node::Tuple(Box::new([7, 9])),
                Node::Tuple(Box::new([6, 10])),
                Node::Lazy { slot: 1, body: 11 },
                Node::Lazy { slot: 2, body: 12 },
                Node::Const(Handle::TRUE),
                Node::SameVars {
                    eq: 8,
                    leaves: Box::new([(0, 1), (1, 2), (2, 2)]),
                    thunks: Box::new([0, 1, 2]),
                },
            ],
            ..Default::default()
        }
    }

    fn values(m: &mut Machine) -> Vec<Handle> {
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        let text = m.heap.string("a").unwrap();
        let set = m.heap.set_enum(&[one, two]);
        let set = m.heap.intern(set).unwrap();
        let other = m.heap.set_enum(&[one]);
        let other = m.heap.intern(other).unwrap();
        let fcn = m.heap.int_fcn(1, &[set, text]);
        let fcn = m.heap.intern_exact(fcn).unwrap();
        // A symbolic interval is not materialized: `Eq` normalizes it.
        let interval = m.heap.interval(1, 2);
        let interval = m.heap.intern_exact(interval).unwrap();
        vec![one, two, text, set, other, fcn, interval, Handle::EMPTY]
    }

    /// The `SameVars` result equals the `Eq` it wraps on every pair of
    /// rows drawn from `values`, error for error.
    fn agrees(semantics: crate::store::Semantics) {
        let code = code();
        let store = Arc::new(Store::with_semantics(true, semantics));
        let mut m = Machine::new(store, 3, Opts::default(), Memo::default());
        let values = values(&mut m);
        let pick = |i: usize| values[i % values.len()];
        let mut checked = 0;
        for i in 0..values.len().pow(2) {
            let (a, b) = (i % values.len(), i / values.len());
            for row in [[a, a, b], [a, b, b], [b, a, a], [a, a, a]] {
                let before: Vec<_> = row.iter().map(|&k| pick(k)).collect();
                for after in [before.clone(), vec![pick(b), before[1], before[2]]] {
                    m.s0.copy_from_slice(&before);
                    m.s1.copy_from_slice(&after);
                    let frame = m.enter(3);
                    let eq = m.eval(&code, 8).map_err(|e| e.kind());
                    m.leave(frame);
                    let frame = m.enter(3);
                    let same = m.eval(&code, 15).map_err(|e| e.kind());
                    m.leave(frame);
                    assert_eq!(same, eq, "{before:?} {after:?}");
                    // With the handles a row proof admits recorded as
                    // proven, the result is the same.
                    let proven: Vec<_> = before
                        .iter()
                        .chain(&after)
                        .copied()
                        .filter(|&h| m.heap.materialized_within(&[h], 4096, None))
                        .collect();
                    let keep = |row: &[Handle]| -> Vec<Handle> {
                        row.iter()
                            .map(|&h| {
                                if proven.contains(&h) {
                                    h
                                } else {
                                    Handle::EMPTY
                                }
                            })
                            .collect()
                    };
                    m.set_proven_materialized(&keep(&before), &keep(&after), []);
                    let frame = m.enter(3);
                    let reused = m.eval(&code, 15).map_err(|e| e.kind());
                    m.leave(frame);
                    m.set_proven_materialized(&[], &[], []);
                    assert_eq!(reused, eq, "{before:?} {after:?} with proofs");
                    checked += 1;
                }
            }
        }
        assert!(checked > 100);
        assert!(!m.heap.poisoned());
    }

    /// Set membership with recorded proofs agrees with membership without
    /// them, and an operand nobody recorded still refuses when it is not
    /// materialized.
    #[test]
    fn membership_reuses_only_recorded_proofs() {
        let store = Arc::new(Store::default());
        let mut m = Machine::new(store, 2, Opts::default(), Memo::default());
        // Bounded fuel: membership takes the checked path, not the index.
        m.set_fuel(1 << 30);
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        // Persistent copies without the cached proof, as snapshot restore
        // and owned exchange produce them.
        let inner = m.heap.set_from(&mut vec![one, two]);
        let inner = m.heap.unmarked_copy(inner);
        let single = m.heap.set_from(&mut vec![one]);
        let single = m.heap.unmarked_copy(single);
        let outer = m.heap.set_from(&mut vec![inner, single]);
        let outer = m.heap.unmarked_copy(outer);
        let other = m.heap.set_from(&mut vec![two]);
        let other = m.heap.unmarked_copy(other);
        let interval = m.heap.interval(1, 2);
        let interval = m.heap.intern_exact(interval).unwrap();
        let lazy = m.heap.set_from(&mut vec![interval]);
        let lazy = m.heap.unmarked_copy(lazy);
        for h in [inner, single, outer, other] {
            assert!(!m.heap.proved_concrete(h));
            assert!(m.heap.materialized_within(&[h], 64, None));
        }
        assert!(!m.heap.materialized_within(&[lazy], 64, None));
        let cases = [(inner, outer), (other, outer), (one, inner), (two, single)];
        for (x, set) in cases {
            m.set_proven_materialized(&[], &[], []);
            let plain = m.member(x, set).map_err(|e| e.kind());
            assert!(plain.is_ok(), "{x:?} {set:?} {plain:?}");
            m.set_proven_materialized(&[x], &[set], []);
            assert_eq!(m.member(x, set).map_err(|e| e.kind()), plain);
            m.set_proven_materialized(&[], &[], [x, set]);
            assert_eq!(m.member(x, set).map_err(|e| e.kind()), plain);
        }
        assert_eq!(m.member(inner, outer).ok(), Some(true));
        assert_eq!(m.member(other, outer).ok(), Some(false));
        assert_eq!(m.member(two, single).ok(), Some(false));
        // An unmaterialized operand that is not recorded still refuses,
        // with or without proofs recorded for the other operand.
        m.set_proven_materialized(&[], &[], []);
        let refused = m.member(lazy, outer).map_err(|e| e.kind());
        assert!(refused.is_err());
        m.set_proven_materialized(&[outer], &[], []);
        assert_eq!(m.member(lazy, outer).map_err(|e| e.kind()), refused);
        m.set_proven_materialized(&[], &[], []);
        assert!(!m.heap.poisoned());
    }

    #[test]
    fn same_vars_agrees_with_the_tuple_equality_it_wraps() {
        agrees(crate::store::Semantics::default());
        agrees(crate::store::Semantics::tlc());
    }

    #[test]
    fn a_forced_thunk_is_read_as_the_tuple_equality_reads_it() {
        let code = code();
        let mut m = Machine::new(
            Arc::new(Store::default()),
            3,
            Opts::default(),
            Memo::default(),
        );
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        m.s0.copy_from_slice(&[one, one, one]);
        m.s1.copy_from_slice(&[one, one, one]);
        let frame = m.enter(3);
        // A cached value the variables no longer give is what `Eq` reads.
        let stale = m.heap.tuple(&[two, two]);
        m.set_slot(0, stale);
        assert_eq!(m.eval(&code, 15).unwrap(), Handle::FALSE);
        for slot in 0..3 {
            m.set_slot(slot, Handle::EMPTY);
        }
        assert_eq!(m.eval(&code, 15).unwrap(), Handle::TRUE);
        // The direct comparison forces no thunk.
        assert!((0..3).all(|slot| m.slot(slot).is_empty()));
        m.s1[2] = two;
        assert_eq!(m.eval(&code, 15).unwrap(), Handle::FALSE);
        assert!((0..3).all(|slot| m.slot(slot).is_empty()));
        m.leave(frame);
    }
}

/// The candidates a `CHOOSE` may still try over a domain beyond dive's
/// enumeration limit; unbounded otherwise.
struct CandidateCap {
    left: Option<usize>,
}

impl CandidateCap {
    fn new(capped: bool, cap: usize) -> Self {
        Self {
            left: capped.then_some(cap),
        }
    }

    /// Counts one candidate, refusing by name once the cap is spent.
    fn take(&mut self) -> Result<(), Error> {
        match &mut self.left {
            Some(0) => Err(Error::unsupported(
                "CHOOSE over an interval larger than dive's enumeration limit of 2147483647 elements, with no witness among its first 2147483647 candidates",
            )),
            Some(n) => {
                *n -= 1;
                Ok(())
            }
            None => Ok(()),
        }
    }
}

#[cfg(test)]
mod candidate_cap_tests {
    use super::CandidateCap;

    #[test]
    fn a_capped_search_refuses_after_its_candidates() {
        let mut cap = CandidateCap::new(true, 3);
        for _ in 0..3 {
            assert!(cap.take().is_ok());
        }
        let refused = cap.take().map_err(|e| e.to_string());
        let named = "with no witness among its first 2147483647 candidates";
        assert!(
            refused.as_ref().is_err_and(|m| m.contains(named)),
            "{refused:?}"
        );
        let mut open = CandidateCap::new(false, 0);
        assert!((0..10).all(|_| open.take().is_ok()));
    }
}
