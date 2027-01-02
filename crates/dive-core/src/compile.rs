//! The plan compiler: `dive_ir` plus the binder
//! handoff to a [`Plan`].
//!
//! Passes, in one walk:
//!
//! 1. **Static resolution.** Configuration redirects (`Op <- D`), startup
//!    values of constant definitions and constants become pool constants.
//! 2. **Operator inlining.** Every non-recursive user operator is inlined.
//!    Each argument is substituted directly when it is a literal, a constant,
//!    a bound variable or a state read (pure and unable to fail); otherwise it
//!    becomes a thunk slot, forced at most once per activation; an argument
//!    that reads primed variables is re-evaluated by name, as TLC's cache
//!    check would see a different successor buffer. Zero-arity `LET`
//!    definitions are thunks, re-enumerated by name in action position
//!    (TLC binds no `LET` in the generator). Recursive operators are
//!    compiled once into their own frame.
//! 3. **Slot resolution.** Locals become offsets in one flat frame per role.
//! 4. **Specialization.** Arithmetic, comparisons, `x' = e`, `x' \in S`,
//!    `UNCHANGED` of variable tuples, record fields by constant name, and
//!    membership in symbolic sets get their own node kinds.
//! 5. **Constant folding.** A closed subexpression (no state read, no free
//!    slot) is evaluated once at compile time; if it fails it is left alone,
//!    so the error surfaces where TLC raises it.
//! 6. **Read sets and memo sites.** Every node records the variables and
//!    free slots it reads; invariant and constraint conjuncts and action
//!    guards become memo sites keyed on them.
//!
//! Anything else is refused, naming the construct.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use dive_ir::certain::Form;
use dive_ir::{
    Arg, Bound, BuiltinOp, DefId, DefScope, Expr, ExprId, Ir, JunctionKind, Level, LocalRef, OpRef,
    QuantKind, Slot, StdOp,
};
use dive_value::Value;

use crate::Error;
use crate::eval::Machine;
use crate::handle::Handle;
use crate::memo::{MAX_KEY, Memo};
use crate::node::Kind;
use crate::opts::Opts;
use crate::plan::{
    Action, Arith, Bind, Check, Cmp, Code, CompileStats, Conjunct, Fun, G, GNode, LibArg, MemoSite,
    Node, P, Plan, Quant, Reads, SetOp, StdFn, Update,
};
use crate::store::Store;

#[path = "compile_gen.rs"]
mod generator;

#[path = "compile_select.rs"]
mod select;

#[path = "compile_atom_reads.rs"]
mod atom_reads;
#[path = "compile_action_batch.rs"]
mod batch;
pub use batch::ActionBatch;

#[path = "compile_split.rs"]
mod split;

#[path = "compile_composition.rs"]
mod composition;

#[path = "compile_contexts.rs"]
mod contexts;

/// The largest plan the compiler builds (inlining blow-up guard).
const MAX_NODES: usize = 4_000_000;

/// How many expressions and nodes are compiled between two looks at the run's
/// limits. A plan of fewer is compiled whatever the limits are, so that what
/// it refuses is reported.
const STEPS_PER_LOOK: u32 = 1 << 14;
const MAX_GUARD_DEPTH: usize = 32;

/// The most loop iterations one constant fold may spend. A larger
/// closed expression, such as `CoffeeCan`'s initial filter over 1,002,001
/// records (over 10,201 already at 100 beans), is left to run time, where
/// the generator streams it instead of building it in the compile arena.
/// Type sets of a few hundred records, such as `MCNano`'s
/// `SignedBlock \cup {NoBlock}` (593 records, about 5,000 iterations), fit
/// and are folded once instead of being rebuilt in every state.
pub const FOLD_FUEL: u64 = 1 << 16;

/// The most loop iterations all constant folds of one compile may spend
/// together: the compile-time budget. Once it is spent, nothing more
/// is folded.
pub const FOLD_BUDGET: u64 = 1 << 22;

/// The most loop iterations the start-up evaluation of one closed
/// zero-arity definition whose fold ran out of [`FOLD_FUEL`] may spend
/// (`Compiler::settle`). `LeastCircularSubstring`'s
/// `Corpus == ZSeq(CharacterSet)` (9,841 sequences in the Medium model,
/// about 217,000 iterations) fits, and is built once instead of in every
/// state that tests membership in it.
pub const SETTLE_FUEL: u64 = 1 << 22;

/// The most loop iterations all such start-up evaluations of one compile
/// may spend together.
pub const SETTLE_BUDGET: u64 = 1 << 24;

/// A role as `dive-model`'s binder split it: an expression evaluated in a
/// definition's frame, with some of that frame's slots bound to values.
#[derive(Clone, Debug)]
pub struct Role {
    /// The name TLC reports.
    pub name: String,
    /// The expression.
    pub expr: ExprId,
    /// The definition whose frame it is evaluated in.
    pub def: DefId,
    /// Slots of that frame bound by splitting (`\E` variables and inlined
    /// parameters), with their values.
    pub slots: Vec<(Slot, Value)>,
    /// When [`Self::def`] is a `LET` operator or `LAMBDA` that splitting
    /// inlined, the frames around it, outermost (a top-level definition)
    /// first: each enclosing definition with the slots splitting bound in
    /// it. Empty for a top-level definition.
    pub outer: Vec<(DefId, Vec<(Slot, Value)>)>,
    /// Active `INSTANCE` substitutions and operator arguments bound by splitting.
    pub substs: Vec<RoleSubst>,
}

/// A substitution or operator argument active at a split role.
#[derive(Clone, Debug)]
pub enum RoleSubst {
    /// An integer comparison passed to a binary parameter before splitting.
    Comparison {
        /// The enclosing definition that declares the parameter.
        def: DefId,
        /// The parameter's frame slot.
        slot: Slot,
        /// The unmodified standard comparison.
        op: StdOp,
    },
    /// A state or action passed to an operator that splitting entered, as in
    /// `Box(A) == [][A]_v`.
    Argument {
        /// The enclosing definition that declares the parameter.
        def: DefId,
        /// The parameter's frame slot.
        slot: Slot,
        /// The expression passed.
        value: RoleArg,
    },
    /// An operator the instance receives.
    Operator {
        /// The substituted declaration.
        decl: dive_ir::DeclId,
        /// The operator passed.
        op: OpRef,
        /// For a `LAMBDA`, its body with the frame it was written in.
        frame: Option<RoleArg>,
    },
    /// `decl <- value`, evaluated in the frame it was written in, under the
    /// substitutions of the instances around its own.
    Expr {
        /// The substituted declaration.
        decl: dive_ir::DeclId,
        /// The expression.
        value: RoleArg,
        /// How many of the role's substitutions, from the first, are those of
        /// the instances around this one.
        outer: usize,
    },
    /// `decl` bound to a value.
    Value {
        /// The substituted declaration.
        decl: dive_ir::DeclId,
        /// The value.
        value: Value,
    },
}

/// An expression passed to an operator or substituted for a declaration, with
/// the frame it was written in.
#[derive(Clone, Debug)]
pub struct RoleArg {
    /// The expression.
    pub expr: ExprId,
    /// The definition whose frame it is evaluated in.
    pub def: DefId,
    /// That frame's bound slots.
    pub slots: Vec<(Slot, Value)>,
    /// That frame's own arguments of this kind.
    pub args: Vec<(Slot, RoleArg)>,
}

/// A configured constant.
#[derive(Clone, Debug)]
pub enum ConstBinding {
    /// `C = v`.
    Value(Value),
    /// `C <- D`.
    Def(DefId),
}

/// The binder's start-up evaluation of a constant definition it left to
/// the core ([`Handoff::deferred`]).
///
/// ```
/// #[derive(Debug)]
/// struct Never;
/// impl dive_core::compile::StartupEvaluator for Never {
///     fn evaluate(&self, _def: dive_ir::DefId, _searched: Option<dive_value::Value>) -> Option<dive_value::Value> {
///         None
///     }
/// }
/// ```
pub trait StartupEvaluator: std::fmt::Debug {
    /// The definition's start-up value, or `None` when its evaluation fails
    /// or leaves no value: the core then evaluates its body where it is
    /// used. `searched` is the set that the core searched first for an
    /// element that decides, without finding one: the evaluation need not
    /// repeat that.
    fn evaluate(&self, def: DefId, searched: Option<Value>) -> Option<Value>;
}

/// The most transient memory, in bytes, the core's evaluation of one
/// deferred start-up definition may hold; past it, the definition goes to
/// the binder's evaluation ([`Handoff::startup_evaluator`]).
pub const STARTUP_TRANSIENT_BYTES: usize = 256 << 20;

/// The evaluation, in fuel, a large filter gets at start-up before it is left
/// to its uses.
const LARGE_PROBE: u64 = 1 << 16;

/// What `dive-model`'s binder hands to the core.
#[derive(Clone, Debug)]
pub struct Handoff<'a> {
    /// The lowered specification.
    pub ir: &'a Ir,
    /// The value semantics the startup values were built under.
    pub ctx: dive_value::Ctx,
    /// Whether the existing TLA+ action-composition mode is enabled.
    pub action_composition: bool,
    /// The run's `JavaTime` (`dive_eval::Host::java_time`), compiled as a
    /// constant; `None` refuses `JavaTime` by name.
    pub java_time: Option<u32>,
    /// Constants, by `ConstId`.
    pub constants: Vec<Option<ConstBinding>>,
    /// `Op <- D` redirects, resolved to their final target.
    pub redirects: HashMap<DefId, DefId>,
    /// Redirects of Java-overridden operators (`Nat <- NatOverride`).
    pub std_redirects: HashMap<StdOp, DefId>,
    /// Startup values of constant definitions.
    pub precomputed: HashMap<DefId, Value>,
    /// The definitions among `precomputed` whose value is a configuration
    /// override (`Op <- value`): their body is not their value.
    pub overrides: std::collections::HashSet<DefId>,
    /// Pure constant-level definitions the binder did not evaluate at
    /// startup (`dive_model::bind_deferring_constants`): the compiler
    /// evaluates each once, before the roles, and uses its value as a
    /// startup value. One the core cannot evaluate within its startup
    /// bounds goes to [`Self::startup_evaluator`], the binder's evaluation;
    /// one that fails there too keeps its body, which is then evaluated
    /// where it is used, as TLC does after a failed startup evaluation.
    pub deferred: std::collections::BTreeSet<DefId>,
    /// Constant definitions TLC has a start-up value for and nobody computes
    /// here (`dive_model::Model::unevaluated_constants`). An action naming
    /// one, which it can only do through a `LET` definition, tests the value
    /// and does not walk the body.
    pub unevaluated: std::collections::BTreeSet<DefId>,
    /// The binder's evaluation of a deferred definition, for the ones the
    /// core does not evaluate itself. Without one, such a definition keeps
    /// its body.
    pub startup_evaluator: Option<Arc<dyn StartupEvaluator>>,
    /// The run's stop, polled while the compiler evaluates `deferred` and
    /// `assumptions`, which no fuel bounds. Once it refuses, the rest of them
    /// keep their bodies and the plan is compiled without their values: the
    /// caller, whose run is stopped, must not search it. The evaluator of
    /// `startup_evaluator` needs its own control.
    pub startup_control: Option<Arc<dyn crate::eval::WorkControl>>,
    /// Pure `ASSUME`s of the root module (`dive_model::Model::deferred_assumptions`):
    /// the compiler evaluates them in order, after the deferred definitions,
    /// as it evaluates those, stopping at the first that is not `TRUE`, and
    /// lists the ones it finds `TRUE` in [`Plan::startup_assumptions`]. The caller checks the others with the
    /// dive-eval evaluator, which reports a false or failing one as TLC does.
    pub assumptions: Vec<DefId>,
    /// Initial predicates.
    pub init: Vec<Role>,
    /// Next-state actions, split, in TLC's order.
    pub next: Vec<Role>,
    /// `INVARIANT`s.
    pub invariants: Vec<Role>,
    /// `CONSTRAINT`s.
    pub constraints: Vec<Role>,
    /// `ACTION_CONSTRAINT`s, evaluated on a step: unprimed variables read
    /// the parent, primed ones the successor.
    pub action_constraints: Vec<Role>,
    /// Implied initial predicates: the state-level parts of `PROPERTY`s,
    /// checked on the initial states.
    pub implied_inits: Vec<Role>,
    /// Implied actions: the `[A]_v` of `[][A]_v` in `PROPERTY`s, evaluated
    /// on every step as `ACTION_CONSTRAINT`s are.
    pub implied_actions: Vec<Role>,
    /// Whether deadlock is checked.
    pub check_deadlock: bool,
    /// What is known of the constant parts of [`Self::ir`]. Without it, only
    /// the form of an expression shows that it has a value under every reading.
    pub constant_parts: Option<Arc<dyn crate::certain::ConstantParts>>,
    /// `SYMMETRY`: the closure's nonidentity maps, each as its moved
    /// model values `(from, to)` by name; empty without one.
    pub symmetry: Vec<Vec<(String, String)>>,
    /// `VIEW`: states are keyed by its value.
    pub view: Option<Role>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Mode {
    Plain,
    Primed,
}

/// Recursive compilation identity: definition, mode, Init, owner and
/// substitutions ([`Compiler::context`]).
type RecKey = (DefId, Mode, bool, Option<usize>, Option<u32>);

/// A recursive operator's compilation: its identity, which of its
/// parameters, as bits, are lazy operands (`Node::Late`), and whether it is
/// compiled as an action too (`Fun::action`).
type OpKey = (RecKey, u64, bool);

/// What a function must be compiled for. A call inside its own body can show
/// that it needs more than its first caller asked for.
#[derive(Clone, Copy, Debug, Default)]
struct Needs {
    /// Parameters that are lazy operands, as bits.
    late: u64,
    /// It is compiled as an action too (`Fun::action`).
    action: bool,
    /// A call of it reads the successor, though its level does not say so
    /// ([`Compiler::reads_next`]).
    next: bool,
}

/// What a thunk of `Compiler::def_cache` stands for: a zero-arity
/// definition, or a substitution used by name, in a mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Cached {
    // The last substitution's unique id identifies the whole active prefix:
    // entries are immutable, appended fresh, and only truncated/restored.
    // A shared source definition can compile differently in two instances.
    Def(DefId, Mode, Option<u32>),
    Subst(u32, Mode),
}

#[derive(Clone, Copy, Debug)]
enum ArgHow {
    Alias(P),
    Thunk(u32, P),
    ByName,
}

/// The refusal of a named value whose effect would happen again or whose
/// uses could differ.
const SHARED_EFFECT: &str = "a LET-bound definition, an operator argument or an INSTANCE substitution with an effect (Print, PrintT, RandomElement) used in more than one conjunct, which TLC evaluates again in each (M1 core)";

/// The refusal of a [`Compiler::kept_effect`] that may repeat.
const KEPT_EFFECT: &str = "a set that TLC keeps lazy, with an effect (Print, PrintT, TLCSet, TLCGet, RandomElement) that TLC performs once, used other than in a single membership test (--compat=tlc)";

/// The refusal of a value bound outside an `ENABLED` of an initial predicate
/// that would have to be evaluated again in it.
const LEVEL_IN_QUERY: &str = "a LET-bound definition or operator argument that reads TLCGet(\"level\") and has another effect or calls a recursive operator, used in an ENABLED of an initial predicate (M1 core)";

/// What an expression can do ([`Compiler::reaches`]).
#[derive(Clone, Copy, Debug, Default)]
struct Reached {
    /// Read `TLCGet("level")`.
    level: bool,
    /// Have another effect.
    other: bool,
    /// Ask `ENABLED` or a composition query.
    query: bool,
}

/// The outermost `ENABLED` query of an initial predicate being compiled.
#[derive(Clone, Copy)]
struct InitQuery {
    /// The runtime frame it is in.
    frame: u32,
    /// The number of open `LET` scopes around it.
    scopes: usize,
    /// The first slot allocated inside it.
    first_slot: u32,
}

/// The values that splitting bound around a `LET` of a role. Two roles with
/// the same values come from one evaluation of the `LET`.
type Around = Vec<(DefId, Slot, Value)>;

/// The readings so far of the names whose value has an effect.
#[derive(Clone, Default)]
struct Readings {
    /// By binding and slot (`Compiler::named_effect`).
    names: HashMap<(u32, usize), NameReadings>,
    /// The generator expression of the first reading of each thunk, by slot
    /// (`Compiler::effect_thunk_use`).
    thunks: HashMap<u32, u32>,
    /// The entries of `names` and of `thunks` that were read in the value of
    /// another name. That value is compiled once for all its readings, so
    /// these count in each arm (`Compiler::other_arm`).
    nested: (HashSet<(u32, usize)>, HashSet<u32>),
}

/// The readings of a name.
#[derive(Clone, Copy, Default)]
struct NameReadings {
    count: u32,
    /// Whether one evaluates the value again.
    again: bool,
}

/// A name that `Compiler::count_reading` counts.
struct Named {
    key: (u32, usize),
    origin: ThunkOrigin,
    /// The frame, slot and definition of a `LET` name.
    bound: Option<((usize, usize), DefId)>,
}

impl Named {
    /// A declaration that an `INSTANCE` substitutes, bound at `origin`.
    const fn substituted(origin: ThunkOrigin) -> Self {
        Self {
            key: (origin.binding, 0),
            origin,
            bound: None,
        }
    }
}

/// What `Compiler::value_of_name` may change.
struct Probe {
    readings: Readings,
    effect_uses: HashMap<(u32, u32), u32>,
    kept_uses: HashMap<(u32, u32), u32>,
    kept_unread: HashSet<(u32, u32)>,
    query_lets: HashMap<(u32, usize, usize), (u32, P)>,
    /// The slots of each environment, whose `LET` values it may compile.
    envs: Vec<Vec<Sb>>,
}

/// Where a thunk was bound (`Compiler::effect_thunk_use`): the generator
/// expression and the binder epoch at the binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ThunkOrigin {
    /// Tells the bindings apart.
    binding: u32,
    leaf: u32,
    epoch: u32,
    loops: u32,
}

/// The value of a `LET` name (`Compiler::let_body`).
enum LetBody {
    /// A thunk: its slot and body.
    Kept(u32, P),
    /// The expression itself, evaluated where the name is read.
    Evaluated(P),
}

#[derive(Clone, Debug)]
enum Sb {
    Unset,
    Flat(u32),
    /// A value fixed for the whole role: a parameter of a check.
    Value(Handle),
    /// A large named constant supplied as an evaluated split argument.
    SplitConstant(DefId),
    /// An evaluated split filter in its original scalar environment.
    SplitFilter {
        expr: ExprId,
        env: usize,
    },
    Arg {
        expr: ExprId,
        env: usize,
        how: ArgHow,
    },
    LetVal {
        def: DefId,
        env: usize,
        thunk: Option<(u32, P)>,
        /// The body, once found to read the successor being built
        /// (`Compiler::let_by_name`).
        by_name: Option<P>,
        /// The same for the uses in an initial predicate outside an `ENABLED`
        /// query, which reads the state being built differently.
        initial: Option<P>,
        owner: usize,
        origin: ThunkOrigin,
    },
    /// A lazy operand of the function being compiled (`Node::Late`).
    Late {
        slot: u32,
        arg: u32,
    },
    /// The function name inside a recursive function definition.
    RecSelf(u32, Mode),
    /// A slot of the owning frame viewed by a LET-bound recursive function.
    /// The value is captured lazily; caller flat slot numbers never enter the
    /// function's runtime frame.
    Enclosing {
        env: usize,
        slot: usize,
    },
    /// An operator parameter bound to an operator argument: the operator,
    /// resolved in the caller's environment `env`.
    OpArg {
        op: OpRef,
        env: usize,
    },
}

/// A function being compiled from a definition nested in others (a
/// recursive `LET` operator or function): its references to enclosing
/// locals become captures, passed by every call (lambda lifting).
#[derive(Debug)]
struct Lift {
    /// The first environment of the function: lower ones enclose it.
    floor: usize,
    /// The definition's lexical parent environment.
    parent: Option<usize>,
    /// The function.
    fun: u32,
    /// The definition the function compiles.
    def: DefId,
    /// The function is compiled as an action too (`Fun::action`).
    action: bool,
    /// Captures: environment, slot there, capture slot, and whether the
    /// capture is a lazy operand (`Node::Late`).
    caps: Vec<(usize, usize, u32, bool)>,
    /// Parameters that are lazy operands, as bits.
    late: u64,
    /// The body reaches `ENABLED` or is an action, and an enclosing local
    /// can read the successor: such a capture is a lazy operand too.
    late_caps: bool,
    /// Slots of enclosing frames that the function itself has bound: those
    /// of the binders and `LET`s inside an enclosing expression it uses as
    /// an action (`Compiler::g_local`). They are not captures.
    own: Vec<(usize, usize)>,
    /// Recursive calls inside the body, completed with the captures.
    self_calls: Vec<P>,
    /// The mode the body is compiled in. A next-state variant reads every
    /// capture primed, and its callers compute the captures primed.
    mode: Mode,
}

/// One active `INSTANCE` substitution `decl <- value` (`Expr::Subst`), in
/// the dynamic context TLC binds it in (`Expr::SubstRef`).
#[derive(Clone, Debug)]
struct SubstEntry {
    /// Unique among the compiler's substitution entries (`Cached::Subst`).
    id: u32,
    decl: dive_ir::DeclId,
    /// What it binds: equal for entries that bind the same
    /// ([`Compiler::bound`]).
    bound: u32,
    /// The value: an argument, or a constant (`RoleSubst::Value`).
    value: Result<Arg, P>,
    /// The environment outside the substitution.
    env: usize,
    /// How an expression value is passed (as an operator argument is).
    how: ArgHow,
    /// The dynamic context outside the substitution: the stack below its
    /// group.
    depth: usize,
    /// Where it was bound (`Compiler::count_reading`).
    origin: ThunkOrigin,
}

/// What compiling one expression gave so far.
#[derive(Debug, Default)]
struct Operands {
    /// The nodes of its operands.
    parts: Vec<(ExprId, P)>,
    /// The slots of the names it binds, in order.
    slots: Vec<u32>,
}

/// Saved slot bindings: environment, slot, old binding.
type Saved = Vec<(usize, usize, Sb)>;

#[derive(Clone, Debug)]
struct EnvFrame {
    def: DefId,
    slots: Vec<Sb>,
    parent: Option<usize>,
    /// Where the operands of the operator were bound.
    origin: ThunkOrigin,
}

/// Pushes every value operand of `n` (not the bodies of called functions
/// or the generators of `ENABLED` and composition queries).
fn push_operands(n: &Node, out: &mut Vec<P>) {
    match n {
        Node::Const(_)
        | Node::Slot(_)
        | Node::Late { .. }
        | Node::Var(_)
        | Node::Primed(_)
        | Node::Unbounded { .. }
        | Node::Enabled { .. }
        | Node::Composition { .. } => {}
        Node::Lazy { body, .. }
        | Node::Scope { body, .. }
        | Node::Memo { body, .. }
        | Node::SameVars { eq: body, .. }
        | Node::Spec(body)
        | Node::StateOnly(body)
        | Node::Not(body)
        | Node::Neg(body)
        | Node::Powerset(body)
        | Node::BigUnion(body)
        | Node::Domain(body)
        | Node::Select(body, _) => out.push(*body),
        Node::And(xs)
        | Node::Or(xs)
        | Node::SetEnum(xs)
        | Node::Product(xs)
        | Node::Tuple(xs)
        | Node::Std(_, xs)
        | Node::Lib { args: xs, .. }
        | Node::Call { args: xs, .. } => out.extend(xs.iter().copied()),
        Node::Implies(a, b)
        | Node::Equiv(a, b)
        | Node::Eq(a, b)
        | Node::SameState(a, b)
        | Node::Neq(a, b)
        | Node::In(a, b)
        | Node::NotIn(a, b)
        | Node::Subseteq(a, b)
        | Node::Arith(_, a, b)
        | Node::Cmp(_, a, b)
        | Node::Range(a, b)
        | Node::SetBin(_, a, b)
        | Node::FcnSet(a, b)
        | Node::Apply(a, b)
        | Node::InLazy {
            elem: a, set: b, ..
        }
        | Node::DomCheck {
            domain: a, body: b, ..
        } => out.extend([*a, *b]),
        Node::If(a, b, c)
        | Node::Beta {
            chain: a,
            fc: b,
            arg: c,
            ..
        } => out.extend([*a, *b, *c]),
        Node::Case(arms, other) => {
            for &(g, v) in arms {
                out.extend([g, v]);
            }
            out.extend(*other);
        }
        Node::RecSet(fs, _) | Node::Record(fs) => out.extend(fs.iter().map(|&(_, x)| x)),
        Node::Filter { bind, pred, subset } => {
            out.extend([bind.domain, *pred]);
            out.extend(*subset);
        }
        Node::Map { binds, body }
        | Node::FcnCons { binds, body }
        | Node::Quant { binds, body, .. } => {
            out.extend(binds.iter().map(|b| b.domain));
            out.push(*body);
        }
        Node::PrefixFcn { bind, body, .. } => out.extend([bind.domain, *body]),
        Node::Except { base, updates, .. } => {
            out.push(*base);
            for u in updates {
                out.extend(u.path.iter().copied());
                out.push(u.value);
            }
        }
        Node::LibHo(_, args) => out.extend(args.iter().map(|a| match a {
            LibArg::Value(p) => *p,
            LibArg::Op { body, .. } => *body,
        })),
    }
}

#[derive(Clone, Debug, Default)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent read, effect and budget eligibility facts"
)]
struct Info {
    vars: u64,
    primed: u64,
    free: Vec<u32>,
    calls: bool,
    /// Reaches a nested `ENABLED` or composition query: an instance query's
    /// identity-substitution proof does not cover its own cutoff.
    nested_query: bool,
    /// Contains a fold that ran out of fuel: enclosing folds would too.
    heavy: bool,
    /// Reaches an operator with an effect (`Print`, `PrintT`): TLC performs
    /// it on every evaluation, so the node is never folded, memoized,
    /// cached or skipped.
    effect: bool,
    /// Reaches such an operator other than `TLCGet`.
    acts: bool,
    /// Reaches one that draws a random value.
    draws: bool,
    /// Whether TLC's value of a set expression is `Reducible`,
    /// so that TLC builds a filter, function
    /// or set operation over it eagerly.
    red: Red,
    /// Under `--compat=tlc`, whether TLC keeps the set lazy, so that a
    /// membership test asks the parts it is written with: `\cup` with one such
    /// operand (`SetCupValue`), `\cap` of two, `\` and a filter over one, and
    /// a conditional or `UNION {..}` that may give one.
    kept: bool,
    /// Whether TLC may keep the set lazy, in either profile. The value of a
    /// folded constant no longer shows it.
    stays: bool,
    /// Whether TLC keeps the set lazy, where the text shows it: not through a
    /// parameter or a conditional.
    lazy: Option<bool>,
    /// A lazy union can look like an ordinary set after constant folding.
    initial_set: InitialSet,
}

/// Can an initial guard decide whether to build a function from the
/// evaluated domain? Some set expressions lose laziness when materialized.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum InitialSet {
    #[default]
    Ordinary,
    Lazy,
    /// A function whose domain stays lazy, even if the body folds.
    LazyDomain,
    Uncertain,
}

/// Whether TLC's value of a set expression is `Reducible`: a set
/// enumeration or an interval (as `dive-eval`'s `is_reducible` decides). TLC builds `{x \in S : P}`, `[x \in S |-> e]` and
/// `S \cup T` eagerly over reducible operands and keeps them lazy
/// otherwise.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Red {
    /// Always reducible.
    Yes,
    /// Never reducible.
    No,
    /// Not known statically.
    #[default]
    Maybe,
}

/// The most nodes of a constant [`Compiler::holds_lazy_set`] looks at.
const LAZY_SCAN: usize = 4096;

/// Whether Core applies the built-in `op` when it is passed as an
/// operator argument and applied to values: the set, equality,
/// membership, Boolean and `DOMAIN`/`SUBSET`/`UNION` operators. TLC
/// applies these exactly as the operator written in place, including the
/// short-circuit evaluation of `/\`, `\/` and `=>`. The state, temporal
/// and action operators (`'`, `UNCHANGED`, `ENABLED`, `\cdot`, `[]`, ...)
/// stay refused, and `\X` cannot be passed (`DIVE-S0032`).
const fn builtin_value_arg(op: BuiltinOp) -> bool {
    use BuiltinOp as B;
    matches!(
        op,
        B::Eq
            | B::Neq
            | B::In
            | B::NotIn
            | B::Subseteq
            | B::Cup
            | B::Cap
            | B::SetMinus
            | B::PowerSet
            | B::BigUnion
            | B::Domain
            | B::Not
            | B::And
            | B::Or
            | B::Implies
            | B::Equiv
    )
}

/// The arity of a built-in [`builtin_value_arg`] admits.
const fn builtin_arity(op: BuiltinOp) -> Option<usize> {
    use BuiltinOp as B;
    match op {
        B::PowerSet | B::BigUnion | B::Domain | B::Not => Some(1),
        B::Eq
        | B::Neq
        | B::In
        | B::NotIn
        | B::Subseteq
        | B::Cup
        | B::Cap
        | B::SetMinus
        | B::And
        | B::Or
        | B::Implies
        | B::Equiv => Some(2),
        _ => None,
    }
}

fn union(a: &mut Vec<u32>, b: &[u32]) {
    if b.is_empty() {
        return;
    }
    a.extend_from_slice(b);
    a.sort_unstable();
    a.dedup();
}

fn minus(a: &mut Vec<u32>, b: &[u32]) {
    a.retain(|x| !b.contains(x));
}

/// Declares the model values that the reduction permutes, before anything is
/// evaluated on the store. TLC's comparisons keep TLC's reduction, which
/// tests nothing.
fn declare_permuted(h: &Handoff<'_>, store: &Store) -> Result<(), Error> {
    if h.symmetry.is_empty() || store.semantics().tlc_comparisons {
        return Ok(());
    }
    let mut ids = std::collections::HashSet::new();
    for (from, to) in h.symmetry.iter().flatten() {
        ids.insert(store.strings().intern(from)?);
        ids.insert(store.strings().intern(to)?);
    }
    store.set_permuted(ids);
    Ok(())
}

/// The plan's `SYMMETRY`: the maps over the store's string ids, and under
/// TLC's order TLC's canonicalization.
fn symmetry(h: &Handoff<'_>, m: &Machine) -> Result<Option<crate::symmetry::Symmetry>, Error> {
    if h.symmetry.is_empty() {
        return Ok(None);
    }
    let strings = m.heap.store().strings();
    let mut maps = Vec::with_capacity(h.symmetry.len());
    for perm in &h.symmetry {
        let mut pairs = Vec::with_capacity(perm.len());
        for (a, b) in perm {
            pairs.push((strings.intern(a)?, strings.intern(b)?));
        }
        maps.push(pairs);
    }
    let sym = crate::symmetry::Symmetry::new(maps);
    // TLC's order (`--compat=tlc`): TLC's comparison, in TLC's variable
    // order, as `TLCStateMut` canonicalizes.
    Ok(Some(if h.ctx.order == dive_value::ValueOrder::Tlc {
        sym.tlc(h.ir.tlc_var_order().iter().map(|v| v.index()).collect())
    } else {
        sym
    }))
}

/// A source-bound optional atom wrapper. The role and subscript share one scope.
#[derive(Clone, Copy, Debug)]
pub enum BoundTest {
    /// Ordinary predicate evaluation.
    Predicate,
    /// Successor existence, optionally requiring a subscript change.
    Enabled(Option<ExprId>),
    /// Check subscript change before evaluating the action.
    Nonstuttering(ExprId),
}

/// Compiles one optional source-bound atom using existing evaluation/generation.
///
/// The plan uses the same value nodes as safety checking. Callers separately
/// check its effects, compiled constants and actual input handles, and run it
/// on a machine with [`crate::Machine::set_refuse_unrecorded_warnings`], so a
/// reference warning that Core does not record declines instead.
///
/// ```no_run
/// # fn example(h: &dive_core::Handoff<'_>, store: std::sync::Arc<dive_core::Store>) -> Result<(), dive_core::Error> {
/// let plan = dive_core::compile::compile_bound_test(
///     h, store, dive_core::Opts::default(), dive_core::compile::BoundTest::Enabled(None))?;
/// # let _ = plan;
/// # Ok(()) }
/// ```
///
/// # Errors
/// The existing compiler refusal or an unproved wrapper/update shape.
pub fn compile_bound_test(
    h: &Handoff<'_>,
    store: Arc<Store>,
    opts: Opts,
    test: BoundTest,
) -> Result<Plan, Error> {
    compile_bound_test_with_guard(h, store, opts, test).map(|(plan, _)| plan)
}

/// Compiles a bound test, optionally returning the entry point of a
/// source-only necessary guard for a nonstuttering action. The entry point
/// belongs to the returned plan. A caller may use a successful false result
/// only with the ordinary native-plan admission, the check's own fresh frame
/// and preset values, and materialized physical source and target rows.
/// Use an unobserved machine in the same store, leave three node visits
/// for the full test's subscript, and keep ordinary edge evaluation if
/// the guard raises an error, records a warning or produces output.
///
/// ```no_run
/// # fn example(h: &dive_core::Handoff<'_>, store: std::sync::Arc<dive_core::Store>, subscript: dive_ir::ExprId) -> Result<(), dive_core::Error> {
/// let (plan, guard) = dive_core::compile::compile_bound_test_with_guard(
///     h, store, dive_core::Opts::default(), dive_core::compile::BoundTest::Nonstuttering(subscript))?;
/// # let _ = (plan, guard);
/// # Ok(()) }
/// ```
///
/// # Errors
/// The same role, wrapper and expression refusals as [`compile_bound_test`].
pub fn compile_bound_test_with_guard(
    h: &Handoff<'_>,
    store: Arc<Store>,
    opts: Opts,
    test: BoundTest,
) -> Result<(Plan, Option<P>), Error> {
    compile_atom_guards(h, store, opts, test, false).map(|(plan, guards)| (plan, guards.source))
}

/// Exact necessary action prefixes retained by optional native atom checks.
#[derive(Default)]
pub struct BoundGuards {
    /// Complete source-ordered action test for small materialized successor rows.
    pub batch: Option<ActionBatch>,
    /// An ENABLED query over the original generator's leading source-only
    /// items, and their read mask. Only a quiet false proves the full query false.
    pub enabled_prefix: Option<(P, u64)>,
    /// The nonstuttering subscript is a direct tuple of materialized
    /// variables in a fresh frame under canonical comparison.
    pub direct_stutter: bool,
    /// An unrestricted source-guard prefix followed by disjoint, exhaustive
    /// destination writes. Reuse also requires a matching producer, full
    /// coverage, materialized rows and the indicated EXCEPT diagnostic checks.
    pub closed_enabled: Option<ClosedEnabled>,
    /// Sufficient source variables for a quiet state truth on materialized
    /// inputs in this exact bound plan. Independent of the retained graph.
    pub state_reads: Option<u64>,
    /// Sufficient source variables for a quiet source-prefix truth.
    pub guard_reads: Option<u64>,
    /// Prefix using only the source.
    pub source: Option<P>,
    /// Necessary prefix and the index of its only primed variable. A quiet
    /// false result applies only under the original bound scope, source and
    /// that variable's exact value.
    pub unchanged: Option<(P, usize)>,
}

/// Diagnostic and subscript certificate for an individually bound generator.
#[derive(Clone, Copy)]
pub struct ClosedEnabled {
    /// None for plain ENABLED, otherwise the canonical direct variable mask.
    pub subscript: Option<u64>,
    /// The assignment expressions contain no EXCEPT that can warn.
    pub quiet_suffix: bool,
    /// Source guards have no warning-capable EXCEPT, including nested searches.
    pub quiet_guards: bool,
    /// Every prefix guard uses the same sequential source-only value operations
    /// in generator and Boolean forms. A covered zero-emission row then also
    /// refutes the Boolean action on all targets, subject to the same diagnostic
    /// and original-binding checks and an independently validated subscript.
    pub boolean_guard_prefix: bool,
}

/// Compile source and single-destination-variable prefixes for a bound atom.
///
/// Both prefixes require the admission, row, fuel and quiet-result checks of
/// [`compile_bound_test_with_guard`]. A quiet false destination prefix on
/// (source, source) applies to an actual target only when its named variable
/// has the same value within the same bound plan and owning store.
///
/// ```no_run
/// # fn example(h: &dive_core::Handoff<'_>, store: std::sync::Arc<dive_core::Store>, subscript: dive_ir::ExprId) -> Result<(), dive_core::Error> {
/// let (plan, guards) = dive_core::compile::compile_bound_test_with_guards(
///     h, store, dive_core::Opts::default(),
///     dive_core::compile::BoundTest::Nonstuttering(subscript),
/// )?;
/// if let Some((prefix, _variable)) = guards.unchanged {
///     assert!((prefix as usize) < plan.code.nodes.len());
/// }
/// # Ok(()) }
/// ```
///
/// # Errors
/// The same binding and compilation errors as the ordinary bound test.
pub fn compile_bound_test_with_guards(
    h: &Handoff<'_>,
    store: Arc<Store>,
    opts: Opts,
    test: BoundTest,
) -> Result<(Plan, BoundGuards), Error> {
    compile_atom_guards(h, store, opts, test, true)
}

fn compile_atom_guards(
    h: &Handoff<'_>,
    store: Arc<Store>,
    opts: Opts,
    test: BoundTest,
    with_target_guard: bool,
) -> Result<(Plan, BoundGuards), Error> {
    if h.implied_actions.len() != 1
        || !h.init.is_empty()
        || !h.next.is_empty()
        || !h.invariants.is_empty()
        || !h.constraints.is_empty()
        || !h.action_constraints.is_empty()
        || !h.implied_inits.is_empty()
        || h.view.is_some()
    {
        return Err(Error::unsupported("one bound optional atom is required"));
    }
    let opts = Opts {
        memo: false,
        step_memo: false,
        primed_memo: false,
        fold: false,
        ..opts
    };
    compile_inner(
        h,
        store,
        opts,
        CompileMode {
            test: Some(test),
            with_target_guard,
            ..CompileMode::default()
        },
    )
}

/// Compiles the handoff into a plan.
///
/// # Errors
/// [`crate::ErrorKind::Unsupported`] naming the first construct Core does
/// not implement.
pub fn compile(h: &Handoff<'_>, store: Arc<Store>, opts: Opts) -> Result<Plan, Error> {
    compile_inner(h, store, opts, CompileMode::default()).map(|(plan, _)| plan)
}

/// [`compile`] with a binder lookup for large, anonymous split arguments.
/// For the exact value supplied, `origin` must return its own pure filter
/// expression and defining frame in this handoff's IR, or `None`. The
/// expression must have no captures or dynamic bindings. The lookup must
/// never enumerate the argument or compare it by value.
///
/// ```
/// # use dive_core::{compile::{Handoff, compile_with_split_filters}, Store, Opts};
/// # fn run(h: &Handoff<'_>, store: std::sync::Arc<Store>, opts: Opts) {
/// // A binder without filter metadata can decline every lookup.
/// let result = compile_with_split_filters(h, store, opts, |_| None);
/// # }
/// ```
///
/// # Errors
///
/// As [`compile`], retaining its refusal for a large set without a binding.
pub fn compile_with_split_filters(
    h: &Handoff<'_>,
    store: Arc<Store>,
    opts: Opts,
    origin: impl Fn(&Value) -> Option<(DefId, ExprId)>,
) -> Result<Plan, Error> {
    compile_with_split_filter_parameters(h, store, opts, |v| {
        origin(v).map(|(def, expr)| (def, expr, Vec::new()))
    })
}

/// As [`compile_with_split_filters`], allowing the defining top-level
/// frame's evaluated scalar parameters in declaration order. Supply the
/// original expression and its complete parameters from the same binder.
///
/// ```
/// # use dive_core::{compile::{Handoff, compile_with_split_filter_parameters}, Store, Opts};
/// # fn run(h: &Handoff<'_>, store: std::sync::Arc<Store>, opts: Opts) {
/// let result = compile_with_split_filter_parameters(h, store, opts, |_| None);
/// # }
/// ```
///
/// # Errors
///
/// As [`compile_with_split_filters`], including an unsupported capture.
pub fn compile_with_split_filter_parameters(
    h: &Handoff<'_>,
    store: Arc<Store>,
    opts: Opts,
    origin: impl Fn(&Value) -> Option<(DefId, ExprId, Vec<Value>)>,
) -> Result<Plan, Error> {
    compile_inner(
        h,
        store,
        opts,
        CompileMode {
            filter: Some(&origin),
            ..CompileMode::default()
        },
    )
    .map(|(plan, _)| plan)
}

type FilterOrigin<'a> = dyn Fn(&Value) -> Option<(DefId, ExprId, Vec<Value>)> + 'a;

#[derive(Clone, Copy, Default)]
struct CompileMode<'a> {
    test: Option<BoundTest>,
    mapped: bool,
    with_target_guard: bool,
    filter: Option<&'a FilterOrigin<'a>>,
}

/// Compiles actual value/generator instruction maps for an explicitly observed run.
/// Ordinary compilation retains its allocation-free disabled mapping route.
///
/// # Errors
/// The existing compiler refusal or a bounded source-map capacity refusal.
pub fn compile_debug(h: &Handoff<'_>, store: Arc<Store>, opts: Opts) -> Result<Plan, Error> {
    if h.ir
        .files()
        .iter()
        .map(|file| file.source.len())
        .sum::<usize>()
        > 16 << 20
    {
        return Err(Error::unsupported("compiled debugger source capacity"));
    }
    compile_inner(
        h,
        store,
        opts,
        CompileMode {
            mapped: true,
            ..CompileMode::default()
        },
    )
    .map(|(plan, _)| plan)
}

/// Whether a definition of `ir` names an operator that draws a random value.
fn draws(ir: &dive_ir::Ir) -> bool {
    let random = |op: &OpRef| match op {
        OpRef::Std(op) => crate::stdlib::random_op(*op),
        OpRef::Def(d) => ir.def(*d).std.is_some_and(crate::stdlib::random_op),
        _ => false,
    };
    ir.defs()
        .iter()
        .filter(|d| d.std.is_none() && d.effects.intersects(dive_ir::Effects::ACTS))
        .any(|d| {
            let mut exprs = vec![d.body];
            while let Some(e) = exprs.pop() {
                let expr = ir.expr(e);
                if expr.op_refs().into_iter().any(random) {
                    return true;
                }
                exprs.extend(expr.children());
            }
            false
        })
}

#[allow(
    clippy::too_many_lines,
    reason = "ordered role compilation and optional source map finalization"
)]
#[allow(
    clippy::needless_pass_by_value,
    reason = "each attempt takes its own handle on the store"
)]
fn compile_inner(
    h: &Handoff<'_>,
    store: Arc<Store>,
    opts: Opts,
    mode: CompileMode<'_>,
) -> Result<(Plan, BoundGuards), Error> {
    // Non-recursive definitions are expanded in place. Where the
    // configuration's `<-` closes a cycle (`Op <- B`, `B` using `Op`), the
    // expansion reports it, and compiles again with that definition recursive.
    let cycle = Cycle::default();
    let mut marked: Option<dive_ir::Ir> = None;
    loop {
        let local = Handoff {
            ir: marked.as_ref().unwrap_or(h.ir),
            ..h.clone()
        };
        let result = compile_once(&local, &store, opts, mode, &cycle);
        let Some(d) = cycle.take() else {
            return result;
        };
        marked.get_or_insert_with(|| h.ir.clone()).set_recursive(d);
    }
}

#[allow(
    clippy::too_many_lines,
    reason = "ordered role compilation and optional source map finalization"
)]
fn compile_once(
    h: &Handoff<'_>,
    store: &Arc<Store>,
    opts: Opts,
    mode: CompileMode<'_>,
    cycle: &Cycle,
) -> Result<(Plan, BoundGuards), Error> {
    let CompileMode {
        test,
        mapped,
        with_target_guard,
        filter,
    } = mode;
    let nvars = h.ir.vars().len();
    if nvars > 64 {
        return Err(Error::unsupported("more than 64 state variables (M0 core)"));
    }
    declare_permuted(h, store)?;
    let mut c = Compiler {
        h,
        filter,
        effects: crate::plan::Effects::default(),
        ir: h.ir,
        redirected: !h.redirects.is_empty()
            || h.constants
                .iter()
                .any(|c| matches!(c, Some(ConstBinding::Def(_)))),
        expanding: Vec::new(),
        cycle: Cycle::clone(cycle),
        code: Code {
            source_map: mapped.then(|| crate::debug::SourceMap {
                files: h.ir.files().to_vec(),
                variables: h
                    .ir
                    .vars()
                    .iter()
                    .map(|id| h.ir.decl(*id).name.clone())
                    .collect(),
                ..crate::debug::SourceMap::default()
            }),
            certain: crate::certain::Table::new(h.constant_parts.clone()),
            ..Code::default()
        },
        levels: (!store.semantics().tlc_comparisons).then(Vec::new),
        debug_current: None,
        debug_bytes: 0,
        info: Vec::new(),
        envs: Vec::new(),
        m: Machine::new(Arc::clone(store), nvars, opts, Memo::default()),
        consts: HashMap::new(),
        pre: HashMap::new(),
        settled: HashMap::new(),
        settle_fuel: 0,
        shared_fold_fuel: 0,
        fallback: HashMap::new(),
        large: HashMap::new(),
        startup_assumptions: Vec::new(),
        startup_assumption_false: None,
        startup_searched: None,
        searched: None,
        next_slot: 0,
        reset_stack: Vec::new(),
        at_stack: Vec::new(),
        init_mode: false,
        held: false,
        init_query: None,
        query_values: HashMap::new(),
        startup_effects: None,
        exit_read: None,
        funs: HashMap::new(),
        recfuns: HashMap::new(),
        primed_funs: std::collections::HashSet::new(),
        next_funs: std::collections::HashSet::new(),
        late_actions: std::collections::HashSet::new(),
        steps: 0,
        assigning: std::collections::HashSet::new(),
        open_funs: std::collections::HashSet::new(),
        reentered_funs: std::collections::HashSet::new(),
        needs: HashMap::new(),
        fun_reads: HashMap::new(),
        recursive_action_predicate: false,
        instance_query_calls: false,
        late_calls: false,
        rec_values: std::collections::HashSet::new(),
        composition: composition::State::Absent,
        frame: 0,
        frames: 0,
        lazies: Vec::new(),
        compositions: Vec::new(),
        def_slots: std::collections::HashSet::new(),
        query_lets: HashMap::new(),
        lifts: Vec::new(),
        substs: Vec::new(),
        contexts: contexts::Contexts::default(),
        fun_caps: HashMap::new(),
        def_cache: HashMap::new(),
        step: false,
        subst_ids: 0,
        readings: Readings::default(),
        bindings: std::cell::Cell::new(0),
        in_value: 0,
        draws: draws(h.ir),
        split_lets: HashMap::new(),
        split_uses: HashMap::new(),
        thunk_origins: HashMap::new(),
        effect_uses: HashMap::new(),
        kept_uses: HashMap::new(),
        kept_unread: std::collections::HashSet::new(),
        level_keys: std::collections::HashSet::new(),
        leaf: 0,
        epoch: 0,
        loops: 0,
        twin: 0,
        opts,
        stats: CompileStats::default(),
        site_names: Vec::new(),
        role_name: String::new(),
        bound_guards: BoundGuards::default(),
        with_target_guard,
        bound_preset: test.map(|_| Vec::new()),
        fixed_slots: false,
    };
    c.m.set_work_control(h.startup_control.clone());
    c.startup_values();
    // The folds below are bounded by their fuel.
    c.m.set_work_control(None);
    // The initial predicates are conjoined, as TLC's (and the reference
    // engine's `init_states`): one action.
    let init = if h.init.is_empty() {
        Vec::new()
    } else {
        vec![c.init_action(&h.init)?]
    };
    let next = c.next_actions(&h.next)?;
    let mut invariants = Vec::new();
    for r in &h.invariants {
        invariants.push(c.check(r)?);
    }
    let view = h.view.as_ref().map(|r| c.view(r)).transpose()?;
    let mut constraints = Vec::new();
    for r in &h.constraints {
        constraints.push(c.check(r)?);
    }
    let mut action_constraints = Vec::new();
    for r in &h.action_constraints {
        action_constraints.push(c.step_check(r)?);
    }
    let mut implied_inits = Vec::new();
    for r in &h.implied_inits {
        implied_inits.push(c.check(r)?);
    }
    let mut implied_actions = Vec::new();
    for r in &h.implied_actions {
        implied_actions.push(if let Some(test) = test {
            c.bound_test(r, test)?
        } else {
            c.step_check(r)?
        });
    }
    // Check the complete compiled plan: Info::effect deliberately does not
    // follow Node::Call bodies, whereas every compiled effect sets effects.any.
    // Conservatively refuse mixed-effect plans and unknown call targets rather
    // than changing witness-dependent effects or inventing a purity analysis.
    if c.recursive_action_predicate
        && (c.effects.any
            || c.code.nodes.iter().any(|node| {
                matches!(node, Node::Call { fun, .. } if c.code.funs.get(*fun as usize).is_none())
            }))
    {
        return Err(Error::unsupported(
            "recursive Boolean action predicates in a compiled plan with effects or unproved calls",
        ));
    }
    if !c.kept_unread.is_empty() {
        return Err(Error::unsupported(KEPT_EFFECT));
    }
    if c.late_calls && c.effects.any {
        return Err(Error::unsupported(
            "a recursive definition reading a value or operator argument with calls in a plan with effects (M1 core)",
        ));
    }
    // An instance ENABLED query may read compiled calls only when no call
    // body can reach an effect or a nested query, proved conservatively over
    // the whole plan once every function body is compiled.
    if c.instance_query_calls
        && (c.effects.any
            || c.code.nodes.iter().any(|node| {
                matches!(node, Node::Call { fun, .. } if c.code.funs.get(*fun as usize).is_none())
            })
            || c.code.funs.iter().any(|fun| {
                c.info
                    .get(fun.body as usize)
                    .is_none_or(|info| info.effect || info.nested_query)
            }))
    {
        return Err(Error::unsupported(
            "ENABLED in an INSTANCE with effects or recursive/nested calls (M1 core)",
        ));
    }
    c.reset_composition_thunks();
    c.stats.nodes = c.code.nodes.len();
    c.stats.gnodes = c.code.gnodes.len();
    let vars =
        h.ir.vars()
            .iter()
            .map(|&d| h.ir.decl(d).name.clone())
            .collect();
    if c.m.heap.poisoned() {
        return Err(Error::internal("a stale handle was read while compiling"));
    }
    let symmetry = symmetry(h, &c.m)?;
    if let Some(map) = &mut c.code.source_map {
        for check in invariants
            .iter()
            .chain(&implied_inits)
            .chain(&implied_actions)
        {
            map.obligations.extend(
                check
                    .conjuncts
                    .iter()
                    .map(|part| (part.p, check.name.clone())),
            );
        }
    }
    if opts.memo && !mapped && !c.effects.any {
        crate::label_guard::lower(&mut c.code, &next);
    }
    // A call can hide an effect, but only when the plan has one.
    if !c.effects.any {
        c.code.effects.clear();
    }
    c.settle_acts();
    let mut plan = Plan {
        code: c.code,
        vars,
        init,
        next,
        invariants,
        constraints,
        action_constraints,
        implied_inits,
        implied_actions,
        check_deadlock: h.check_deadlock,
        symmetry,
        effects: c.effects,
        view,
        stats: c.stats,
        bound_preset: c.bound_preset.unwrap_or_default(),
        startup_assumptions: c.startup_assumptions,
        startup_assumption_false: c.startup_assumption_false,
        startup_searched: c.startup_searched,
    };
    if mapped {
        let executable = crate::debug::reachable(&plan);
        if let Some(map) = &mut plan.code.source_map {
            map.executable = executable;
        }
    }
    Ok((plan, c.bound_guards))
}

/// How deep a definition may expand inside itself before it is taken to be a
/// cycle that a substitution closed.
const MAX_NESTED_EXPANSIONS: usize = 32;

/// Where an expansion reports the definition that closes such a cycle.
type Cycle = std::rc::Rc<std::cell::Cell<Option<DefId>>>;

/// How the start-up evaluation of a constant definition ended.
enum Startup {
    Value(Handle),
    /// Not evaluated: a large filter ([`crate::kept`]).
    Large,
    Failed,
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "independent compile modes and whole-plan proof obligations"
)]
struct Compiler<'a> {
    h: &'a Handoff<'a>,
    filter: Option<&'a FilterOrigin<'a>>,
    /// The effects compiled nodes reach (`Info::effect`).
    effects: crate::plan::Effects,
    ir: &'a Ir,
    /// Whether the configuration's `<-` replaces anything.
    redirected: bool,
    /// The frames whose bodies are being expanded, when `redirected`.
    expanding: Vec<usize>,
    /// A definition found to expand inside itself (see `compile_inner`).
    cycle: Cycle,
    code: Code,
    /// The expressions being compiled, for [`Code::certain`]; none under
    /// `--compat=tlc`.
    levels: Option<Vec<Operands>>,
    debug_current: Option<usize>,
    debug_bytes: usize,
    info: Vec<Info>,
    envs: Vec<EnvFrame>,
    m: Machine,
    consts: HashMap<usize, Handle>,
    pre: HashMap<DefId, Handle>,
    /// Closed zero-arity definitions whose fold ran out of fuel, evaluated
    /// once at their first use (`Self::settle`): the value, or `None` when
    /// the evaluation failed and the body is evaluated where it is used.
    settled: HashMap<DefId, Option<Handle>>,
    /// Loop iterations spent by [`Self::settle`], against [`SETTLE_BUDGET`].
    settle_fuel: u64,
    /// Fold budget already accounted for by reusing split action bodies.
    shared_fold_fuel: u64,
    /// Start-up values of deferred definitions the binder's evaluation
    /// supplied ([`Handoff::startup_evaluator`]), used as `h.precomputed`.
    fallback: HashMap<DefId, Value>,
    /// The large filters left to their uses ([`crate::kept`]).
    large: HashMap<DefId, Arc<crate::kept::Kept>>,
    /// The pure `ASSUME`s the compiler found `TRUE` ([`Handoff::assumptions`]).
    startup_assumptions: Vec<DefId>,
    /// The first pure `ASSUME` the compiler found `FALSE`, if it stopped there.
    startup_assumption_false: Option<DefId>,
    /// [`Plan::startup_searched`].
    startup_searched: Option<(DefId, Value)>,
    /// The set that the last start-up evaluation searched first, in vain.
    searched: Option<Value>,
    next_slot: u32,
    reset_stack: Vec<Vec<u32>>,
    at_stack: Vec<u32>,
    init_mode: bool,
    /// In an `ENABLED` query that finds the action a value holds (D-088).
    held: bool,
    /// The outermost `ENABLED` query of an initial predicate whose action is
    /// being compiled.
    init_query: Option<InitQuery>,
    /// The arguments and `LET` values, by environment and slot, that query
    /// took its own copy of ([`Self::query_value`]).
    query_values: HashMap<(usize, usize), (u32, P)>,
    /// [`Self::effects_after_startup`], from the first `ENABLED` query of an
    /// initial predicate on.
    startup_effects: Option<Vec<dive_ir::Effects>>,
    /// The `"duration"` literal of the `TLCGet` that the `TLCSet("exit",
    /// ...)` being compiled compares (`exit_condition_read`): the one
    /// `TLCGet("duration")` read whose value can only choose when to stop.
    exit_read: Option<ExprId>,
    /// Recursive operators use the same context identity as function definitions.
    funs: HashMap<OpKey, u32>,
    /// Recursive function definitions `f[x \in S] == e` compiled as
    /// functions of their argument.
    recfuns: HashMap<RecKey, u32>,
    /// The functions compiled as a next-state variant (`Mode::Primed`): the
    /// whole body, and every capture, is read in the next state, so a call
    /// of one reads primed variables.
    primed_funs: std::collections::HashSet<u32>,
    /// The functions a call of which reads primed variables: the next-state
    /// variants, the plain variants of action-level definitions (SANY's
    /// level, the maximum over a recursive section, known before the body
    /// is compiled), and plain variants whose compiled body reads primed
    /// variables. A call of one is never passed as a thunk.
    next_funs: std::collections::HashSet<u32>,
    /// The lazy operands compiled functions use as actions: the function, and
    /// the operand's index among a call's arguments.
    late_actions: std::collections::HashSet<(u32, u32)>,
    /// The steps compiled ([`Compiler::step`]).
    steps: u32,
    /// The completed functions whose action can assign a variable
    /// (`Compiler::assigns`).
    assigning: std::collections::HashSet<u32>,
    /// The functions whose body is being compiled.
    open_funs: std::collections::HashSet<u32>,
    /// The open functions called from inside their own compilation, before
    /// their body's reads were known.
    reentered_funs: std::collections::HashSet<u32>,
    /// The functions compiled for less than a call in their own body needs,
    /// which are compiled again ([`Self::fun`]).
    needs: HashMap<u32, Needs>,
    /// The unprimed variables a call of a completed function reads through
    /// its body ([`Self::fun_summary`]), beyond those its arguments read.
    /// A function without an entry is assumed to read every variable.
    fun_reads: HashMap<u32, u64>,
    /// Whether an applied recursive function became a Boolean action guard.
    recursive_action_predicate: bool,
    /// Whether an `ENABLED` query in an instance reads a compiled call
    /// (`Node::Call`), whose body facts `Info` does not follow.
    instance_query_calls: bool,
    /// A capture or an operator argument that a recursive function reads
    /// calls a compiled function or runs a query that can have an effect. It
    /// is evaluated early or more than once, so the plan must have none.
    late_calls: bool,
    /// The `Node::FcnCons` nodes of recursive functions used as values.
    rec_values: std::collections::HashSet<P>,
    /// The uses of each thunk, by frame and slot, that [`Compiler::kept_effect`]
    /// found an effect in.
    kept_uses: HashMap<(u32, u32), u32>,
    /// Those of them no membership test has read yet
    /// ([`Compiler::kept_read`]).
    kept_unread: std::collections::HashSet<(u32, u32)>,
    /// The literal of each `TLCGet("level")`.
    level_keys: std::collections::HashSet<P>,
    /// Whether source-changing composition is present or being compiled.
    composition: composition::State,
    /// The runtime frame being compiled: a role's frame, a compiled
    /// function body or a start-up evaluation. Slots index this frame only.
    frame: u32,
    /// Frames numbered so far.
    frames: u32,
    /// Every pushed thunk, with its frame (`Node::Lazy`).
    lazies: Vec<(u32, P)>,
    /// Every compiled composition site, with its frame.
    compositions: Vec<(u32, composition::Site)>,
    /// The thunk slots of `def_cache`.
    def_slots: std::collections::HashSet<u32>,
    /// The thunks of the `LET` values that the `ENABLED` query being compiled
    /// in an initial predicate evaluates for itself, by frame, environment and
    /// slot ([`Compiler::let_value`]).
    query_lets: HashMap<(u32, usize, usize), (u32, P)>,
    /// The nested functions being compiled, innermost last.
    lifts: Vec<Lift>,
    /// The active `INSTANCE` substitutions, innermost last.
    substs: Vec<SubstEntry>,
    /// Which of them bind the same.
    contexts: contexts::Contexts,
    /// Each lifted function's captures: environment, slot there, and whether
    /// it is a lazy operand. The environment encloses every call: it is one
    /// of the definition's own, or one that an operator argument bound there
    /// was written in, and the function is compiled for that binding alone.
    fun_caps: HashMap<u32, Vec<(usize, usize, bool)>>,
    /// Zero-arity top-level definitions of state level, and in a step
    /// predicate any zero-arity definition or substitution used by name,
    /// cached once per frame activation: their thunk slot and body.
    def_cache: HashMap<Cached, (u32, P)>,
    /// Whether the role being compiled is a step predicate (an implied
    /// action or an action constraint), evaluated on a complete pair: its
    /// primed variables, like its unprimed ones, are fixed while it is
    /// evaluated.
    step: bool,
    /// The next `SubstEntry::id`.
    subst_ids: u32,
    /// The readings of the names with an effect.
    readings: Readings,
    /// The bindings so far (`Compiler::origin`).
    bindings: std::cell::Cell<u32>,
    /// Nonzero while the value of a `LET` name is compiled.
    in_value: u32,
    /// Whether a definition draws a random value (`Compiler::may_act`).
    draws: bool,
    /// The `LET` values, by environment and slot, that
    /// `Compiler::bind_role_lets` bound: every action split from the `LET`
    /// has its own.
    split_lets: HashMap<(usize, usize), Around>,
    /// The environment of the first action that uses each of them whose
    /// value has an effect.
    split_uses: HashMap<DefId, Vec<(Around, usize)>>,
    /// Where each thunk, by frame and slot, was bound.
    thunk_origins: HashMap<(u32, u32), ThunkOrigin>,
    /// The counted uses of each thunk, by frame and slot, whose body has
    /// an effect and which a generator bound (`Compiler::effect_thunk_use`).
    effect_uses: HashMap<(u32, u32), u32>,
    /// The generator expression being compiled (`Compiler::g`).
    leaf: u32,
    /// Bumped at each generator that can yield several successors to the
    /// conjuncts after it (`Compiler::branch`).
    epoch: u32,
    /// The bound-variable scopes (`Compiler::binds`) being compiled.
    loops: u32,
    /// Nonzero while a conjunct or quantifier body that `Compiler::g` has
    /// just compiled is compiled again as a predicate: its uses were
    /// already counted.
    twin: u32,
    opts: Opts,
    stats: CompileStats,
    site_names: Vec<String>,
    role_name: String,
    /// `Some` while compiling one bound optional atom: the frame slots its
    /// role binds, with their values, which the caller installs.
    bound_preset: Option<Vec<(u32, Handle)>>,
    /// Whether a role's parameters are bound as constants (`Sb::Value`).
    fixed_slots: bool,
    bound_guards: BoundGuards,
    with_target_guard: bool,
}

/// What the configuration says about names, for [`dive_ir::certain::form`].
struct Configured<'c, 'a>(&'c Compiler<'a>);

impl dive_ir::certain::Names for Configured<'_, '_> {
    fn redirect(&self, def: DefId) -> DefId {
        self.0.redirect(def)
    }

    fn is_value(&self, def: DefId) -> bool {
        self.0.h.overrides.contains(&def)
    }

    fn replaces(&self, op: StdOp) -> bool {
        self.0.h.std_redirects.contains_key(&op)
    }

    fn exact(&self) -> bool {
        self.0.m.heap.int_mode() == crate::int::IntMode::Big
    }
}

impl Compiler<'_> {
    fn debug_context(&mut self, expression: ExprId, env: usize) -> Result<Option<usize>, Error> {
        let Some(map) = &self.code.source_map else {
            return Ok(None);
        };
        if map.locations.len() >= 65_536 {
            return Err(Error::unsupported(
                "compiled debugger instruction context capacity",
            ));
        }
        let frame = self
            .envs
            .get(env)
            .ok_or_else(|| Error::internal("debugger compile environment"))?;
        let definition = self.ir.def(frame.def);
        let context_bytes = self
            .substs
            .iter()
            .try_fold(definition.name.len() + 128, |bytes, entry| {
                bytes.checked_add(self.ir.decl(entry.decl).name.len() + 96)
            })
            .ok_or_else(|| Error::unsupported("compiled debugger substitution capacity"))?;
        let bytes = definition
            .frame
            .iter()
            .try_fold(context_bytes, |bytes, slot| {
                bytes.checked_add(slot.name.len() + 64)
            })
            .and_then(|bytes| self.debug_bytes.checked_add(bytes))
            .filter(|bytes| *bytes <= 8 << 20)
            .ok_or_else(|| Error::unsupported("compiled debugger source/local byte capacity"))?;
        self.debug_bytes = bytes;
        let locals = definition
            .frame
            .iter()
            .zip(&frame.slots)
            .map(|(name, slot)| {
                let binding = match slot {
                    Sb::Flat(slot)
                    | Sb::Arg {
                        how: ArgHow::Thunk(slot, _),
                        ..
                    }
                    | Sb::LetVal {
                        thunk: Some((slot, _)),
                        ..
                    } => crate::debug::Binding::Slot(*slot),
                    Sb::Arg {
                        how: ArgHow::Alias(node),
                        ..
                    } => crate::debug::Binding::Alias(*node),
                    _ => crate::debug::Binding::Unavailable,
                };
                crate::debug::Local {
                    name: name.name.clone(),
                    binding,
                }
            })
            .collect();
        let location = crate::debug::Location {
            origin: self.ir.node(expression).origin,
            definition: definition.name.clone(),
            definition_id: frame.def.index(),
            environment_id: env,
            locals,
            caller: self.debug_current,
            substitutions: self
                .substs
                .iter()
                .map(|entry| crate::debug::Substitution {
                    declaration: self.ir.decl(entry.decl).name.clone(),
                    actual: match &entry.value {
                        Ok(Arg::Expr { expr, .. }) => Some(self.ir.node(*expr).origin),
                        _ => None,
                    },
                    identity: entry.id,
                })
                .collect(),
        };
        let Some(map) = &mut self.code.source_map else {
            return Ok(None);
        };
        let index = map.locations.len();
        map.locations.push(location);
        Ok(Some(index))
    }

    /// Starts a new runtime frame, returning the enclosing one.
    fn new_frame(&mut self) -> u32 {
        self.frames += 1;
        std::mem::replace(&mut self.frame, self.frames)
    }

    fn alloc(&mut self) -> u32 {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }

    /// The definition the configuration's `<-` puts where `e` names a
    /// constant or an operator without arguments. TLC's lookup gives that
    /// definition itself, not its start-up value, so an action walks its
    /// body and counts each disjunct (#2271).
    pub(super) fn replacement(&self, e: ExprId) -> Option<DefId> {
        let to = match self.ir.node(e).expr {
            Expr::Const(c) => match self.h.constants.get(c.index())?.as_ref()? {
                ConstBinding::Def(d) => self.redirect(*d),
                ConstBinding::Value(_) => return None,
            },
            Expr::Def(d) => Some(self.redirect(d)).filter(|&to| to != d)?,
            _ => return None,
        };
        let def = self.ir.def(to);
        (!self.h.overrides.contains(&to)
            && def.std.is_none()
            && !def.recursive
            && def.params.is_empty()
            && def.scope == DefScope::TopLevel
            && !matches!(self.ir.node(def.body).expr, Expr::RecFcn { .. }))
        .then_some(to)
    }

    fn redirect(&self, d: DefId) -> DefId {
        let mut d = d;
        for _ in 0..64 {
            match self.h.redirects.get(&d) {
                Some(&t) if t != d => d = t,
                _ => break,
            }
        }
        d
    }

    fn convert(&mut self, v: &Value) -> Result<Handle, Error> {
        crate::convert::from_value(&mut self.m.heap, v, self.h.ctx)
    }

    /// Whether `d` has a startup value: the binder's, or one the compiler
    /// evaluated ([`Self::startup_values`]).
    fn has_startup_value(&self, d: DefId) -> bool {
        self.h.precomputed.contains_key(&d)
            || self.pre.contains_key(&d)
            || self.fallback.contains_key(&d)
    }

    fn precomputed(&mut self, d: DefId) -> Result<Option<Handle>, Error> {
        if let Some(&h) = self.pre.get(&d) {
            return Ok(Some(h));
        }
        let v = match self.h.precomputed.get(&d) {
            Some(v) => v.clone(),
            None => match self.fallback.get(&d) {
                Some(v) => v.clone(),
                None => return Ok(None),
            },
        };
        // TLC's startup value of a constant definition may be lazy (a
        // filter or function over `Nat`, a recursive function): the core
        // then compiles the definition's body, which has the same value. So
        // does it for one too large to enumerate here.
        if !self.h.overrides.contains(&d) && crate::convert::exceeds_enumeration(&v, self.h.ctx) {
            return Ok(None);
        }
        let h = match self.convert(&v) {
            Ok(h) => h,
            Err(e)
                if e.kind() == crate::ErrorKind::Unsupported && !self.h.overrides.contains(&d) =>
            {
                return Ok(None);
            }
            Err(e) => return Err(e),
        };
        self.pre.insert(d, h);
        Ok(Some(h))
    }

    fn new_env(&mut self, def: DefId, parent: Option<usize>) -> usize {
        let n = self.ir.def(def).frame.len();
        let origin = self.origin();
        self.envs.push(EnvFrame {
            def,
            origin,
            slots: vec![Sb::Unset; n],
            parent,
        });
        self.envs.len() - 1
    }

    /// The environment of the enclosing activation of `def`, from `env`
    /// outwards.
    fn find_env(&self, env: usize, def: DefId) -> Option<usize> {
        let mut e = Some(env);
        while let Some(i) = e {
            if self.envs[i].def == def {
                return Some(i);
            }
            e = self.envs[i].parent;
        }
        None
    }

    fn lexical_parent(&self, d: DefId, env: usize) -> Result<Option<usize>, Error> {
        match self.ir.def(d).scope {
            DefScope::TopLevel => Ok(None),
            DefScope::Local { parent } | DefScope::Inline { parent } => self
                .find_env(env, parent)
                .map(Some)
                .ok_or_else(|| Error::unsupported("a LET operator used outside its LET (M0 core)")),
            DefScope::LetValue { .. } => Err(Error::internal("a LET value used as an operator")),
        }
    }

    // ------------------------------------------------------------------
    // Nodes, read sets and folding
    // ------------------------------------------------------------------

    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "one arm per node kind"
    )]
    fn info_of(&self, n: &Node) -> Info {
        let mut i = Info::default();
        let mut add = |p: P, i: &mut Info| {
            if let Some(c) = self.info.get(p as usize) {
                i.vars |= c.vars;
                i.primed |= c.primed;
                i.calls |= c.calls;
                i.nested_query |= c.nested_query;
                i.heavy |= c.heavy;
                i.effect |= c.effect;
                i.acts |= c.acts;
                i.draws |= c.draws;
                union(&mut i.free, &c.free);
            }
        };
        let binders =
            |binds: &[Bind], body: &[P], i: &mut Info, add: &mut dyn FnMut(P, &mut Info)| {
                let mut inner = Info::default();
                for &b in body {
                    add(b, &mut inner);
                }
                let bound: Vec<u32> = binds.iter().flat_map(|b| b.slots.iter().copied()).collect();
                minus(&mut inner.free, &bound);
                i.vars |= inner.vars;
                i.primed |= inner.primed;
                i.calls |= inner.calls;
                i.nested_query |= inner.nested_query;
                i.heavy |= inner.heavy;
                i.effect |= inner.effect;
                i.acts |= inner.acts;
                i.draws |= inner.draws;
                union(&mut i.free, &inner.free);
                for b in binds {
                    add(b.domain, i);
                }
            };
        match n {
            Node::Const(_) | Node::Unbounded { .. } => {}
            Node::Slot(s) => i.free.push(*s),
            // The operand reads what its caller gave it.
            Node::Late { slot, .. } => {
                i.free.push(*slot);
                i.vars = u64::MAX;
                i.primed = u64::MAX;
            }
            Node::Lazy { body, .. }
            | Node::Scope { body, .. }
            | Node::Memo { body, .. }
            | Node::SameVars { eq: body, .. }
            | Node::Spec(body)
            | Node::StateOnly(body) => {
                add(*body, &mut i);
            }
            Node::InLazy { elem, set, .. } => {
                add(*elem, &mut i);
                add(*set, &mut i);
            }
            Node::Beta { chain, arg, .. } => {
                add(*chain, &mut i);
                add(*arg, &mut i);
            }
            Node::DomCheck {
                slot,
                binds,
                domain,
                body,
            } => {
                add(*domain, &mut i);
                add(*body, &mut i);
                minus(&mut i.free, &[*slot]);
                for bind in binds {
                    minus(&mut i.free, &bind.slots);
                }
            }
            Node::Var(v) => i.vars |= 1u64 << v,
            Node::Primed(v) => i.primed |= 1u64 << v,
            Node::Not(a)
            | Node::Neg(a)
            | Node::Powerset(a)
            | Node::BigUnion(a)
            | Node::Domain(a)
            | Node::Select(a, _) => {
                add(*a, &mut i);
            }
            Node::And(xs)
            | Node::Or(xs)
            | Node::SetEnum(xs)
            | Node::Product(xs)
            | Node::Tuple(xs)
            | Node::Std(_, xs) => {
                for &x in xs {
                    add(x, &mut i);
                }
            }
            Node::Lib { op, args: xs, .. } => {
                for &x in xs {
                    add(x, &mut i);
                }
                i.effect |= crate::stdlib::effectful(*op);
                i.acts |= crate::stdlib::effectful(*op) && op.acts();
                i.draws |= crate::stdlib::random_op(*op);
            }
            Node::Implies(a, b)
            | Node::Equiv(a, b)
            | Node::Eq(a, b)
            | Node::SameState(a, b)
            | Node::Neq(a, b)
            | Node::In(a, b)
            | Node::NotIn(a, b)
            | Node::Subseteq(a, b)
            | Node::Arith(_, a, b)
            | Node::Cmp(_, a, b)
            | Node::Range(a, b)
            | Node::SetBin(_, a, b)
            | Node::FcnSet(a, b)
            | Node::Apply(a, b) => {
                add(*a, &mut i);
                add(*b, &mut i);
            }
            Node::If(a, b, c) => {
                add(*a, &mut i);
                add(*b, &mut i);
                add(*c, &mut i);
            }
            Node::Case(arms, other) => {
                for &(g, v) in arms {
                    add(g, &mut i);
                    add(v, &mut i);
                }
                if let Some(o) = other {
                    add(*o, &mut i);
                }
            }
            Node::RecSet(fs, _) | Node::Record(fs) => {
                for &(_, x) in fs {
                    add(x, &mut i);
                }
            }
            Node::Filter { bind, pred, .. } => {
                binders(std::slice::from_ref(bind), &[*pred], &mut i, &mut add);
            }
            Node::Map { binds, body }
            | Node::FcnCons { binds, body }
            | Node::Quant { binds, body, .. } => {
                binders(binds, &[*body], &mut i, &mut add);
            }
            Node::PrefixFcn {
                bind,
                function,
                body,
            } => {
                binders(std::slice::from_ref(bind), &[*body], &mut i, &mut add);
                minus(&mut i.free, &[*function]);
            }
            Node::Except { base, updates, .. } => {
                add(*base, &mut i);
                for u in updates {
                    for &p in &u.path {
                        add(p, &mut i);
                    }
                    let mut inner = Info::default();
                    add(u.value, &mut inner);
                    minus(&mut inner.free, &[u.at]);
                    i.vars |= inner.vars;
                    i.primed |= inner.primed;
                    i.calls |= inner.calls;
                    i.nested_query |= inner.nested_query;
                    i.heavy |= inner.heavy;
                    i.effect |= inner.effect;
                    i.acts |= inner.acts;
                    i.draws |= inner.draws;
                    union(&mut i.free, &inner.free);
                }
            }
            Node::LibHo(_, args) => {
                for a in args {
                    match a {
                        LibArg::Value(p) => add(*p, &mut i),
                        LibArg::Op { params, body } => {
                            let mut inner = Info::default();
                            add(*body, &mut inner);
                            minus(&mut inner.free, params);
                            i.vars |= inner.vars;
                            i.primed |= inner.primed;
                            i.calls |= inner.calls;
                            i.nested_query |= inner.nested_query;
                            i.heavy |= inner.heavy;
                            i.effect |= inner.effect;
                            i.acts |= inner.acts;
                            i.draws |= inner.draws;
                            union(&mut i.free, &inner.free);
                        }
                    }
                }
            }
            Node::Call { fun, args } => {
                for &a in args {
                    add(a, &mut i);
                }
                i.calls = true;
                // A completed function's body reads only its own frame (the
                // arguments and captures passed here) and the variables of
                // its summary. An open one's reads are not known yet.
                match self.fun_reads.get(fun) {
                    Some(&vars) if !self.open_funs.contains(fun) => i.vars |= vars,
                    _ => i.vars = u64::MAX,
                }
                if self.next_funs.contains(fun) {
                    i.primed = u64::MAX;
                }
            }
            // The action's reads are not tracked variable by variable: it
            // reads every variable, so it is never folded or skipped.
            Node::Enabled { free, initial, .. } => {
                union(&mut i.free, free);
                i.calls = true;
                i.nested_query = true;
                i.vars = u64::MAX;
                // An initial predicate's query reads the state being built.
                if *initial {
                    i.primed = u64::MAX;
                }
            }
            Node::Composition { free, .. } => {
                union(&mut i.free, free);
                i.calls = true;
                i.nested_query = true;
                i.vars = u64::MAX;
                i.primed = u64::MAX;
            }
        }
        i.red = self.red_of(n);
        i.stays = self.stays_of(n, i.red);
        i.lazy = self.lazy_of(n, i.red, i.stays);
        i.kept = self.tlc() && i.stays;
        if self.init_mode {
            i.initial_set = self.initial_set(n);
        }
        i
    }

    fn initial_set(&self, n: &Node) -> InitialSet {
        use InitialSet::{Lazy, Ordinary, Uncertain};
        let form = |p: P| self.info[p as usize].initial_set;
        let lazy = |p| form(p) == Lazy || self.red(p) == Red::No;
        let selected = |p| if lazy(p) { Lazy } else { form(p) };
        match n {
            Node::Spec(p)
            | Node::Lazy { body: p, .. }
            | Node::Scope { body: p, .. }
            | Node::Memo { body: p, .. } => form(*p),
            Node::SetBin(SetOp::Cup, a, b) if lazy(*a) || lazy(*b) => Lazy,
            Node::SetBin(SetOp::Minus, a, _) => form(*a),
            Node::SetBin(SetOp::Cap, a, b) if lazy(*a) && lazy(*b) => Lazy,
            Node::SetBin(SetOp::Cap, a, b)
                if self.red(*a) == Red::Yes || self.red(*b) == Red::Yes =>
            {
                Ordinary
            }
            Node::SetBin(_, a, b) if form(*a) != Ordinary || form(*b) != Ordinary => Uncertain,
            Node::Filter { bind, .. } => selected(bind.domain),
            Node::FcnCons { binds, .. } if binds.len() == 1 && lazy(binds[0].domain) => {
                InitialSet::LazyDomain
            }
            Node::Domain(f) if form(*f) == InitialSet::LazyDomain => Lazy,
            Node::Record(fields) if fields.iter().all(|&(_, p)| lazy(p)) => Lazy,
            Node::Tuple(items) if items.iter().copied().all(lazy) => Lazy,
            Node::Select(value, _) | Node::Apply(value, _) => match form(*value) {
                Lazy => Lazy,
                _ => Uncertain,
            },
            Node::If(c, a, b) => {
                if let Some(Node::Const(h)) = self.code.nodes.get(*c as usize)
                    && let Some(test) = h.as_bool()
                {
                    selected(if test { *a } else { *b })
                } else if lazy(*a) && lazy(*b) {
                    Lazy
                } else if form(*a) != Ordinary || form(*b) != Ordinary {
                    Uncertain
                } else {
                    Ordinary
                }
            }
            Node::Case(arms, other) => {
                for &(guard, value) in arms {
                    match self.code.nodes.get(guard as usize) {
                        Some(Node::Const(h)) if *h == Handle::TRUE => return selected(value),
                        Some(Node::Const(h)) if *h == Handle::FALSE => {}
                        _ => break,
                    }
                }
                let mut choices = arms.iter().map(|&(_, p)| p).chain(other.iter().copied());
                if choices.clone().all(lazy) {
                    Lazy
                } else if choices.any(|p| form(p) != Ordinary) {
                    Uncertain
                } else {
                    Ordinary
                }
            }
            _ => Ordinary,
        }
    }

    fn red(&self, p: P) -> Red {
        self.info.get(p as usize).map_or(Red::Maybe, |i| i.red)
    }

    /// TLC's reducibility of a node's value (`Info::red`).
    fn red_of(&self, n: &Node) -> Red {
        match n {
            Node::Const(h) => {
                if !h.is_compound() {
                    return Red::Yes;
                }
                match self.m.heap.view(*h).kind {
                    Kind::Union
                        if self.m.heap.view(*h).lo == crate::convert::BOUND_RECORD_UNION =>
                    {
                        Red::No
                    }
                    Kind::Product
                    | Kind::FcnSet
                    | Kind::RecSet
                    | Kind::Subset
                    | Kind::Nat
                    | Kind::Int
                    | Kind::Minus
                    | Kind::SeqSet => Red::No,
                    _ => Red::Yes,
                }
            }
            Node::SetEnum(..) | Node::Range(..) | Node::Map { .. } => Red::Yes,
            Node::Product(_)
            | Node::FcnSet(..)
            | Node::RecSet(_, _)
            | Node::Powerset(_)
            | Node::Std(StdFn::Seq, _) => Red::No,
            Node::Filter { bind, .. } => match self.red(bind.domain) {
                Red::Yes => Red::Yes,
                Red::No => Red::No,
                Red::Maybe => Red::Maybe,
            },
            // `S \ T` is reducible as `S` is; `S \cup T` and `S \cap T` are
            // reducible when both are, and lazy when neither is.
            Node::SetBin(SetOp::Minus, a, _) => self.red(*a),
            Node::SetBin(_, a, b) => match (self.red(*a), self.red(*b)) {
                (Red::Yes, Red::Yes) => Red::Yes,
                (Red::No, Red::No) => Red::No,
                _ => Red::Maybe,
            },
            Node::Spec(b)
            | Node::Lazy { body: b, .. }
            | Node::Scope { body: b, .. }
            | Node::Memo { body: b, .. } => self.red(*b),
            _ => Red::Maybe,
        }
    }

    /// The rewrite of `{E \in SUBSET T : \A e \in E : Q}` as `SUBSET F`,
    /// `F = {e \in T : Q}`, when its side conditions hold: one plain
    /// bound `E` over `SUBSET T` (or its folded constant), a predicate that
    /// is exactly a single-variable `\A` over `E` itself, and a body `Q`
    /// that does not read `E`, reads no primed variable, makes no call
    /// (recursive operator, `ENABLED`, composition) and has no effect.
    /// Then `Q` is a function of `e` alone during the filter, so
    /// `\A e \in E : Q` holds exactly when `E \subseteq F`. Returns the
    /// node of `F`, which enumeration uses in place of the filter
    /// (`Node::Filter::subset`).
    fn subset_rewrite(&mut self, bind: &Bind, pred: P) -> Result<Option<P>, Error> {
        let [outer] = *bind.slots else {
            return Ok(None);
        };
        if bind.tuple {
            return Ok(None);
        }
        let base = match self.code.nodes.get(bind.domain as usize) {
            Some(Node::Powerset(t)) => *t,
            Some(Node::Const(h)) if h.is_compound() => {
                let v = self.m.heap.view(*h);
                match (v.kind, v.data) {
                    (Kind::Subset, &[t]) => self.push(Node::Const(t))?,
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        let Some(Node::Quant {
            kind: Quant::Forall,
            binds,
            body,
        }) = self.code.nodes.get(pred as usize)
        else {
            return Ok(None);
        };
        let [inner] = binds.as_ref() else {
            return Ok(None);
        };
        if inner.tuple
            || inner.slots.len() != 1
            || !matches!(
                self.code.nodes.get(inner.domain as usize),
                Some(Node::Slot(s)) if *s == outer
            )
        {
            return Ok(None);
        }
        let (inner, body) = (inner.clone(), *body);
        let Some(info) = self.info.get(body as usize) else {
            return Ok(None);
        };
        if info.free.contains(&outer) || info.primed != 0 || info.calls || info.effect {
            return Ok(None);
        }
        let set = self.push(Node::Filter {
            bind: Bind {
                slots: inner.slots,
                tuple: false,
                domain: base,
                eligible: None,
            },
            pred: body,
            subset: None,
        })?;
        Ok(Some(set))
    }

    /// Recognize the leading action guard in `\E S \in SUBSET T :
    /// /\ \A e \in S : e.f = receiver /\ ...`. Keeping the original body
    /// preserves its witness multiplicity. An earlier effect or assignment
    /// must never be skipped by admitting fewer subsets.
    fn eligible_subset(&mut self, binds: &mut [Bind], body: P) -> Result<(), Error> {
        let [bind] = binds else { return Ok(()) };
        let Some(Node::And(items)) = self.code.nodes.get(body as usize) else {
            return Ok(());
        };
        let Some(&pred) = items.first() else {
            return Ok(());
        };
        let Some(Node::Quant { body: equality, .. }) = self.code.nodes.get(pred as usize) else {
            return Ok(());
        };
        let Some(Node::Eq(left, right)) = self.code.nodes.get(*equality as usize) else {
            return Ok(());
        };
        let projection = |mut value: P| {
            while let Some(Node::Select(base, _)) = self.code.nodes.get(value as usize) {
                value = *base;
            }
            matches!(
                self.code.nodes.get(value as usize),
                Some(Node::Var(_) | Node::Slot(_) | Node::Const(_))
            )
        };
        let info = &self.info[bind.domain as usize];
        if info.effect
            || info.calls
            || info.primed != 0
            || !projection(*left)
            || !projection(*right)
        {
            return Ok(());
        }
        bind.eligible = self.subset_rewrite(bind, pred)?;
        Ok(())
    }

    /// Pushes a filter, function constructor or set operation, wrapped in
    /// `Node::Spec` when TLC would build it lazily: the core builds it
    /// eagerly, so an evaluation error inside it may be one TLC never
    /// raises.
    fn push_lazy(&mut self, n: Node) -> Result<P, Error> {
        let eager = match &n {
            Node::Filter { bind, .. } => self.red(bind.domain) == Red::Yes,
            Node::FcnCons { binds, .. } => binds.iter().all(|b| self.red(b.domain) == Red::Yes),
            Node::SetBin(SetOp::Minus, a, _) => self.red(*a) == Red::Yes,
            // TLC's `\cap` tests the elements of a reducible operand at once.
            Node::SetBin(SetOp::Cap, a, b)
                if (self.red(*a) == Red::Yes || self.red(*b) == Red::Yes)
                    && (self.kept(*a) || self.kept(*b)) =>
            {
                true
            }
            Node::SetBin(_, a, b) => self.red(*a) == Red::Yes && self.red(*b) == Red::Yes,
            _ => true,
        };
        let p = self.push(n)?;
        if eager {
            Ok(p)
        } else {
            self.stats.speculative += 1;
            self.push(Node::Spec(p))
        }
    }

    fn tlc(&self) -> bool {
        self.m.heap.store().semantics().tlc_comparisons
    }

    fn kept(&self, p: P) -> bool {
        self.info.get(p as usize).is_some_and(|i| i.kept)
    }

    /// Whether TLC keeps the set `n` lazy (`Info::lazy`).
    fn lazy_of(&self, n: &Node, red: Red, stays: bool) -> Option<bool> {
        let lazy = |p: P| self.info.get(p as usize).and_then(|i| i.lazy);
        match (red, n) {
            (Red::No, _) => Some(true),
            (Red::Yes, _) => Some(false),
            (_, Node::Const(_)) => Some(stays),
            (
                _,
                Node::Spec(b)
                | Node::Lazy { body: b, .. }
                | Node::Scope { body: b, .. }
                | Node::Memo { body: b, .. },
            ) => lazy(*b),
            (_, &Node::SetBin(SetOp::Minus, a, _)) => lazy(a),
            (_, Node::Filter { bind, .. }) => lazy(bind.domain),
            (_, &Node::SetBin(op, a, b)) => match (op, lazy(a), lazy(b)) {
                (SetOp::Cup, Some(true), _) | (SetOp::Cup, _, Some(true)) => Some(true),
                (SetOp::Cap, Some(false), _) | (SetOp::Cap, _, Some(false)) => Some(false),
                (_, Some(a), Some(b)) => Some(if op == SetOp::Cup { a || b } else { a && b }),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether TLC keeps the set `n` lazy (`Info::stays`).
    fn stays_of(&self, n: &Node, red: Red) -> bool {
        let stays = |p: P| self.info.get(p as usize).is_some_and(|i| i.stays);
        red == Red::No
            || match n {
                Node::Spec(b)
                | Node::Lazy { body: b, .. }
                | Node::Scope { body: b, .. }
                | Node::Memo { body: b, .. } => stays(*b),
                Node::SetBin(SetOp::Cup, a, b) | Node::If(_, a, b) => stays(*a) || stays(*b),
                Node::SetBin(SetOp::Cap, a, b) => stays(*a) && stays(*b),
                Node::SetBin(SetOp::Minus, a, _) => stays(*a),
                Node::Filter { bind, .. } => stays(bind.domain),
                Node::Case(arms, other) => {
                    arms.iter().any(|&(_, p)| stays(p)) || other.is_some_and(stays)
                }
                Node::BigUnion(a) => match self.code.nodes.get(*a as usize) {
                    Some(Node::SetEnum(sets)) => sets.iter().any(|&p| stays(p)),
                    _ => false,
                },
                _ => false,
            }
    }

    /// Whether the closed set `p` that TLC keeps lazy has an empty part
    /// that its value would not show.
    fn hides_empty(&self, p: P) -> bool {
        let p = self.unspec(p);
        match self.code.nodes.get(p as usize) {
            Some(&Node::Const(h)) => self.red(p) == Red::No && self.void(h),
            Some(&Node::SetBin(SetOp::Cup, a, b)) => self.hides_empty(a) || self.hides_empty(b),
            Some(Node::BigUnion(_)) => self.union_hides(p),
            _ => self.kept(p),
        }
    }

    /// Whether folding `p` to `h` would lose a membership error of TLC's:
    /// `0 \in ({1} \X {}) \cup {}` fails, and `0 \in {}` is FALSE.
    fn fold_hides(&self, p: P, h: Handle) -> bool {
        // `UNION {..}` reads the sets as they are written.
        if let Some(Node::SetEnum(sets)) = self.code.nodes.get(p as usize) {
            return self.tlc() && sets.iter().any(|&s| self.hides_empty(s));
        }
        !matches!(self.code.nodes.get(p as usize), Some(Node::Const(_)))
            && self.kept(p)
            && (self.empty_set(h)
                || match self.code.nodes.get(self.unspec(p) as usize) {
                    Some(&Node::SetBin(SetOp::Cup, a, b)) => {
                        self.hides_empty(a) || self.hides_empty(b)
                    }
                    Some(Node::BigUnion(_)) => self.union_hides(self.unspec(p)),
                    _ => false,
                })
    }

    fn union_hides(&self, p: P) -> bool {
        let Some(&Node::BigUnion(a)) = self.code.nodes.get(p as usize) else {
            return false;
        };
        match self.code.nodes.get(a as usize) {
            Some(Node::SetEnum(sets)) => sets.iter().any(|&s| self.hides_empty(s)),
            _ => false,
        }
    }

    /// Whether the set `h` is empty, from its parts.
    fn void(&self, h: Handle) -> bool {
        if !h.is_compound() {
            return false;
        }
        let v = self.m.heap.view(h);
        match v.kind {
            Kind::Set => v.data.is_empty(),
            Kind::Interval => v.data[0].as_int().is_some_and(|hi| hi < v.lo),
            Kind::Product => v.data.iter().any(|&s| self.void(s)),
            Kind::RecSet => v.data[v.data.len() / 2..].iter().any(|&s| self.void(s)),
            Kind::FcnSet => self.void(v.data[1]) && !self.void(v.data[0]),
            _ => false,
        }
    }

    fn empty_set(&self, h: Handle) -> bool {
        self.m.heap.kind(h) == Some(Kind::Set) && self.m.heap.view(h).data.is_empty()
    }

    /// Whether an effect stands in a part of `body` that TLC evaluates once,
    /// with the definition or argument whose value it is, and the core again at
    /// each membership test, as TLC keeps `body` as a lazy set
    /// (`Machine::member_built`). The condition of a filter is evaluated at
    /// each test in TLC too, and a set that is not kept lazy is evaluated once
    /// in both. The source of `body` has an effect: a call may reach it.
    fn kept_effect(&self, body: P) -> bool {
        if !self.lazy_set(body) {
            return false;
        }
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![body];
        while let Some(p) = todo.pop() {
            if !seen.insert(p) {
                continue;
            }
            let Some(node) = self.code.nodes.get(p as usize) else {
                continue;
            };
            // Evaluated as a whole, and asked for their own parts.
            let (mut whole, mut parts) = (Vec::new(), Vec::new());
            match node {
                Node::Lazy { .. } if !self.code.lazy_sets.contains(&p) => {}
                _ if !self.code.lazy_sets.contains(&p) => whole.push(p),
                Node::Lazy { body, .. }
                | Node::Spec(body)
                | Node::Scope { body, .. }
                | Node::Memo { body, .. } => parts.push(*body),
                Node::SetBin(_, a, b) => parts.extend([*a, *b]),
                Node::Filter { bind, .. } => parts.push(bind.domain),
                Node::FcnSet(domain, range) if self.lazy_range(*range) => {
                    whole.push(*domain);
                    parts.push(*range);
                }
                Node::If(condition, a, b) => {
                    whole.push(*condition);
                    parts.extend([*a, *b]);
                }
                Node::Case(arms, other) => {
                    whole.extend(arms.iter().map(|&(guard, _)| guard));
                    parts.extend(arms.iter().map(|&(_, value)| value).chain(*other));
                }
                Node::BigUnion(sets) => match self.code.nodes.get(*sets as usize) {
                    Some(Node::SetEnum(sets)) => parts.extend(sets.iter().copied()),
                    _ => whole.push(p),
                },
                _ => whole.push(p),
            }
            if whole.into_iter().any(|p| self.acts(p)) {
                return true;
            }
            todo.extend(parts);
        }
        false
    }

    /// Whether evaluating `p` may do or read what another evaluation of it
    /// changes. `TLCGet("level")` is one value in a state.
    fn acts(&self, p: P) -> bool {
        let info = &self.info[p as usize];
        let node = self.code.nodes.get(p as usize);
        if info.calls {
            return true;
        }
        if !info.effect {
            return false;
        }
        let mut operands = Vec::new();
        match node {
            Some(Node::Lib { op, args, .. }) if crate::stdlib::effectful(*op) => {
                return *op != StdOp::TlcTLCGet
                    || !args.iter().all(|key| self.level_keys.contains(key));
            }
            Some(node) => push_operands(node, &mut operands),
            None => return true,
        }
        let mut acting = operands
            .into_iter()
            .filter(|&p| self.info[p as usize].effect)
            .peekable();
        acting.peek().is_none() || acting.any(|p| self.acts(p))
    }

    /// Refuses an effect in a lazy set among the operands `sets`, written as
    /// `sources`, of an operator that tests several elements: the core
    /// evaluates its parts at each (`Machine::member_kept`), and TLC once.
    fn kept_tests(&self, sources: &[ExprId], sets: &[P]) -> Result<(), Error> {
        let impure = |e: &ExprId| {
            let effects = self.ir.node(*e).effects;
            effects.intersects(dive_ir::Effects::IMPURE)
        };
        if self.tlc() && sources.iter().any(impure) && sets.iter().any(|&set| self.kept_effect(set))
        {
            return Err(Error::unsupported(KEPT_EFFECT));
        }
        Ok(())
    }

    /// Notes that a membership test reads the thunks `set` stands for. It
    /// evaluates the parts of a lazy set once (`Machine::member_built`), so
    /// a thunk no other use reads performs its effects as often as in TLC.
    fn kept_read(&mut self, mut set: P) {
        loop {
            match self.code.nodes.get(set as usize) {
                Some(&Node::Lazy { slot, body }) => {
                    self.kept_unread.remove(&(self.frame, slot));
                    set = body;
                }
                Some(Node::Spec(body) | Node::Scope { body, .. }) => set = *body,
                _ => return,
            }
        }
    }

    /// `body`, the value of a thunk, with a slot of its own for each filter or
    /// set image that the core evaluates on every element when it asks a set
    /// TLC keeps lazy (`Machine::built`), as in
    /// `LET s == Nat \ {k \in 1..9 : P}`. The thunk of such a set is never
    /// forced, so each membership test would evaluate the part again. The slots are added to `reset`: they are emptied
    /// with the slot of the thunk.
    fn keep_filters(&mut self, body: P, reset: &mut Vec<u32>) -> Result<P, Error> {
        if !self.lazy_set(body) {
            return Ok(body);
        }
        self.keep_in(body, reset, &mut Vec::new(), &mut HashMap::new())
    }

    /// [`Self::keep_filters`] of a part of the set. `scoped` holds the slots
    /// that a scope inside the set empties at each test, and `done` the parts
    /// replaced so far.
    fn keep_in(
        &mut self,
        p: P,
        reset: &mut Vec<u32>,
        scoped: &mut Vec<u32>,
        done: &mut HashMap<P, P>,
    ) -> Result<P, Error> {
        if let Some(&kept) = done.get(&p) {
            return Ok(kept);
        }
        let Some(node) = self.code.nodes.get(p as usize).cloned() else {
            return Ok(p);
        };
        let kept = match node {
            Node::Filter { bind, pred, subset } => {
                let lazy = if self.tlc() {
                    self.kept(p)
                } else {
                    self.code.lazy_filters.contains(&p)
                };
                if lazy {
                    let domain = self.keep_in(bind.domain, reset, scoped, done)?;
                    if domain == bind.domain {
                        p
                    } else {
                        let bind = Bind { domain, ..bind };
                        self.push(Node::Filter { bind, pred, subset })?
                    }
                } else if self.info[p as usize].effect {
                    p
                } else {
                    let slot = self.alloc();
                    reset.push(slot);
                    self.push(Node::Lazy { slot, body: p })?
                }
            }
            Node::Map { .. } if !self.info[p as usize].effect => {
                let slot = self.alloc();
                reset.push(slot);
                self.push(Node::Lazy { slot, body: p })?
            }
            Node::Spec(b) => {
                let kept = self.keep_in(b, reset, scoped, done)?;
                match self.code.nodes.get(kept as usize) {
                    _ if kept == b => p,
                    Some(&Node::Lazy { slot, body }) if body == b => {
                        self.push(Node::Lazy { slot, body: p })?
                    }
                    _ => self.push(Node::Spec(kept))?,
                }
            }
            Node::SetBin(op, a, b) => {
                let left = self.keep_in(a, reset, scoped, done)?;
                let right = self.keep_in(b, reset, scoped, done)?;
                if (left, right) == (a, b) {
                    p
                } else {
                    self.push(Node::SetBin(op, left, right))?
                }
            }
            Node::FcnSet(d, r) => {
                let range = self.keep_in(r, reset, scoped, done)?;
                if range == r {
                    p
                } else {
                    self.push(Node::FcnSet(d, range))?
                }
            }
            Node::If(c, a, b) => {
                let left = self.keep_in(a, reset, scoped, done)?;
                let right = self.keep_in(b, reset, scoped, done)?;
                if (left, right) == (a, b) {
                    p
                } else {
                    self.push(Node::If(c, left, right))?
                }
            }
            Node::Scope { reset: own, body } => {
                let outer = scoped.len();
                scoped.extend(own.iter().copied());
                let kept = self.keep_in(body, reset, scoped, done);
                scoped.truncate(outer);
                let kept = kept?;
                if kept == body {
                    p
                } else {
                    self.push(Node::Scope {
                        reset: own,
                        body: kept,
                    })?
                }
            }
            // A definition or an argument inside the set: a filter there gets
            // a slot that outlives the scope.
            Node::Lazy { slot, body } if scoped.contains(&slot) => {
                let kept = self.keep_in(body, reset, scoped, done)?;
                match self.code.nodes.get(kept as usize) {
                    _ if kept == body => p,
                    Some(&Node::Lazy { body: inner, .. }) if inner == body => kept,
                    _ => self.push(Node::Lazy { slot, body: kept })?,
                }
            }
            _ => p,
        };
        self.code.certain.replaced(p, kept);
        done.insert(p, kept);
        Ok(kept)
    }

    /// Whether a set node is one TLC certainly keeps lazy, a filter or a
    /// set operation over non-reducible sets: membership in it is decided
    /// structurally (`Node::InLazy`), as TLC decides it.
    fn lazy_set(&self, p: P) -> bool {
        let p = self.unspec(p);
        match self.code.nodes.get(p as usize) {
            Some(Node::Filter { .. } | Node::SetBin(..)) => self.red(p) == Red::No || self.kept(p),
            Some(Node::If(..) | Node::Case(..) | Node::BigUnion(_)) => self.kept(p),
            Some(Node::Lazy { body, .. } | Node::Scope { body, .. }) => self.lazy_set(*body),
            Some(Node::Memo { body, .. }) if self.tlc() => self.lazy_set(*body),
            // `[S -> T]` over a range TLC keeps lazy, built without
            // evaluating anything that can fail: membership tests each value
            // against the range structurally (#1740).
            Some(Node::FcnSet(_, r)) => self.lazy_range(*r),
            // A primed definition's site is transparent to membership: the
            // test is decided on the body, never on a materialized value
            // (`Machine::member_lazy`).
            Some(Node::Memo { site, body })
                if self
                    .code
                    .sites
                    .get(*site as usize)
                    .is_some_and(|s| s.candidate) =>
            {
                self.lazy_set(*body)
            }
            _ => false,
        }
    }

    /// Resolve a fixed path to a lazy set, as in `f \in Pair[1].domain`.
    /// Only skip scalar constants alongside it: constructing another
    /// component could raise an error or have an effect. A function body
    /// can supply the set only for an in-domain argument and when the
    /// resulting set reads no bound slot.
    fn projected_lazy_set(&self, mut set: P) -> Option<P> {
        let node = |p: P| self.code.nodes.get(p as usize);
        let constant = |p| match node(p)? {
            Node::Const(value) => Some(*value),
            _ => None,
        };
        let scalar = |p| constant(p).is_some_and(|value| !value.is_compound());
        let mut path = Vec::new();
        loop {
            let (receiver, key) = match node(set)? {
                Node::Select(receiver, key) => (*receiver, *key),
                Node::Apply(receiver, arg) => (*receiver, constant(*arg)?),
                Node::Beta { chain, arg, .. } => (*chain, constant(*arg)?),
                _ => break,
            };
            path.push(key);
            set = receiver;
        }
        if path.is_empty() {
            return None;
        }
        while let Some(key) = path.pop() {
            while let Node::Lazy { slot, body } = node(set)? {
                if !self.def_slots.contains(slot) {
                    return None;
                }
                set = *body;
            }
            set = match node(set)? {
                Node::Tuple(items) => {
                    let index = usize::try_from(key.as_int()?).ok()?.checked_sub(1)?;
                    if items
                        .iter()
                        .enumerate()
                        .any(|(i, &p)| i != index && !scalar(p))
                    {
                        return None;
                    }
                    *items.get(index)?
                }
                Node::Record(fields) => {
                    if fields.iter().any(|&(field, p)| field != key && !scalar(p)) {
                        return None;
                    }
                    fields.iter().find(|(field, _)| *field == key)?.1
                }
                Node::FcnCons { binds, body } => {
                    let [bind] = &binds[..] else { return None };
                    let domain = constant(bind.domain)?;
                    if bind.tuple || bind.slots.len() != 1 || !domain.is_compound() {
                        return None;
                    }
                    let range = self.m.heap.view(domain);
                    let index = key.as_int()?;
                    if range.kind != Kind::Interval
                        || index < range.lo
                        || index > range.data.first()?.as_int()?
                    {
                        return None;
                    }
                    *body
                }
                _ => return None,
            };
        }
        let info = self.info.get(set as usize)?;
        // A call can hide an effect inside a recursive operator.
        (info.free.is_empty() && !info.effect && !info.calls && self.lazy_set(set)).then_some(set)
    }

    /// Whether `[S -> T]` with the range `p` is decided by structural
    /// membership: `T` is a filter of a constant set TLC keeps lazy (such as
    /// `{n \in Nat : P}`) or another such set of functions over a constant
    /// domain. TLC builds the
    /// range when it builds `[S -> T]`, which for these evaluates nothing
    /// that can fail, so testing membership only value by value raises no
    /// error TLC would not.
    fn lazy_range(&self, p: P) -> bool {
        let p = self.unspec(p);
        match self.code.nodes.get(p as usize) {
            Some(Node::Filter { bind, .. }) => {
                self.red(p) == Red::No
                    && matches!(
                        self.code.nodes.get(self.unspec(bind.domain) as usize),
                        Some(Node::Const(_))
                    )
            }
            Some(Node::FcnSet(d, r)) => {
                matches!(
                    self.code.nodes.get(self.unspec(*d) as usize),
                    Some(Node::Const(_))
                ) && self.lazy_range(*r)
            }
            _ => false,
        }
    }

    /// The function constructor a function expression leads to through
    /// thunks, scopes and speculation wrappers, if any.
    fn lambda(&self, mut p: P) -> Option<P> {
        loop {
            match self.code.nodes.get(p as usize)? {
                Node::Spec(b) | Node::Lazy { body: b, .. } | Node::Scope { body: b, .. } => p = *b,
                Node::FcnCons { .. } => return Some(p),
                _ => return None,
            }
        }
    }

    /// A function application used directly as a guard of an incomplete
    /// initial state. TLC builds a function over reducible domains here,
    /// so an error at another index still matters. Once all variables are
    /// assigned the continuation uses the ordinary expression instead.
    fn initial_lookup(&mut self, fcn: ExprId, arg: ExprId, env: usize) -> Result<G, Error> {
        let f = self.p(fcn, env, Mode::Plain)?;
        let a = self.p(arg, env, Mode::Plain)?;
        let value = if let Some(fc) = self.lambda(f)
            && let Some(Node::FcnCons { binds, .. }) = self.code.nodes.get(fc as usize)
            && !self.rec_values.contains(&fc)
            && !binds.iter().any(|b| self.red(b.domain) == Red::No)
        {
            if let [bind] = &binds[..]
                && !bind.tuple
                && bind.slots.len() == 1
                && self.red(bind.domain) == Red::Maybe
                && self.info[bind.domain as usize].initial_set != InitialSet::Uncertain
            {
                self.push(Node::Beta {
                    chain: f,
                    fc,
                    arg: a,
                    initial: self.info[bind.domain as usize].initial_set == InitialSet::Ordinary,
                })?
            } else {
                // Multiple uncertain domains retain the speculative build.
                self.push(Node::Apply(f, a))?
            }
        } else {
            self.apply_value(f, a)?
        };
        self.guard(value)
    }

    /// `f[a]`. TLC evaluates `f` with `KEEP_LAZY`, so a function
    /// constructor reached directly, or through a definition, stays lazy,
    /// and so does one over a non-reducible domain, or a recursive one
    /// ([`Self::rec_value`]). One reached through a
    /// `LET` value or an operator argument (a `LazyValue`) over reducible
    /// domains is built eagerly (fixture `LzApplyDef`). A lazy one whose
    /// bound variables have no tuple pattern is applied without being built
    /// (`Node::Beta`); a lazy one with a tuple pattern is built
    /// speculatively.
    fn apply_value(&mut self, f: P, a: P) -> Result<P, Error> {
        let Some(fc) = self.lambda(f) else {
            return self.push(Node::Apply(f, a));
        };
        let Some(Node::FcnCons { binds, .. }) = self.code.nodes.get(fc as usize) else {
            return self.push(Node::Apply(f, a));
        };
        // Bound variables without tuple patterns: TLC's `FcnLambdaValue.apply`
        // binds each from its argument (several from a tuple) and evaluates
        // the body for that argument alone.
        let plain = binds.iter().all(|b| !b.tuple && !b.slots.is_empty());
        let non_reducible =
            self.rec_values.contains(&fc) || binds.iter().any(|b| self.red(b.domain) == Red::No);
        let mut thunk = false;
        let mut p = f;
        while let Some(
            n @ (Node::Spec(b) | Node::Lazy { body: b, .. } | Node::Scope { body: b, .. }),
        ) = self.code.nodes.get(p as usize)
        {
            if let Node::Lazy { slot, .. } = n {
                thunk |= !self.def_slots.contains(slot);
            }
            p = *b;
        }
        if !non_reducible && thunk {
            // Built eagerly, as TLC builds it (speculatively already when
            // its domains may not be reducible: `push_lazy`).
            return self.push(Node::Apply(f, a));
        }
        if plain {
            self.stats.beta += 1;
            return self.push(Node::Beta {
                chain: f,
                fc,
                arg: a,
                initial: false,
            });
        }
        let f = if matches!(self.code.nodes.get(f as usize), Some(Node::Spec(_))) {
            f
        } else {
            self.stats.speculative += 1;
            self.push(Node::Spec(f))?
        };
        self.push(Node::Apply(f, a))
    }

    /// `DOMAIN f` of a function constructor TLC certainly keeps lazy (over
    /// a non-reducible domain): its domain, without building it
    /// (`FcnLambdaValue.getDomain`). `None` otherwise.
    fn lambda_domain(&mut self, f: P) -> Result<Option<P>, Error> {
        let Some(fc) = self.lambda(f) else {
            return Ok(None);
        };
        let Some(Node::FcnCons { binds, .. }) = self.code.nodes.get(fc as usize) else {
            return Ok(None);
        };
        if !self.rec_values.contains(&fc) && !binds.iter().any(|b| self.red(b.domain) == Red::No) {
            return Ok(None);
        }
        if binds.len() == 1 && (binds[0].tuple || binds[0].slots.len() == 1) {
            return Ok(Some(binds[0].domain));
        }
        let mut ds = Vec::new();
        for b in binds {
            if b.tuple {
                ds.push(b.domain);
            } else {
                ds.extend(std::iter::repeat_n(b.domain, b.slots.len()));
            }
        }
        Ok(Some(self.push(Node::Product(ds.into()))?))
    }

    /// The recursive function a function expression names, if it is the
    /// name of `f[x \in S] == e` (outside or inside its body), compiled as
    /// a function of its argument.
    fn rec_target(&mut self, fcn: ExprId, env: usize, mode: Mode) -> Result<Option<u32>, Error> {
        let (d, call_env) = match &self.ir.node(fcn).expr {
            Expr::Local(r) => {
                let fe = self.frame_env(env, r.up)?;
                match self.envs[fe].slots.get(r.slot.index()).cloned() {
                    Some(Sb::RecSelf(f, defined_mode)) => {
                        // A top-level function has no captures to pass on.
                        let captures = |l: &Lift| l.fun == f && l.parent.is_some();
                        if self.lifts.last().is_some_and(|l| fe < l.floor)
                            && self.lifts.iter().any(captures)
                        {
                            return Err(Error::unsupported(
                                "a recursive function used inside a nested recursive definition (M1 core)",
                            ));
                        }
                        if mode != defined_mode {
                            return Err(Error::unsupported(
                                "a recursive function with mixed plain and primed self applications (M1 core)",
                            ));
                        }
                        return Ok(Some(f));
                    }
                    Some(Sb::LetVal { def, env, .. }) => (def, env),
                    _ => return Ok(None),
                }
            }
            Expr::Def(d) => (*d, env),
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } if args.is_empty() => (*d, env),
            _ => return Ok(None),
        };
        let d = self.redirect(d);
        if self.precomputed(d)?.is_some() {
            return Ok(None);
        }
        let def = self.ir.def(d);
        if !def.params.is_empty() || def.std.is_some() {
            return Ok(None);
        }
        let Expr::RecFcn { .. } = &self.ir.node(def.body).expr else {
            return Ok(None);
        };
        self.recfun(d, call_env, mode).map(Some)
    }

    /// Compiles `f[x \in S] == e` as a function of its argument, in slot 0:
    /// `DomCheck { 0, S, e }`, with `f[...]` inside `e` a recursive call. The
    /// argument of `f[a \in S, b \in T]` is a pair in `S \X T`, whose parts
    /// `a` and `b` name.
    fn recfun(&mut self, d: DefId, call_env: usize, mode: Mode) -> Result<u32, Error> {
        let owner = match self.ir.def(d).scope {
            DefScope::LetValue { parent, .. } => {
                Some(self.find_env(call_env, parent).ok_or_else(|| {
                    Error::unsupported(
                        "a recursive LET function outside its lexical activation (M1 core)",
                    )
                })?)
            }
            _ => self.lexical_parent(d, call_env)?,
        };
        let key = (d, mode, self.init_mode, owner, self.context());
        if let Some(&f) = self.recfuns.get(&key) {
            return Ok(self.reenter(f));
        }
        self.nest(d)?;
        let id = self.recfun_for(d, call_env, key, false)?;
        if self.discarded(id).is_some() {
            return self.recfun_for(d, call_env, key, true);
        }
        Ok(id)
    }

    /// Compiles the recursive function `d` as [`Self::recfun`] does. When
    /// `next`, a call of it reads the successor. Otherwise it can turn out to
    /// after a call in its own body was compiled (`Self::needs`).
    fn recfun_for(
        &mut self,
        d: DefId,
        call_env: usize,
        key: RecKey,
        next: bool,
    ) -> Result<u32, Error> {
        let (_, mode, _, owner, _) = key;
        let def = self.ir.def(d);
        let Expr::RecFcn { name, bounds, body } = &self.ir.node(self.instance_body(def.body)).expr
        else {
            return Err(Error::internal("not a recursive function definition"));
        };
        let (name, body) = (*name, *body);
        #[allow(clippy::cast_possible_truncation, reason = "bounded")]
        let id = self.code.funs.len() as u32;
        self.code.funs.push(Fun {
            name: def.name.clone(),
            params: 1,
            frame: 1,
            body: 0,
            action: None,
            caps: Box::new([]),
            late: Box::new([]),
        });
        self.recfuns.insert(key, id);
        self.open_fun(id, mode, def.level);
        if next {
            self.next_funs.insert(id);
        }
        let saved_slot = self.next_slot;
        let saved_resets = std::mem::take(&mut self.reset_stack);
        let saved_cache = std::mem::take(&mut self.def_cache);
        let saved_at = std::mem::take(&mut self.at_stack);
        self.next_slot = 1;
        let saved_frame = self.new_frame();
        let (env, lifted) = match self.begin_recfun(d, id, call_env, owner, mode) {
            Ok(x) => x,
            Err(e) => {
                self.frame = saved_frame;
                self.next_slot = saved_slot;
                self.reset_stack = saved_resets;
                self.def_cache = saved_cache;
                self.at_stack = saved_at;
                return Err(e);
            }
        };
        if let Some(s) = self.envs[env].slots.get_mut(name.index()) {
            *s = Sb::RecSelf(id, mode);
        }
        // The body is compiled once for all calls.
        let twin = std::mem::take(&mut self.twin);
        let r = self.recfun_parts(bounds, body, env, mode);
        self.twin = twin;
        let ended = self.end_fun(id, lifted);
        self.frame = saved_frame;
        let frame = self.next_slot;
        self.next_slot = saved_slot;
        self.reset_stack = saved_resets;
        self.def_cache = saved_cache;
        self.at_stack = saved_at;
        self.open_funs.remove(&id);
        let (binds, dom, b) = r?;
        ended?;
        if !self.note_next_reads(id, &[dom, b]) {
            return Ok(id);
        }
        if mode == Mode::Primed && (self.info[dom as usize].effect || self.info[b as usize].effect)
        {
            return Err(Error::unsupported(
                "an effectful recursive function under a prime (M1 core)",
            ));
        }
        let checked = self.push(Node::DomCheck {
            slot: 0,
            binds,
            domain: dom,
            body: b,
        })?;
        self.complete_fun(id, checked, frame);
        Ok(id)
    }

    /// The expression of a definition's body inside the substitutions of its
    /// instance.
    fn instance_body(&self, mut e: ExprId) -> ExprId {
        while let Expr::Subst { body, .. } = &self.ir.node(e).expr {
            e = *body;
        }
        e
    }

    /// `f[x \in S] == e` as a value: `[x \in S |-> f[x]]`. TLC keeps it lazy
    /// (`FcnLambdaValue.makeRecursive`) and evaluates the entries that are
    /// read, so an application reads one entry ([`Self::apply_value`]) and
    /// an error of the whole may be one TLC never raises (`Node::Spec`).
    fn rec_value(
        &mut self,
        e: ExprId,
        bounds: &[Bound],
        env: usize,
        mode: Mode,
    ) -> Result<P, Error> {
        // The copies of an instance can share the body: `env` tells them
        // apart.
        let d = (0u32..).map(DefId).zip(self.ir.defs()).find(|&(d, def)| {
            self.instance_body(def.body) == e
                && match def.scope {
                    DefScope::LetValue { parent, .. } => self.find_env(env, parent).is_some(),
                    _ => self.envs[env].def == d,
                }
        });
        let Some((d, def)) = d else {
            return Err(Error::unsupported(
                "a recursive function used other than applied (M1 core)",
            ));
        };
        let fun = self.recfun(d, env, mode)?;
        let (binds, saved) = self.binds(bounds, env, mode)?;
        let body = self
            .bound_argument(&binds)
            .and_then(|arg| self.fun_call(fun, vec![arg]));
        self.unbind_bounds(saved);
        let body = body?;
        // It is built early, or for an entry nobody reads.
        self.note_calls(body, Some(def.effects));
        let p = self.push(Node::FcnCons {
            binds: binds.into(),
            body,
        })?;
        self.rec_values.insert(p);
        self.stats.speculative += 1;
        self.push(Node::Spec(p))
    }

    /// The argument a function over `binds` takes: the value of its one
    /// variable or pattern, or the tuple of all.
    fn bound_argument(&mut self, binds: &[Bind]) -> Result<P, Error> {
        let mut parts = Vec::new();
        for bind in binds {
            let mut slots = Vec::with_capacity(bind.slots.len());
            for &s in &bind.slots {
                slots.push(self.push(Node::Slot(s))?);
            }
            if bind.tuple {
                parts.push(self.push(Node::Tuple(slots.into()))?);
            } else {
                parts.extend(slots);
            }
        }
        match parts[..] {
            [part] => Ok(part),
            _ => self.push(Node::Tuple(parts.into())),
        }
    }

    /// The bindings of a recursive function's variables, its domain and its
    /// body ([`Node::DomCheck`]).
    fn recfun_parts(
        &mut self,
        bounds: &[Bound],
        body: ExprId,
        env: usize,
        mode: Mode,
    ) -> Result<(Box<[Bind]>, P, P), Error> {
        if let [bound] = bounds
            && let ([x], false, Some(domain)) = (&bound.vars[..], bound.tuple, bound.domain)
        {
            if let Some(s) = self.envs[env].slots.get_mut(x.index()) {
                *s = Sb::Flat(0);
            }
            let domain = self.p(domain, env, mode)?;
            return Ok((Box::default(), domain, self.p(body, env, mode)?));
        }
        let (binds, saved) = self.binds(bounds, env, mode)?;
        let body = self.p(body, env, mode);
        self.unbind_bounds(saved);
        let body = body?;
        let mut domains = Vec::new();
        for bind in &binds {
            let uses = if bind.tuple { 1 } else { bind.slots.len() };
            if uses > 1 && self.info[bind.domain as usize].effect {
                return Err(Error::unsupported(
                    "a recursive function of several arguments over a set with an effect (Print, PrintT, RandomElement)",
                ));
            }
            domains.extend(std::iter::repeat_n(bind.domain, uses));
        }
        let domain = match domains[..] {
            [domain] => domain,
            _ => self.push(Node::Product(domains.into()))?,
        };
        Ok((binds.into(), domain, body))
    }

    /// The node under any `Node::Spec` wrappers.
    fn unspec(&self, mut p: P) -> P {
        while let Some(Node::Spec(b)) = self.code.nodes.get(p as usize) {
            p = *b;
        }
        p
    }

    /// Refuses an effect inside an expression whose evaluation order or
    /// count is TLC's representation choice rather than the expression's:
    /// a function constructor, filter or set map (TLC may build it eagerly,
    /// lazily or once per application), a speculative evaluation, and an
    /// operator argument of a library operator (applied in TLC's internal
    /// order).
    fn effect_allowed(&self, n: &Node) -> Result<(), Error> {
        let inside = |p: P| self.info.get(p as usize).is_some_and(|i| i.effect);
        let lazy = match n {
            Node::FcnCons { body, .. } | Node::Map { body, .. } => inside(*body),
            Node::Filter { pred, .. } => inside(*pred),
            Node::Spec(b) => inside(*b),
            Node::LibHo(_, args) => args
                .iter()
                .any(|a| matches!(a, LibArg::Op { body, .. } if inside(*body))),
            _ => false,
        };
        if lazy {
            return Err(Error::unsupported(
                "Print, PrintT, RandomElement, TLCSet or TLCGet inside a function constructor, set filter, set map or operator argument, which TLC may evaluate lazily or in its own order (M1 core)",
            ));
        }
        Ok(())
    }

    /// Records a use of the thunk `slot`. A `LET`-bound definition or an
    /// operator argument whose body has an effect is TLC's `LazyValue`.
    /// TLC forces one bound inside an expression once, as the core does.
    /// One bound by `Init` or an action around the expression that uses it
    /// is evaluated again at every use (fixture `RndLetRedraw`; corpus
    /// `let-random-reuse`), while the core's thunk is forced once per
    /// evaluation of its scope. So a use in a second generator expression
    /// is refused in both profiles, and under TLC's evaluation
    /// (`--compat=tlc`) so is a second use in the same generator
    /// expression, and a use under a quantifier or after a generator that
    /// can yield several successors to it. In the default profile the one
    /// value per binding is the TLA+ meaning (D-050). TLC caches an
    /// operator argument (`argument`) under the state it was evaluated in,
    /// so an argument is refused under a bound variable or after a branch,
    /// as a LET definition is, but only a LET definition counts its uses. `Info` does not follow a compiled function's body, so under
    /// TLC's evaluation the source expression's effects (`source`), which
    /// see through RECURSIVE operators, decide too. `single` tells that
    /// [`Self::named_effect`] knows no other reading.
    fn effect_thunk_use(
        &mut self,
        slot: u32,
        body: P,
        argument: bool,
        source: ExprId,
        single: bool,
    ) -> Result<(), Error> {
        let tlc = self.m.heap.store().semantics().tlc_exploration;
        let draws = !tlc && self.hidden_effects(body, source).1;
        let effect = draws || self.info.get(body as usize).is_some_and(|i| i.effect);
        let impure = tlc
            && self
                .ir
                .node(source)
                .effects
                .intersects(dive_ir::Effects::IMPURE);
        if !effect && !impure {
            return Ok(());
        }
        if self.tlc() && self.twin == 0 && self.kept_effect(body) {
            let key = (self.frame, slot);
            let uses = self.kept_uses.entry(key).or_insert(0);
            *uses += 1;
            let repeated =
                *uses > 1 || (self.thunk_origins.get(&key)).is_none_or(|o| o.loops != self.loops);
            if repeated {
                return Err(Error::unsupported(KEPT_EFFECT));
            }
            // Any other reader than `kept_read`'s may ask the parts again.
            self.kept_unread.insert(key);
        }
        let leaf = self.leaf;
        if self.in_value > 0 {
            self.readings.nested.1.insert(slot);
        }
        let first = *self.readings.thunks.entry(slot).or_insert(leaf);
        // Compiled again, a draw is read from the same thunk, and a single
        // reading is the same reading.
        if first != leaf && !(self.twin > 0 && (draws || single)) {
            return Err(Error::unsupported(SHARED_EFFECT));
        }
        if self.twin > 0 || !tlc {
            return Ok(());
        }
        let key = (self.frame, slot);
        let origin = self.thunk_origins.get(&key).copied();
        if origin.is_some_and(|o| o.leaf == leaf) {
            // Bound inside this expression: TLC's cached `LazyValue`.
            return Ok(());
        }
        if origin.is_none_or(|o| o.epoch != self.epoch || o.loops != self.loops) {
            return Err(Error::unsupported(
                "a LET-bound definition or operator argument of Init or an action with an effect (Print, PrintT, RandomElement) used under a quantifier or after a conjunct with several successors, which TLC evaluates again each time (--compat=tlc)",
            ));
        }
        if argument {
            // TLC's argument `LazyValue` keeps its value for later uses
            // under the state it was cached in.
            return Ok(());
        }
        let uses = self.effect_uses.entry(key).or_insert(0);
        *uses += 1;
        if *uses > 1 {
            return Err(Error::unsupported(
                "a LET-bound definition or operator argument of Init or an action with an effect (Print, PrintT, RandomElement) used more than once in one conjunct, which TLC evaluates again at each use (--compat=tlc)",
            ));
        }
        Ok(())
    }

    /// Counts a reading of the value `p`, bound in slot `at` of `fe`, when it
    /// has an effect. Returns whether it is the only one so far.
    ///
    /// In the default profile a name has one value per binding (D-050). Two
    /// readings are known to share it when both read the same thunk in one
    /// generator expression ([`Self::effect_thunk_use`]). A reading `again`
    /// evaluates the expression itself, so it shares with no other; nor do
    /// the readings in two actions split from one `LET`, each of which binds
    /// the name again. Every other pair of readings is refused, also where
    /// one is in the value of another name or in `ENABLED`. An action has no
    /// value to keep, so each reading of its name is `again`, and one that
    /// can run more than once counts as two.
    ///
    /// A print or a register without a draw has no value to agree on, and TLC
    /// repeats it at most uses. So the thunks alone are counted there, and the
    /// actions split from one `LET`. TLC repeats it too where it reads a name
    /// bound before a generator with several successors, so such a reading
    /// does not count as single.
    ///
    /// The effects of the expression `source` tell what a call in `p` hides.
    fn named_effect(
        &mut self,
        (fe, at): (usize, usize),
        p: P,
        source: ExprId,
        again: bool,
    ) -> Result<bool, Error> {
        let (origin, bound) = match self.envs[fe].slots.get(at) {
            Some(&Sb::LetVal { def, origin, .. }) => (origin, Some(((fe, at), def))),
            _ => (self.envs[fe].origin, None),
        };
        let name = Named {
            key: (origin.binding, at),
            origin,
            bound,
        };
        self.count_reading(&name, p, source, again)
    }

    /// [`Self::named_effect`] for `name`: a local one, or a declaration that
    /// an `INSTANCE` substitutes.
    fn count_reading(
        &mut self,
        name: &Named,
        p: P,
        source: ExprId,
        again: bool,
    ) -> Result<bool, Error> {
        let (key, origin) = (name.key, name.origin);
        let node = self.ir.node(source);
        let action = node.level >= Level::Action;
        let (mut effect, draws) = self.hidden_effects(p, source);
        if effect && !self.info[p as usize].calls {
            // The level is the same at each use.
            effect = self.level_effects(p).1;
        }
        let draws = draws && !self.m.heap.store().semantics().tlc_exploration;
        if !effect || self.twin > 0 {
            let count = self.readings.names.get(&key).map_or(0, |r| r.count);
            return Ok(count <= 1);
        }
        if self.in_value > 0 {
            self.readings.nested.0.insert(key);
        }
        let readings = self.readings.names.entry(key).or_default();
        let mut shared = draws && readings.count > 0 && (readings.again || again);
        readings.count += 1;
        readings.again |= again;
        let repeats = origin.loops != self.loops || origin.epoch != self.epoch;
        if !draws && repeats {
            readings.count += 1;
        }
        let single = readings.count == 1;
        if !draws && action {
            return Ok(single);
        }
        if let Some((at, def)) = name.bound
            && let Some(around) = self.split_lets.get(&at)
        {
            let uses = self.split_uses.entry(def).or_default();
            if let Some((_, first)) = uses.iter().find(|(a, _)| a == around) {
                shared |= *first != at.0;
            } else {
                uses.push((around.clone(), at.0));
            }
        }
        if again && draws {
            shared |= origin.loops != self.loops || (action && origin.epoch != self.epoch);
        }
        if shared {
            return Err(Error::unsupported(SHARED_EFFECT));
        }
        Ok(single)
    }

    /// Whether the value `p` of `source` has an effect, and whether it draws
    /// a random value.
    fn hidden_effects(&self, p: P, source: ExprId) -> (bool, bool) {
        let info = &self.info[p as usize];
        let impure = (self.ir.node(source).effects).intersects(dive_ir::Effects::IMPURE);
        let draws = info.draws || (info.calls && self.may_act(source) && self.calls_draw(p));
        (info.effect || draws || (info.calls && impure), draws)
    }

    /// Whether `source` may have an effect other than a `TLCGet`. Its own
    /// effects leave out those of an argument or a substitution that it
    /// names, so in a specification that draws such a name counts as one.
    fn may_act(&self, source: ExprId) -> bool {
        if (self.ir.node(source).effects).intersects(dive_ir::Effects::ACTS) {
            return true;
        }
        let mut exprs = vec![source];
        while self.draws
            && let Some(e) = exprs.pop()
        {
            let expr = self.ir.expr(e);
            match expr {
                Expr::Local(_) | Expr::SubstRef { .. } => return true,
                // A `LET` operator can read the frame around it.
                Expr::Def(d) if self.ir.def(*d).scope != DefScope::TopLevel => return true,
                _ => {}
            }
            let local = |op: &OpRef| matches!(op, OpRef::Def(d) if self.ir.def(*d).scope != DefScope::TopLevel);
            if expr.op_refs().into_iter().any(local) {
                return true;
            }
            exprs.extend(expr.children());
        }
        false
    }

    /// Whether a function that `p` calls may draw a random value.
    fn calls_draw(&self, p: P) -> bool {
        let mut seen = HashSet::new();
        let mut todo = vec![p];
        while let Some(p) = todo.pop() {
            let info = &self.info[p as usize];
            if info.draws {
                return true;
            }
            if !info.calls || !seen.insert(p) {
                continue;
            }
            let Some(node) = self.code.nodes.get(p as usize) else {
                return true;
            };
            match node {
                Node::Call { fun, .. } => match self.code.funs.get(*fun as usize) {
                    Some(f) if !self.open_funs.contains(fun) => todo.push(f.body),
                    _ => return true,
                },
                // The generator is not searched.
                Node::Enabled { .. } | Node::Composition { .. } => return true,
                _ => {}
            }
            push_operands(node, &mut todo);
        }
        false
    }

    /// [`Self::named_effect`] for the local `r`, bound in slot `at` of `fe`
    /// to `source`, which [`Self::g_local`] is to inline. In the default
    /// profile a random value is not inlined but kept for the whole binding:
    /// the result is that value. One that reads the state `Init` builds
    /// cannot be kept.
    fn inlined_effect(
        &mut self,
        r: LocalRef,
        env: usize,
        (fe, at): (usize, usize),
        source: ExprId,
    ) -> Result<Option<P>, Error> {
        let node = self.ir.node(source);
        let action = node.level >= Level::Action;
        let tlc = self.m.heap.store().semantics().tlc_exploration;
        let impure = node.effects.intersects(dive_ir::Effects::IMPURE);
        let acts = node.effects.intersects(dive_ir::Effects::ACTS);
        let lifted = self.outside_lift(fe, at);
        // Where only a name in `source` draws, its own readings are counted
        // too, so this need not find each such value.
        let hidden = !tlc && !action && !lifted && self.may_act(source);
        if !(impure || hidden) || (action && (tlc || !acts)) {
            return Ok(None);
        }
        if !tlc && acts && lifted {
            // The function can read the name again in each call.
            return Err(Error::unsupported(SHARED_EFFECT));
        }
        let before = self.probe();
        self.twin += u32::from(tlc);
        let value = self.value_of_name((fe, at));
        self.twin -= u32::from(tlc);
        let value = match value {
            Err(_) if !impure => {
                self.undo(before);
                return Ok(None);
            }
            value => value?,
        };
        let draws = !tlc && self.hidden_effects(value, source).1;
        if draws && !action && self.info[value as usize].primed == 0 {
            return self.local(r, env, Mode::Plain).map(Some);
        }
        // The expression is compiled where the name stands.
        self.undo(before);
        if !draws && !impure {
            return Ok(None);
        }
        self.named_effect((fe, at), value, source, true)?;
        Ok(None)
    }

    /// [`Self::inlined_effect`] for a declaration that an `INSTANCE`
    /// substitutes.
    fn substituted_effect(
        &mut self,
        decl: dive_ir::DeclId,
        env: usize,
    ) -> Result<Option<P>, Error> {
        let entry = self.substs.iter().rev().find(|s| s.decl == decl).cloned();
        let Some(SubstEntry {
            value: Ok(Arg::Expr { expr: source, .. }),
            env: at,
            how,
            depth,
            origin,
            ..
        }) = entry
        else {
            return Ok(None);
        };
        let node = self.ir.node(source);
        if self.m.heap.store().semantics().tlc_exploration || !self.may_act(source) {
            return Ok(None);
        }
        let action = node.level >= Level::Action;
        let (value, kept) = match how {
            ArgHow::Alias(p) | ArgHow::Thunk(_, p) => (p, true),
            ArgHow::ByName => {
                let before = self.probe();
                let value = self.outside(depth, |c| c.p(source, at, Mode::Plain));
                self.undo(before);
                match value {
                    Err(_) if !node.effects.intersects(dive_ir::Effects::ACTS) => return Ok(None),
                    value => (value?, false),
                }
            }
        };
        if !self.hidden_effects(value, source).1 {
            return Ok(None);
        }
        if self.lifts.last().is_some_and(|lift| at < lift.floor) {
            // The function can read the name again in each call.
            return Err(Error::unsupported(SHARED_EFFECT));
        }
        if kept && !action {
            return self.subst_ref(decl, env, Mode::Plain).map(Some);
        }
        self.count_reading(&Named::substituted(origin), value, source, true)?;
        Ok(None)
    }

    fn probe(&self) -> Probe {
        Probe {
            readings: self.readings.clone(),
            effect_uses: self.effect_uses.clone(),
            kept_uses: self.kept_uses.clone(),
            kept_unread: self.kept_unread.clone(),
            query_lets: self.query_lets.clone(),
            envs: self.envs.iter().map(|e| e.slots.clone()).collect(),
        }
    }

    /// Takes back what was counted and compiled since `before`.
    fn undo(&mut self, before: Probe) {
        self.readings = before.readings;
        self.effect_uses = before.effect_uses;
        self.kept_uses = before.kept_uses;
        self.kept_unread = before.kept_unread;
        self.query_lets = before.query_lets;
        for (env, slots) in self.envs.iter_mut().zip(before.envs) {
            env.slots = slots;
        }
    }

    /// Whether the name `e`, a local one or a substituted declaration, has a
    /// random value that is kept for its readings. Its expression must not be
    /// taken apart then. An action that draws has no such value: what follows
    /// its name evaluates it again, and is counted here.
    fn keeps_draw(&mut self, e: ExprId, env: usize) -> Result<bool, Error> {
        Ok(match self.ir.node(e).expr {
            Expr::SubstRef {
                decl,
                primed: false,
            } => self.substituted_effect(decl, env)?.is_some(),
            Expr::Local(r) => {
                if self.m.heap.store().semantics().tlc_exploration {
                    return Ok(false);
                }
                let fe = self.frame_env(env, r.up)?;
                let slot = r.slot.index();
                let source = match self.envs[fe].slots.get(slot) {
                    Some(Sb::Arg { expr, .. }) => *expr,
                    Some(Sb::LetVal { def, .. }) => self.ir.def(*def).body,
                    _ => return Ok(false),
                };
                self.inlined_effect(r, env, (fe, slot), source)?.is_some()
            }
            _ => false,
        })
    }

    /// The value of the name in slot `at` of `fe`, without a reading of it.
    fn value_of_name(&mut self, (fe, at): (usize, usize)) -> Result<P, Error> {
        match self.envs[fe].slots[at].clone() {
            Sb::Arg {
                how: ArgHow::Alias(p) | ArgHow::Thunk(_, p),
                ..
            } => Ok(p),
            Sb::Arg { expr, env, .. } => self.p(expr, env, Mode::Plain),
            sb => match self.let_body(fe, at, &sb, Mode::Plain, false)? {
                LetBody::Kept(_, p) | LetBody::Evaluated(p) => Ok(p),
            },
        }
    }

    /// Ends an arm of an `IF` or `CASE` that began with the readings `before`.
    /// One arm runs, so the next one begins there too, and what follows
    /// counts the readings of every arm ([`Self::join_arms`]). TLC's own
    /// evaluation (`--compat=tlc`) counts the thunks of all arms. Returns the
    /// readings at the end of the arm.
    fn other_arm(&mut self, before: &Readings) -> Readings {
        let mut next = before.clone();
        let tlc = self.m.heap.store().semantics().tlc_exploration;
        let after = std::mem::take(&mut self.readings);
        for (key, readings) in &after.names {
            if after.nested.0.contains(key) {
                next.names.insert(*key, *readings);
            }
        }
        for (slot, leaf) in &after.thunks {
            if tlc || after.nested.1.contains(slot) {
                next.thunks.insert(*slot, *leaf);
            }
        }
        next.nested = after.nested.clone();
        self.readings = next;
        after
    }

    /// Adds the readings at the `end` of another arm.
    fn join_arms(&mut self, end: Readings) {
        for (key, other) in end.names {
            let readings = self.readings.names.entry(key).or_default();
            readings.count = readings.count.max(other.count);
            readings.again |= other.again;
        }
        for (slot, leaf) in end.thunks {
            self.readings.thunks.entry(slot).or_insert(leaf);
        }
        self.readings.nested.0.extend(end.nested.0);
        self.readings.nested.1.extend(end.nested.1);
    }

    /// Where a thunk bound now is bound (`Self::effect_thunk_use`).
    fn origin(&self) -> ThunkOrigin {
        let binding = self.bindings.get().wrapping_add(1);
        self.bindings.set(binding);
        ThunkOrigin {
            binding,
            leaf: self.leaf,
            epoch: self.epoch,
            loops: self.loops,
        }
    }

    /// Marks that what is compiled next may be evaluated more than once per
    /// evaluation of an enclosing scope (`Self::effect_thunk_use`).
    fn branch(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
    }

    /// Compiles again, as a predicate, an expression `Self::g` has just
    /// compiled (`Self::effect_thunk_use`).
    fn twin(&mut self, e: ExprId, env: usize) -> Result<P, Error> {
        self.twin += 1;
        let r = self.p(e, env, Mode::Plain);
        self.twin -= 1;
        r
    }

    /// Whether a node may build a value TLC keeps as an interval or a lazy
    /// set, which printing must know (`Store::note_lazy_sets`).
    fn builds_lazy_set(&self, n: &Node) -> bool {
        match n {
            Node::Range(..)
            | Node::Domain(_)
            | Node::Powerset(_)
            | Node::FcnSet(..)
            | Node::RecSet(_, _)
            | Node::Product(_) => true,
            Node::Const(h) => self.holds_lazy_set(*h, &mut 0),
            _ => false,
        }
    }

    /// Whether a constant holds an interval or a lazy set, looking at most
    /// at [`LAZY_SCAN`] nodes (beyond, it is assumed to).
    fn holds_lazy_set(&self, h: Handle, seen: &mut usize) -> bool {
        if !h.is_compound() {
            return false;
        }
        *seen += 1;
        if *seen > LAZY_SCAN {
            return true;
        }
        let v = self.m.heap.view(h);
        if matches!(
            v.kind,
            Kind::Interval
                | Kind::BigRange
                | Kind::Subset
                | Kind::FcnSet
                | Kind::RecSet
                | Kind::Product
        ) {
            return true;
        }
        let data = v.data.to_vec();
        data.into_iter().any(|d| self.holds_lazy_set(d, seen))
    }

    /// Recognize clauses that independently replace distinct fields in one row.
    /// Only a ground constant or the same bound slot may name the row.
    fn row_fields(&self, updates: &[Update]) -> Option<Box<[Handle]>> {
        if !self.opts.actor_rows || !(1..=crate::plan::MAX_ROW_FIELDS).contains(&updates.len()) {
            return None;
        }
        let mut fields = Vec::with_capacity(updates.len());
        let first = &self.code.nodes[*updates[0].path.first()? as usize];
        for update in updates {
            if update.path.iter().chain([&update.value]).any(|&p| {
                let info = &self.info[p as usize];
                info.effect || info.calls
            }) {
                return None;
            }
            let [key, field, ..] = &*update.path else {
                return None;
            };
            match (first, &self.code.nodes[*key as usize]) {
                (Node::Slot(a), Node::Slot(b)) if a == b => {}
                (Node::Const(a), Node::Const(b)) if a == b && !a.is_compound() => {}
                _ => return None,
            }
            let Node::Const(field) = self.code.nodes[*field as usize] else {
                return None;
            };
            if field.as_str_id().is_none() || fields.contains(&field) {
                return None;
            }
            fields.push(field);
        }
        Some(fields.into_boxed_slice())
    }

    /// The row itself, every unprimed state input and every free slot of
    /// the RHSs form an exact key. Keep nested updates on the ordinary path
    /// because a missing nested key can have an observable warning.
    fn row_update_site(&mut self, updates: &[Update]) -> Option<u32> {
        if !self.opts.primed_memo || self.init_mode || updates.iter().any(|u| u.path.len() != 2) {
            return None;
        }
        let mut reads = 0;
        let mut slots = Vec::new();
        for u in updates {
            let info = &self.info[u.value as usize];
            if info.primed != 0 || info.calls || info.effect || info.nested_query {
                return None;
            }
            reads |= info.vars;
            for &slot in &info.free {
                if slot != u.at && !slots.contains(&slot) {
                    slots.push(slot);
                }
            }
        }
        let vars: Box<[_]> = (0..64u16).filter(|&v| reads & (1u64 << v) != 0).collect();
        if vars.len() + slots.len() + 1 > MAX_KEY {
            return None;
        }
        let site = u32::try_from(self.code.sites.len()).ok()?;
        let name = format!("actor row #{site}");
        self.code.sites.push(MemoSite {
            name: name.clone(),
            vars,
            slots: slots.into(),
            primed: Box::new([]),
            step: true,
            candidate: true,
            row_input: true,
        });
        self.site_names.push(name);
        Some(site)
    }

    /// Notes what the filter, set image or set operation `n` reads, so that a
    /// membership test can use its last value ([`Code::reads`]). The operand
    /// of a caller, a function still being compiled and an `ENABLED` query
    /// read what is not listed in `info`.
    fn note_reads(&mut self, id: P, n: &Node, info: &Info) {
        if !matches!(n, Node::Filter { .. } | Node::Map { .. } | Node::SetBin(..))
            || info.effect
            || info.nested_query
            || info.vars == u64::MAX
        {
            return;
        }
        let vars = |mask: u64| (0..64u16).filter(|&v| mask & (1 << v) != 0).collect();
        let reads = Reads {
            vars: vars(info.vars),
            primed: vars(info.primed),
            slots: info.free.clone().into(),
        };
        self.code.reads.insert(id, Arc::new(reads));
    }

    fn note_prints(&mut self) {
        self.effects.prints = true;
        self.m.heap.store().note_prints();
    }

    /// Counts a step of the compilation, and looks at the run's limits once
    /// every [`STEPS_PER_LOOK`]. A chain of definitions that each use the one
    /// before twice has 2^n steps.
    fn step(&mut self) -> Result<(), Error> {
        self.steps = self.steps.wrapping_add(1);
        if self.steps.is_multiple_of(STEPS_PER_LOOK)
            && let Some(control) = &self.h.startup_control
            && !control.proceed()
        {
            return Err(Error::stop());
        }
        Ok(())
    }

    fn push(&mut self, n: Node) -> Result<P, Error> {
        if self.code.nodes.len() >= MAX_NODES {
            return Err(Error::unsupported(
                "a plan larger than the M0 core's inlining limit",
            ));
        }
        self.step()?;
        let info = self.info_of(&n);
        if !self.m.heap.store().lazy_sets() && self.builds_lazy_set(&n) {
            self.m.heap.store().note_lazy_sets();
        }
        let tested = match n {
            Node::SetBin(SetOp::Cap | SetOp::Cup, a, b) => [Some(a), Some(b)],
            Node::SetBin(SetOp::Minus, _, b) | Node::Subseteq(_, b) => [None, Some(b)],
            _ => [None, None],
        };
        for p in tested.into_iter().flatten() {
            if self.kept(p) {
                self.code.kept.insert(p);
            }
        }
        if let Node::SetBin(SetOp::Cap, _, b) = n
            && self.red(b) == Red::Yes
        {
            self.code.listed.insert(b);
        }
        if info.effect {
            self.effect_allowed(&n)?;
            self.effects.any = true;
        }
        if let Node::Lib { op, .. } = &n {
            match op {
                StdOp::TlcPrint | StdOp::TlcPrintT => self.note_prints(),
                op if crate::stdlib::random_op(*op) => self.effects.draws = true,
                StdOp::TlcTLCSet => {
                    self.effects.registers = true;
                    self.effects.register_changes = true;
                }
                _ => {}
            }
        }
        // A folded record set stores its fields in canonical order. Keep
        // the source indices when an Init choice could reach a non-set
        // before an empty field. A containing product needs them too.
        let ordered_choice = self.init_mode
            && match &n {
                Node::RecSet(fields, _) => fields.iter().any(|&(_, p)| {
                    !matches!(self.code.nodes.get(p as usize), Some(Node::Const(h))
                    if self.m.heap.kind(*h).is_some_and(Kind::is_set))
                }),
                Node::Product(parts) => parts.iter().any(|&p| {
                    matches!(
                        self.code.nodes.get(p as usize),
                        Some(Node::RecSet(..) | Node::Product(_))
                    )
                }),
                _ => false,
            };
        let foldable = !matches!(
            n,
            Node::Const(_)
                | Node::Slot(_)
                | Node::Late { .. }
                | Node::Var(_)
                | Node::Primed(_)
                | Node::Unbounded { .. }
                | Node::Memo { .. }
        );
        #[allow(clippy::cast_possible_truncation, reason = "bounded by MAX_NODES")]
        let id = self.code.nodes.len() as P;
        if let Some(map) = &mut self.code.source_map {
            let source = self.debug_current.or_else(|| match &n {
                Node::Memo { body, .. } | Node::Scope { body, .. } => {
                    map.values.get(*body as usize).copied().flatten()
                }
                _ => None,
            });
            map.values.push(source);
        }
        if matches!(n, Node::Lazy { .. }) {
            self.lazies.push((self.frame, id));
        }
        if let Node::Filter { bind, .. } = &n
            && self.info[bind.domain as usize].lazy == Some(true)
        {
            self.code.lazy_filters.insert(id);
        }
        self.note_reads(id, &n, &info);
        self.code.nodes.push(n);
        let closed = info.vars == 0
            && info.primed == 0
            && info.free.is_empty()
            && !info.calls
            && !info.heavy
            && !info.effect;
        if info.kept {
            self.code.lazy_sets.insert(id);
        }
        self.note_effects(id, &info);
        self.info.push(info);
        if self.opts.fold && foldable && closed && !ordered_choice {
            self.fold(id);
        }
        Ok(id)
    }

    /// Completes [`Code::acts`] for the finished plan: a node with a call is
    /// left in it only when a recursive operator or a query can hide what acts.
    fn settle_acts(&mut self) {
        let info = |p: P| self.info.get(p as usize);
        if !self.info.iter().any(|i| i.acts) {
            // Nothing in the plan acts, so nothing is hidden either.
            self.code.acts.clear();
            return;
        }
        if self.info.iter().any(|i| i.nested_query)
            || self
                .code
                .funs
                .iter()
                .any(|f| info(f.body).is_none_or(|i| i.acts))
        {
            return;
        }
        self.code.acts.clear();
        self.code.acts.extend(self.info.iter().map(|i| i.acts));
    }

    /// Records whether evaluating the node `id` may have an effect.
    fn note_effects(&mut self, id: P, info: &Info) {
        if info.effect || info.calls {
            self.code.effects.insert(id);
        }
        if info.acts || info.calls {
            // Nodes are numbered in order.
            self.code.acts.resize(id as usize, false);
            self.code.acts.push(true);
        }
    }

    /// Whether the node `id` is an operation on constants alone, which reads
    /// no slot of the frame. A plan of many small actions has as many slots,
    /// and clearing them for each fold takes the square of that (#2972).
    fn of_constants(&self, id: P) -> bool {
        let constant = |p: &P| matches!(self.code.nodes.get(*p as usize), Some(Node::Const(_)));
        match self.code.nodes.get(id as usize) {
            Some(
                Node::Arith(_, a, b)
                | Node::Cmp(_, a, b)
                | Node::Range(a, b)
                | Node::Eq(a, b)
                | Node::Neq(a, b),
            ) => constant(a) && constant(b),
            Some(Node::Neg(a) | Node::Not(a)) => constant(a),
            Some(Node::SetEnum(items) | Node::Tuple(items)) => items.iter().all(constant),
            _ => false,
        }
    }

    /// Folds a closed node to a constant, within [`FOLD_FUEL`] and what is
    /// left of [`FOLD_BUDGET`]. A fold that fails or runs out of fuel leaves
    /// the node alone: its error, if any, surfaces where TLC raises it.
    fn fold(&mut self, id: P) {
        let left = self.remaining_fold_fuel();
        if left == 0 {
            self.stats.fold_skipped += 1;
            return;
        }
        let fuel = FOLD_FUEL.min(left);
        let started = std::time::Instant::now();
        self.m.set_fuel(fuel);
        let slots = if self.of_constants(id) {
            0
        } else {
            self.next_slot + 1
        };
        let old = self.m.enter(slots);
        let r = self.m.eval(&self.code, id);
        self.m.leave(old);
        let spent = fuel - self.m.fuel;
        let exhausted = self.m.fuel == 0;
        self.m.set_fuel(u64::MAX);
        let r = r.and_then(|h| self.m.heap.intern_const(h));
        self.m.heap.reset();
        self.stats.fold_fuel += spent;
        self.stats.fold_nanos += u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX);
        match r {
            Ok(h) if !exhausted && !h.is_empty() && self.fold_hides(id, h) => {
                if matches!(self.code.nodes.get(id as usize), Some(Node::Filter { .. })) {
                    self.code.kept_filters.insert(id);
                }
            }
            Ok(h) if !exhausted && !h.is_empty() => {
                self.code.nodes[id as usize] = Node::Const(h);
                // The folded node keeps TLC's reducibility of the expression.
                let info = &mut self.info[id as usize];
                *info = Info {
                    red: info.red,
                    kept: info.kept,
                    stays: info.stays,
                    lazy: info.lazy,
                    initial_set: info.initial_set,
                    ..Info::default()
                };
                self.stats.folded += 1;
            }
            _ if exhausted => {
                self.info[id as usize].heavy = true;
                self.stats.fold_abandoned += 1;
            }
            _ => {}
        }
    }

    /// Evaluates the constant definitions the binder left to the core
    /// ([`Handoff::deferred`]), in definition order, before any role is
    /// compiled. Each body is compiled in a fresh top-level frame and
    /// evaluated without a fuel bound, as TLC evaluates it at startup, with
    /// the results of calls kept for the evaluation ([`crate::eval`]'s
    /// `CallCache`), and within [`STARTUP_TRANSIENT_BYTES`] of transient
    /// memory. A definition the core does not evaluate to a value (its body
    /// does not compile, is not closed, fails, or needs more memory) goes to
    /// the binder's evaluation ([`Handoff::startup_evaluator`]). One that fails
    /// there too is left alone: its uses compile it in place, and an error
    /// surfaces where it is used, as TLC reports it after swallowing the
    /// startup failure.
    fn startup_values(&mut self) {
        if self.h.deferred.is_empty() && self.h.assumptions.is_empty() {
            return;
        }
        let deferred: Vec<DefId> = self.h.deferred.iter().copied().collect();
        for d in deferred {
            if self.redirect(d) != d || self.h.precomputed.contains_key(&d) {
                continue;
            }
            let def = self.ir.def(d);
            let started = std::time::Instant::now();
            let skip = !def.params.is_empty()
                || def.std.is_some()
                || def.recursive
                || def.scope != DefScope::TopLevel
                || matches!(self.ir.node(def.body).expr, Expr::RecFcn { .. });
            let value = if skip {
                None
            } else {
                match self.startup_value(d) {
                    Startup::Large => {
                        self.large.insert(d, Arc::default());
                        self.stats.startup_left += 1;
                        self.stats.startup_nanos +=
                            u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX);
                        continue;
                    }
                    Startup::Value(h) => Some(h),
                    Startup::Failed => None,
                }
            };
            if let Some(h) = value {
                self.pre.insert(d, h);
                self.stats.startup_values += 1;
            } else if self.m.heap.work_interrupted() {
                break;
            } else if let searched = self.searched.take()
                && let Some(v) = self
                    .h
                    .startup_evaluator
                    .as_ref()
                    .and_then(|e| e.evaluate(d, searched))
            {
                self.fallback.insert(d, v);
                self.stats.startup_fallbacks += 1;
            }
            self.stats.startup_nanos +=
                u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX);
        }
        // The pure `ASSUME`s, in order, under the same bounds, stopping at
        // the first that is not `TRUE`, as TLC's `Tool.checkAssumptions`
        // does: an earlier `ASSUME` may guard a later one. `FALSE` is
        // reported ([`Plan::startup_assumption_false`]); anything else (an
        // error, a refusal or the memory bound) is left to the reference
        // evaluator, whose report TLC's matches.
        for a in self.h.assumptions.clone() {
            let def = self.ir.def(a);
            if !def.params.is_empty() || def.std.is_some() || def.scope != DefScope::TopLevel {
                break;
            }
            let started = std::time::Instant::now();
            let value = match self.startup_value(a) {
                Startup::Value(h) => Some(h),
                Startup::Large | Startup::Failed => None,
            };
            self.stats.startup_nanos +=
                u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX);
            if value == Some(Handle::TRUE) {
                self.startup_assumptions.push(a);
            } else {
                if value == Some(Handle::FALSE) {
                    self.startup_assumption_false = Some(a);
                } else {
                    self.startup_searched = self.searched.take().map(|set| (a, set));
                }
                break;
            }
        }
        // A bounded evaluation may still have grown the arena: give that
        // memory back before the search.
        self.m.heap.reset();
        self.m.heap.arena.release();
    }

    fn startup_value(&mut self, d: DefId) -> Startup {
        self.searched = None;
        let body = self.ir.def(d).body;
        let saved_slot = self.next_slot;
        let saved_resets = std::mem::take(&mut self.reset_stack);
        let saved_cache = std::mem::take(&mut self.def_cache);
        let saved_at = std::mem::take(&mut self.at_stack);
        let saved_lifts = self.lifts.len();
        let saved_substs = self.substs.len();
        let init = std::mem::replace(&mut self.init_mode, false);
        let step = std::mem::replace(&mut self.step, false);
        // What compiling the body records about frame slots and compiled
        // functions belongs to this evaluation only: the roles compile
        // their own, in their own contexts.
        let saved_def_slots = std::mem::take(&mut self.def_slots);
        let saved_readings = std::mem::take(&mut self.readings);
        let saved_funs = std::mem::take(&mut self.funs);
        let saved_recfuns = std::mem::take(&mut self.recfuns);
        self.next_slot = 0;
        let saved_frame = self.new_frame();
        let env = self.new_env(d, None);
        let compiled = self.p(body, env, Mode::Plain);
        self.frame = saved_frame;
        let frame = self.next_slot;
        self.def_slots = saved_def_slots;
        self.readings = saved_readings;
        self.funs = saved_funs;
        self.recfuns = saved_recfuns;
        self.next_slot = saved_slot;
        self.reset_stack = saved_resets;
        self.def_cache = saved_cache;
        self.at_stack = saved_at;
        self.lifts.truncate(saved_lifts);
        self.substs.truncate(saved_substs);
        self.init_mode = init;
        self.step = step;
        let Ok(p) = compiled else {
            return Startup::Failed;
        };
        let Some(info) = self.info.get(p as usize) else {
            return Startup::Failed;
        };
        // A call is assumed to read every variable; the compiler's machine
        // has no state, so a read raises an error, and the body is left
        // alone.
        if (info.vars != 0 && !info.calls)
            || info.primed != 0
            || !info.free.is_empty()
            || info.effect
        {
            return Startup::Failed;
        }
        if self.code.source_map.is_none() && self.left_to_uses(p, frame) {
            return Startup::Large;
        }
        self.m.set_fuel(u64::MAX);
        // The binder judges a start-up value by what it is
        // (`Model::symmetry_dependence`), not by how it was chosen.
        self.m.test_permuted = false;
        self.m.calls = Some(crate::eval::CallCache::default());
        self.m.set_transient_bound(STARTUP_TRANSIENT_BYTES);
        let old = self.m.enter(frame + 1);
        self.m.searches = Some(crate::eval::Searches::default());
        let r = self.m.eval(&self.code, p);
        self.searched = self.m.searches.take().and_then(|searches| searches.first);
        self.m.test_permuted = true;
        self.m.leave(old);
        self.m.set_transient_bound(usize::MAX);
        if let Some(calls) = self.m.calls.take() {
            self.stats.startup_call_hits += calls.hits;
        }
        let r = r.and_then(|h| self.m.heap.intern_const(h));
        self.m.heap.reset();
        match r {
            Ok(h) if !h.is_empty() => Startup::Value(h),
            _ => Startup::Failed,
        }
    }

    /// Whether the closed constant `p` filters more elements than a set the
    /// core lists has, and [`LARGE_PROBE`] units of its evaluation do not
    /// settle it. One that fails on its first elements is evaluated at
    /// start-up like any other: the binder's evaluation may answer it.
    fn left_to_uses(&mut self, p: P, frame: u32) -> bool {
        self.m.set_fuel(LARGE_PROBE);
        let old = self.m.enter(frame + 1);
        let large = self.m.filters_many(&self.code, p);
        if large {
            self.m.set_fuel(LARGE_PROBE);
            let _ = self.m.eval(&self.code, p);
        }
        let unsettled = self.m.fuel == 0;
        self.m.leave(old);
        self.m.set_fuel(u64::MAX);
        self.m.heap.reset();
        large && unsettled
    }

    /// Notes that the filter at `body`, the compiled definition `d`, is one
    /// left to its uses, which share its value.
    fn note_kept(&mut self, d: DefId, body: P) {
        let Some(kept) = self.large.get(&d) else {
            return;
        };
        let mut p = body;
        while let Some(
            Node::Lazy { body, .. }
            | Node::Scope { body, .. }
            | Node::Spec(body)
            | Node::Memo { body, .. },
        ) = self.code.nodes.get(p as usize)
        {
            p = *body;
        }
        if matches!(self.code.nodes.get(p as usize), Some(Node::Filter { .. })) {
            self.code.left.entry(p).or_insert_with(|| Arc::clone(kept));
        }
    }

    /// `ENABLED A`: `A` compiled as an action
    /// in the current frame, searched for one successor at run time.
    ///
    /// An instance environment is supported when its variable substitutions
    /// resolve to the same root variables by name. TLC's branch cutoff then
    /// leaves every primed lookup unchanged. The default profile also takes a
    /// query whose own variables map to different root variables
    /// (`own_successors`), and reads lazy values again for each assignment
    /// (D-027).
    fn enabled(
        &mut self,
        a: Option<ExprId>,
        sub: Option<ExprId>,
        env: usize,
        mode: Mode,
    ) -> Result<P, Error> {
        let a = a.ok_or_else(|| Error::internal("ENABLED without operand"))?;
        if mode == Mode::Primed {
            return Err(Error::unsupported("a primed ENABLED (M1 core)"));
        }
        let instance = !self.substs.is_empty();
        let first_slot = self.next_slot;
        // ENABLED evaluates its action on successors of its own, so its body
        // must not reuse a step predicate's primed thunks or memo sites.
        let init = std::mem::replace(&mut self.init_mode, false);
        let step = std::mem::replace(&mut self.step, false);
        let decides = self.m.heap.store().semantics().free_primes;
        let held = std::mem::replace(&mut self.held, decides);
        let cache = std::mem::take(&mut self.def_cache);
        let lets = std::mem::take(&mut self.query_lets);
        let outer = self.init_query;
        let values = init.then(|| std::mem::take(&mut self.query_values));
        if init {
            if self.startup_effects.is_none() {
                self.startup_effects = Some(self.effects_after_startup());
            }
            self.init_query = Some(InitQuery {
                frame: self.frame,
                scopes: self.reset_stack.len(),
                first_slot,
            });
        }
        let g = (|| {
            self.enabled_substs(a, sub, env)?;
            let action = self.g(a, env)?;
            if let Some(sub) = sub {
                let (same, free, plain) = self.changed_test(sub, env)?;
                self.gpush(GNode::StepAngle {
                    action,
                    same,
                    free,
                    plain,
                })
            } else {
                Ok(action)
            }
        })();
        self.init_mode = init;
        self.step = step;
        self.held = held;
        self.def_cache = cache;
        self.query_lets = lets;
        self.init_query = outer;
        if let Some(values) = values {
            self.query_values = values;
        }
        let g = g?;
        if !self.m.heap.store().semantics().tlc_exploration {
            // What follows is not read with the query's last expression.
            self.leaf += 1;
        }
        let mut free = Vec::new();
        self.instance_query_calls |= self.g_free(g, &mut free, 0, instance)?;
        free.retain(|&s| s < first_slot);
        let query = self.push(Node::Enabled {
            g,
            free: free.into(),
            initial: init,
        })?;
        if !init {
            return Ok(query);
        }
        // One evaluation of an initial predicate asks about several states:
        // what the action caches about the state is good for one query. A
        // `LET` value of an enclosing scope is reset with that scope, and a
        // capture of the enclosing function is bound by its caller.
        let captures = self.lifts.last().map_or(&[][..], |l| &l.caps);
        let reset: Vec<u32> = (first_slot..self.next_slot)
            .filter(|slot| {
                !self.reset_stack.iter().any(|list| list.contains(slot))
                    && !captures.iter().any(|c| c.2 == *slot)
            })
            .collect();
        if reset.is_empty() {
            return Ok(query);
        }
        self.push(Node::Scope {
            reset: reset.into(),
            body: query,
        })
    }

    /// Whether the `LET` scope `owner` is around the `ENABLED` query of an
    /// initial predicate that is being compiled.
    fn queried(&self, owner: usize) -> bool {
        self.init_query
            .is_some_and(|q| q.frame == self.frame && owner < q.scopes)
    }

    /// The effects of each expression when the definitions that start-up gave
    /// a value are those values, which is how the plan reads them; empty
    /// where that changes nothing.
    fn effects_after_startup(&mut self) -> Vec<dive_ir::Effects> {
        use dive_ir::Effects;
        let changes = Effects::IMPURE
            .union(Effects::LIVE_TLCGET)
            .union(Effects::READS_LEVEL);
        let known: Vec<DefId> = self
            .h
            .precomputed
            .keys()
            .chain(self.fallback.keys())
            .copied()
            .filter(|d| {
                self.ir.def(*d).effects.intersects(changes) && !self.h.redirects.contains_key(d)
            })
            .collect();
        let fixed: std::collections::BTreeSet<DefId> = known
            .into_iter()
            .filter(|&d| matches!(self.precomputed(d), Ok(Some(_))))
            .collect();
        if fixed.is_empty() {
            return Vec::new();
        }
        self.ir.effects_with_fixed_definitions(&fixed)
    }

    /// Whether `body`, the value of `source` bound outside an `ENABLED` query
    /// of an initial predicate, has another value in the query because it
    /// reads `TLCGet("level")`: 0 in the predicate, 1 in the query. TLC
    /// evaluates a lazy value again in the query.
    ///
    /// # Errors
    /// Refuses a value that reads the level and has another effect, which
    /// the query would repeat.
    fn level_differs(&self, body: P, source: ExprId) -> Result<bool, Error> {
        let effects = self
            .startup_effects
            .as_ref()
            .and_then(|effects| effects.get(source.index()).copied())
            .unwrap_or(self.ir.node(source).effects);
        // A call can hide the read, and an effect beside it.
        let calls = self.info[body as usize].calls;
        let called = self.reaches(body);
        let hidden = calls
            && (called.level
                || effects.intersects(dive_ir::Effects::READS_LEVEL.union(dive_ir::Effects::OPEN)));
        let (level, other) = self.level_effects(body);
        if !hidden && !level {
            return Ok(false);
        }
        let other = other || called.other || effects.intersects(dive_ir::Effects::IMPURE);
        if other || calls && level {
            return Err(Error::unsupported(LEVEL_IN_QUERY));
        }
        Ok(true)
    }

    /// What evaluating `p` can do, by the compiled plan: the bodies of the
    /// functions it calls are searched, those of its `ENABLED` queries are
    /// not. A function still being compiled can do what its definition can.
    fn reaches(&self, p: P) -> Reached {
        use dive_ir::Effects;
        let mut reached = Reached::default();
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![p];
        while let Some(p) = todo.pop() {
            let info = &self.info[p as usize];
            if !(info.effect || info.calls) || !seen.insert(p) {
                continue;
            }
            match self.code.nodes.get(p as usize) {
                Some(Node::Lib { op, args, .. }) if crate::stdlib::effectful(*op) => {
                    let read = *op == StdOp::TlcTLCGet
                        && args.iter().all(|key| self.level_keys.contains(key));
                    reached.level |= read;
                    reached.other |= !read;
                }
                Some(Node::Call { fun, .. }) if self.open_funs.contains(fun) => {
                    let effects = self
                        .lifts
                        .iter()
                        .find(|l| l.fun == *fun)
                        .map_or(Effects::OPEN.union(Effects::IMPURE), |l| {
                            self.ir.def(l.def).effects
                        });
                    reached.level |= effects.intersects(Effects::READS_LEVEL.union(Effects::OPEN));
                    reached.other |= effects.intersects(Effects::IMPURE);
                    reached.query |= effects.intersects(Effects::USES_ENABLED.union(Effects::OPEN));
                }
                Some(Node::Call { fun, .. }) => {
                    todo.extend(self.code.funs.get(*fun as usize).map(|f| f.body));
                }
                Some(Node::Enabled { .. } | Node::Composition { .. }) => reached.query = true,
                _ => {}
            }
            if let Some(node) = self.code.nodes.get(p as usize) {
                push_operands(node, &mut todo);
            }
        }
        reached
    }

    /// Refuses the recursive call `call` in an initial predicate when one of
    /// its first `params` arguments reads `TLCGet("level")` and the function
    /// can ask `ENABLED`. The core evaluates an argument at the call, where
    /// the level is 0. TLC evaluates it in the query, where it is 1.
    fn level_argument(&self, call: P, params: usize) -> Result<(), Error> {
        if !self.init_mode || !self.effects.level {
            return Ok(());
        }
        let Some(Node::Call { args, .. }) = self.code.nodes.get(call as usize) else {
            return Ok(());
        };
        if args.iter().take(params).any(|&a| self.reaches(a).level) && self.reaches(call).query {
            return Err(Error::unsupported(LEVEL_IN_QUERY));
        }
        Ok(())
    }

    /// Whether `TLCGet("level")` stands in `p`, and whether another effect
    /// does, a nested query with one among them. The bodies of the functions
    /// `p` calls are not searched.
    fn level_effects(&self, p: P) -> (bool, bool) {
        let (mut level, mut other) = (false, false);
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![p];
        while let Some(p) = todo.pop() {
            if !self.info[p as usize].effect || !seen.insert(p) {
                continue;
            }
            match self.code.nodes.get(p as usize) {
                Some(Node::Lib { op, args, .. }) if crate::stdlib::effectful(*op) => {
                    let read = *op == StdOp::TlcTLCGet
                        && args.iter().all(|key| self.level_keys.contains(key));
                    level |= read;
                    other |= !read;
                }
                Some(node) => {
                    let from = todo.len();
                    push_operands(node, &mut todo);
                    other |= !todo[from..].iter().any(|&p| self.info[p as usize].effect);
                }
                None => other = true,
            }
        }
        (level, other)
    }

    /// The copy an `ENABLED` query of an initial predicate takes of `outer`,
    /// an argument bound to the thunk `slot` of `body`:
    /// `None` outside such a query, for a value bound inside it, and where
    /// the query reads the same value ([`Self::level_differs`]).
    fn query_value(
        &mut self,
        outer: (usize, usize),
        (slot, body): (u32, P),
        source: ExprId,
        compile: impl FnOnce(&mut Self) -> Result<P, Error>,
    ) -> Result<Option<P>, Error> {
        if self.init_mode
            || !self
                .init_query
                .is_some_and(|q| q.frame == self.frame && slot < q.first_slot)
        {
            return Ok(None);
        }
        let (slot, body) = if let Some(&copy) = self.query_values.get(&outer) {
            copy
        } else {
            if !self.level_differs(body, source)? {
                return Ok(None);
            }
            let body = compile(self)?;
            let slot = self.alloc();
            // `Self::enabled` resets the query's slots.
            let body = self.keep_filters(body, &mut Vec::new())?;
            self.query_values.insert(outer, (slot, body));
            (slot, body)
        };
        self.push(Node::Lazy { slot, body }).map(Some)
    }

    /// Whether `p`, bound outside an `ENABLED` query of an initial predicate
    /// that is being compiled, may read the state being built. An initial
    /// predicate reads that state as the successor, and the query's action
    /// as the current state, so the action compiles the expression again.
    fn built(&self, p: P) -> bool {
        self.init_query.is_some() && !self.init_mode && self.info[p as usize].primed != 0
    }

    /// Whether the variables that the query binds are variables of the root
    /// module, no two the same: `n'` in the query is then the instance's own
    /// next state and nothing else, whatever the specification holds elsewhere
    /// ([`Ir::question`]).
    fn own_successors(
        &mut self,
        action: ExprId,
        sub: Option<ExprId>,
        env: usize,
    ) -> Result<bool, Error> {
        let asked: Vec<ExprId> = std::iter::once(action).chain(sub).collect();
        let Some(question) = self.ir.question(&asked, Some(self.envs[env].def)) else {
            return Ok(false);
        };
        for &(def, slot) in &question.parameters {
            if !self.constant_argument(env, def, slot.index()) {
                return Ok(false);
            }
        }
        let mut own: std::collections::BTreeSet<usize> =
            question.vars.iter().map(|var| var.index()).collect();
        for decl in question.reads {
            if !self.ir.decl(decl).variable {
                // A source constant is constant-level, as is what it stands for.
                continue;
            }
            let Some(Ok((value, outer, depth))) = self.subst_expr(decl) else {
                return Ok(false);
            };
            let target = self.outside(depth, |c| c.target(value, outer, true))?;
            if !target.is_some_and(|var| own.insert(usize::from(var))) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the parameter `slot` of `def`, around `env`, holds a value or a
    /// constant expression.
    fn constant_argument(&self, env: usize, def: DefId, slot: usize) -> bool {
        let Some(mut env) = self.find_env(env, def) else {
            return false;
        };
        let mut slot = slot;
        loop {
            match self.envs[env].slots.get(slot) {
                Some(Sb::Value(_) | Sb::Flat(_)) => return true,
                Some(&Sb::Enclosing { env: e, slot: s }) => (env, slot) = (e, s),
                Some(&Sb::Arg { expr, env: e, .. }) => {
                    let Expr::Local(local) = self.ir.node(expr).expr else {
                        return self.ir.constant_tree(expr);
                    };
                    let Ok(frame) = self.frame_env(e, local.up) else {
                        return false;
                    };
                    (env, slot) = (frame, local.slot.index());
                }
                _ => return false,
            }
        }
    }

    /// Proves that each hidden variable has its own slot. The query
    /// assigns a fresh successor, preserving the caller's current values.
    fn enabled_substs(
        &mut self,
        action: ExprId,
        sub: Option<ExprId>,
        env: usize,
    ) -> Result<(), Error> {
        if self.substs.is_empty() {
            return Ok(());
        }
        // Configuration operator overrides bypass SANY's level constraint
        // on source INSTANCE constant/operator parameters. Their captured
        // state and cutoff behavior needs a separate proof before admission.
        let stateful_config = self.h.constants.iter().flatten().any(|binding| {
            matches!(binding, ConstBinding::Def(d) if self.ir.def(self.redirect(*d)).level != Level::Constant)
        }) || self.h.redirects.values().any(|&d| self.ir.def(d).level != Level::Constant);
        if stateful_config {
            return Err(Error::unsupported(
                "ENABLED in an INSTANCE with a state-dependent configured operator (M1 core)",
            ));
        }
        if self.m.heap.store().semantics().hidden_queries == crate::store::HiddenQueries::Fresh
            && self.own_successors(action, sub, env)?
        {
            return Ok(());
        }
        for subst in self.substs.clone() {
            let decl = self.ir.decl(subst.decl);
            if !decl.variable {
                // Source constant/operator actuals are level zero, including
                // formal forwarding. Configuration bypasses were refused above.
                // Query effects and unknown calls are checked after generation.
                continue;
            }
            let root = self
                .ir
                .vars()
                .iter()
                .position(|&root| self.ir.decl(root).name == decl.name);
            let Some(root) = root else {
                return Err(Error::unsupported(
                    "ENABLED with a hidden INSTANCE variable (B2, B3, B4; M1 core)",
                ));
            };
            let target = match subst.value {
                Ok(Arg::Expr { expr, .. }) => {
                    self.outside(subst.depth, |c| c.target(expr, subst.env, true))?
                }
                Ok(Arg::Op { .. }) | Err(_) => None,
            };
            if target.map(usize::from) != Some(root) {
                return Err(Error::unsupported(
                    "ENABLED with a nonidentity INSTANCE variable substitution (B3; M1 core)",
                ));
            }
        }
        Ok(())
    }

    /// The free slots of the value nodes a generator node reads, its own
    /// binders included (the caller drops the slots the action allocated).
    /// In an instance query, refuses value nodes with effects or nested
    /// queries and returns whether any reads a compiled call, whose body the
    /// caller checks once the whole plan is compiled.
    #[allow(clippy::too_many_lines, reason = "one arm per generator rule")]
    fn g_free(&self, g: G, out: &mut Vec<u32>, depth: u32, instance: bool) -> Result<bool, Error> {
        if depth > 10_000 {
            return Err(Error::unsupported("an action nested too deeply (M1 core)"));
        }
        let mut unproved = false;
        let mut calls = false;
        let mut inner = false;
        let mut p = |p: P, out: &mut Vec<u32>| {
            if let Some(i) = self.info.get(p as usize) {
                union(out, &i.free);
                unproved |= instance && (i.effect || i.nested_query);
                calls |= instance && i.calls;
            }
        };
        let unch = |items: &[crate::plan::Unch],
                    out: &mut Vec<u32>,
                    p: &mut dyn FnMut(P, &mut Vec<u32>)| {
            for u in items {
                if let crate::plan::Unch::Verify(x) = u {
                    p(*x, out);
                }
            }
        };
        let Some(node) = self.code.gnodes.get(g as usize) else {
            return Err(Error::internal("generator node out of range"));
        };
        match node {
            GNode::Composition { first, then, .. } => {
                inner |= self.g_free(*first, out, depth + 1, instance)?;
                inner |= self.g_free(*then, out, depth + 1, instance)?;
            }
            GNode::Conj(items) | GNode::LabelArm(items, _) => {
                for &(g, x) in items {
                    p(x, out);
                    inner |= self.g_free(g, out, depth + 1, instance)?;
                }
            }
            GNode::Disj(gs) => {
                for &g in gs {
                    inner |= self.g_free(g, out, depth + 1, instance)?;
                }
            }
            GNode::Exists {
                binds,
                body,
                body_p,
            }
            | GNode::Forall {
                binds,
                body,
                body_p,
            } => {
                for b in binds {
                    p(b.domain, out);
                }
                p(*body_p, out);
                inner |= self.g_free(*body, out, depth + 1, instance)?;
            }
            GNode::If { cond, then, other } => {
                p(*cond, out);
                inner |= self.g_free(*then, out, depth + 1, instance)?;
                inner |= self.g_free(*other, out, depth + 1, instance)?;
            }
            GNode::Case { arms, other } => {
                for &(c, g) in arms {
                    p(c, out);
                    inner |= self.g_free(g, out, depth + 1, instance)?;
                }
                if let Some(o) = other {
                    inner |= self.g_free(*o, out, depth + 1, instance)?;
                }
            }
            GNode::LateTarget { arms, other, .. } => {
                for &g in arms.iter().chain([other]) {
                    inner |= self.g_free(g, out, depth + 1, instance)?;
                }
            }
            GNode::Implies { lhs, rhs } => {
                p(*lhs, out);
                inner |= self.g_free(*rhs, out, depth + 1, instance)?;
            }
            GNode::Assign { rhs, .. } => p(*rhs, out),
            GNode::AssignIn { set, .. } | GNode::AssignInRaw { set, .. } => p(*set, out),
            GNode::Unchanged(items) => unch(items, out, &mut p),
            GNode::StepBox { action, vars } => {
                unch(vars, out, &mut p);
                inner |= self.g_free(*action, out, depth + 1, instance)?;
            }
            GNode::StepAngle { action, same, .. } => {
                p(*same, out);
                inner |= self.g_free(*action, out, depth + 1, instance)?;
            }
            GNode::FcnAction { binds, arg, body } => {
                for b in binds {
                    p(b.domain, out);
                }
                p(*arg, out);
                inner |= self.g_free(*body, out, depth + 1, instance)?;
            }
            GNode::Scope { reset, body } => {
                union(out, reset);
                inner |= self.g_free(*body, out, depth + 1, instance)?;
            }
            GNode::Guard(x)
            | GNode::LabelGuard(x, _)
            | GNode::LateAction { value: x, .. }
            | GNode::Call(x) => p(*x, out),
        }
        if unproved {
            return Err(Error::unsupported(
                "ENABLED in an INSTANCE with effects or recursive/nested calls (M1 core)",
            ));
        }
        Ok(calls || inner)
    }

    fn konst(&mut self, h: Handle) -> Result<P, Error> {
        self.push(Node::Const(h))
    }

    fn gpush(&mut self, g: GNode) -> Result<G, Error> {
        self.step()?;
        let id = G::try_from(self.code.gnodes.len())
            .map_err(|_| Error::unsupported("a plan of more than 2^32 action nodes"))?;
        if let Some(map) = &mut self.code.source_map {
            map.generators.push(self.debug_current);
        }
        self.code.gnodes.push(g);
        Ok(id)
    }

    fn string(&mut self, s: &str) -> Result<Handle, Error> {
        self.m.heap.string(s)
    }

    fn is_trivial(&self, p: P) -> bool {
        matches!(
            self.code.nodes.get(p as usize),
            Some(Node::Const(_) | Node::Slot(_) | Node::Var(_) | Node::Primed(_))
        )
    }

    /// A memo site for a body, if it is eligible.
    fn site(&mut self, name: String, p: P) -> Result<Option<P>, Error> {
        if !self.opts.memo || self.init_mode {
            return Ok(None);
        }
        let Some(info) = self.info.get(p as usize) else {
            return Ok(None);
        };
        if info.primed != 0
            || info.effect
            || matches!(self.code.nodes.get(p as usize), Some(Node::Const(_)))
        {
            return Ok(None);
        }
        #[allow(clippy::cast_possible_truncation, reason = "at most 64 variables")]
        let vars: Vec<u16> = (0..64u16)
            .filter(|&v| info.vars & (1u64 << v) != 0)
            .take(MAX_KEY + 1)
            .collect();
        let slots = info.free.clone();
        if vars.len() + slots.len() > MAX_KEY || (vars.is_empty() && slots.is_empty()) {
            return Ok(None);
        }
        #[allow(clippy::cast_possible_truncation, reason = "bounded")]
        let site = self.code.sites.len() as u32;
        self.code.sites.push(MemoSite {
            row_input: false,
            name: name.clone(),
            vars: vars.into(),
            slots: slots.into(),
            primed: Box::new([]),
            step: false,
            candidate: false,
        });
        self.site_names.push(name);
        Ok(Some(self.push(Node::Memo { site, body: p })?))
    }

    // ------------------------------------------------------------------
    // Roles
    // ------------------------------------------------------------------

    /// Binds the `LET` values of a role's frame that splitting left unbound
    /// (the role sits inside their `LET`): lazy values, as TLC's
    /// `getActions` binds them, forced at most once per evaluation of the
    /// action (its frame starts empty).
    /// `bound` are the values that splitting bound in this frame, and
    /// `outer` in those around it.
    fn bind_role_lets(&mut self, env: usize, def: DefId, bound: &[(Slot, Value)], outer: &Around) {
        let owner = self.reset_stack.len().saturating_sub(1);
        let origin = self.origin();
        for (i, info) in self.ir.def(def).frame.iter().enumerate() {
            let dive_ir::SlotKind::LetValue(d) = info.kind else {
                continue;
            };
            if let Some(s @ Sb::Unset) = self.envs[env].slots.get_mut(i) {
                if (self.ir.def(d).effects).intersects(dive_ir::Effects::IMPURE) {
                    // Lowering numbers what is bound around a `LET` first.
                    let mut around = outer.clone();
                    for (slot, value) in bound.iter().filter(|(slot, _)| slot.index() < i) {
                        around.push((def, *slot, value.clone()));
                    }
                    self.split_lets.insert((env, i), around);
                }
                *s = Sb::LetVal {
                    def: d,
                    env,
                    thunk: None,
                    by_name: None,
                    initial: None,
                    owner,
                    origin,
                };
            }
        }
    }

    /// That a role's [`Role::outer`] frames are the lexical chain of its
    /// definition: each one the parent of the next, from a top-level
    /// definition.
    fn check_role_frames(&self, r: &Role) -> Result<(), Error> {
        let mut def = r.def;
        for (outer, _) in r.outer.iter().rev() {
            match self.ir.def(def).scope {
                DefScope::Local { parent } | DefScope::Inline { parent } if parent == *outer => {}
                _ => return Err(Error::internal("a role's frames are not its lexical chain")),
            }
            def = *outer;
        }
        if self.ir.def(def).depth != 0 {
            return Err(Error::unsupported(
                "a role inside a LET or LAMBDA (M0 core)",
            ));
        }
        Ok(())
    }

    /// Restore operator actuals in their lexical frames. Standard
    /// comparisons have no captured environment of their own.
    fn bind_comparisons(
        &mut self,
        env: usize,
        frame: DefId,
        substs: &[RoleSubst],
    ) -> Result<(), Error> {
        for subst in substs {
            if let RoleSubst::Comparison { def, slot, op } = subst
                && *def == frame
            {
                if self
                    .ir
                    .def(frame)
                    .params
                    .get(slot.index())
                    .is_none_or(|param| param.arity != 2)
                    || self.h.std_redirects.contains_key(op)
                {
                    return Err(Error::unsupported(
                        "a redirected or nonbinary split comparison",
                    ));
                }
                let Some(binding @ Sb::Unset) = self.envs[env].slots.get_mut(slot.index()) else {
                    return Err(Error::internal(
                        "a missing or already bound split comparison slot",
                    ));
                };
                *binding = Sb::OpArg {
                    op: OpRef::Std(*op),
                    env,
                };
            }
        }
        Ok(())
    }

    /// Only split action parameters can use closed source expressions in place
    /// of evaluated slots. Other bindings always get flat presets.
    fn bind_role_slots(
        &mut self,
        env: usize,
        slots: &[(Slot, Value)],
        split: bool,
        preset: &mut Vec<(u32, Handle)>,
    ) -> Result<(), Error> {
        let def = self.envs[env].def;
        for (slot, v) in slots {
            if split && matches!(v, Value::Set(s) if s.exceeds_startup_enumeration(self.h.ctx)) {
                if slot.index() < self.ir.def(def).params.len()
                    && let Some(source) = self.split_binding(v, preset)?
                    && let Some(binding) = self.envs[env].slots.get_mut(slot.index())
                {
                    *binding = source;
                    continue;
                }
                return Err(Error::unsupported(
                    "a large deferred split argument without a pure constant binding (core)",
                ));
            }
            let h = self.convert(v)?;
            if self.fixed_slots {
                self.bind(env, slot.index(), Sb::Value(h));
                continue;
            }
            let flat = self.alloc();
            if let Some(s) = self.envs[env].slots.get_mut(slot.index()) {
                *s = Sb::Flat(flat);
            }
            preset.push((flat, h));
        }
        Ok(())
    }

    fn role_env(&mut self, r: &Role, split: bool) -> Result<(usize, Vec<(u32, Handle)>), Error> {
        self.next_slot = 0;
        self.new_frame();
        self.role_env_after(r, split)
    }

    /// [`Self::role_env`] for a role compiled into the same frame as the
    /// previous one: its slots follow the previous role's.
    fn role_env_after(
        &mut self,
        r: &Role,
        split: bool,
    ) -> Result<(usize, Vec<(u32, Handle)>), Error> {
        self.reset_stack.clear();
        self.def_cache.clear();
        self.at_stack.clear();
        self.role_name.clone_from(&r.name);
        self.check_role_frames(r)?;
        // The frames around a role inlined from a `LET` operator or
        // `LAMBDA` come first, so that its body reads their slots and `LET`
        // values, and calls their other `LET` operators, as where splitting
        // found it.
        let mut parent = None;
        let mut frames = Vec::with_capacity(r.outer.len() + 1);
        let mut preset = Vec::new();
        for (def, slots) in r
            .outer
            .iter()
            .map(|(def, slots)| (*def, slots))
            .chain(std::iter::once((r.def, &r.slots)))
        {
            let env = self.new_env(def, parent);
            self.bind_role_slots(env, slots, split, &mut preset)?;
            self.bind_comparisons(env, def, &r.substs)?;
            frames.push((env, def, slots));
            parent = Some(env);
        }
        let env = parent.ok_or_else(|| Error::internal("a role without a frame"))?;
        self.reset_stack.push(Vec::new());
        let mut outer = Around::new();
        for &(frame, def, slots) in &frames {
            self.bind_role_lets(frame, def, slots, &outer);
            outer.extend(slots.iter().map(|(slot, v)| (def, *slot, v.clone())));
        }
        // Substitutions around the role, outermost first: values are evaluated
        // by name in their own frame, under the substitutions outside their
        // instance (TLC's generator binds them uncached: B5).
        self.substs.clear();
        for rs in &r.substs {
            let mut entry = match rs {
                RoleSubst::Comparison { .. } => continue,
                RoleSubst::Argument { def, slot, value } => {
                    let Some(&(frame, ..)) = frames.iter().find(|(_, d, _)| d == def) else {
                        return Err(Error::internal("a split argument outside its frames"));
                    };
                    self.bind_role_argument(frame, *slot, value, &mut preset)?;
                    continue;
                }
                RoleSubst::Operator { decl, op, frame } => {
                    let env = match frame {
                        Some(body) => self.substituted_env(body, &mut preset)?,
                        None => env,
                    };
                    SubstEntry {
                        id: self.subst_id(),
                        decl: *decl,
                        bound: 0,
                        value: Ok(Arg::Op {
                            op: op.clone(),
                            // The operators of a constant declaration are
                            // constant.
                            level: dive_ir::Level::Constant,
                        }),
                        env,
                        how: ArgHow::ByName,
                        depth: 0,
                        origin: self.origin(),
                    }
                }
                RoleSubst::Value { decl, value } => {
                    let h = self.convert(value)?;
                    let p = self.konst(h)?;
                    SubstEntry {
                        id: self.subst_id(),
                        decl: *decl,
                        bound: 0,
                        value: Err(p),
                        env,
                        how: ArgHow::Alias(p),
                        depth: 0,
                        origin: self.origin(),
                    }
                }
                RoleSubst::Expr { decl, value, outer } => {
                    if *outer > self.substs.len() {
                        return Err(Error::internal("a role substitution before its instance"));
                    }
                    let senv = self.substituted_env(value, &mut preset)?;
                    SubstEntry {
                        id: self.subst_id(),
                        decl: *decl,
                        bound: 0,
                        value: Ok(Arg::Expr {
                            expr: value.expr,
                            pass: dive_ir::Pass::Lazy,
                        }),
                        env: senv,
                        how: ArgHow::ByName,
                        depth: *outer,
                        origin: self.origin(),
                    }
                }
            };
            entry.bound = self.role_bound(&entry.value, entry.env);
            self.substs.push(entry);
        }
        Ok((env, preset))
    }

    /// The frame that a role's substitution `value` was written in.
    fn substituted_env(
        &mut self,
        value: &RoleArg,
        preset: &mut Vec<(u32, Handle)>,
    ) -> Result<usize, Error> {
        if self.ir.def(value.def).depth != 0 {
            return Err(Error::unsupported(
                "an INSTANCE substitution inside a LET or LAMBDA (M1 core)",
            ));
        }
        self.role_arg_env(value, preset)
    }

    /// The frame that `value` was written in.
    fn role_arg_env(
        &mut self,
        value: &RoleArg,
        preset: &mut Vec<(u32, Handle)>,
    ) -> Result<usize, Error> {
        let env = self.new_env(value.def, None);
        self.bind_role_slots(env, &value.slots, false, preset)?;
        for (slot, value) in &value.args {
            self.bind_role_argument(env, *slot, value, preset)?;
        }
        self.bind_role_lets(env, value.def, &value.slots, &Around::new());
        Ok(env)
    }

    /// Binds `slot` of `env` to an expression evaluated by name in the frame
    /// it was written in, as a call binds one.
    fn bind_role_argument(
        &mut self,
        env: usize,
        slot: Slot,
        value: &RoleArg,
        preset: &mut Vec<(u32, Handle)>,
    ) -> Result<(), Error> {
        if self.ir.def(value.def).depth != 0 {
            return Err(Error::unsupported(
                "an argument written inside a LET or LAMBDA of a split property (core)",
            ));
        }
        let caller = self.role_arg_env(value, preset)?;
        let Some(binding @ Sb::Unset) = self.envs[env].slots.get_mut(slot.index()) else {
            return Err(Error::internal("a missing or already bound split argument"));
        };
        *binding = Sb::Arg {
            expr: value.expr,
            env: caller,
            how: ArgHow::ByName,
        };
        Ok(())
    }

    fn action(&mut self, r: &Role, init: bool) -> Result<Action, Error> {
        self.init_mode = init;
        let (env, preset) = self.role_env(r, !init)?;
        let g = self.g(r.expr, env)?;
        Ok(Action {
            name: r.name.clone(),
            g,
            frame: self.next_slot,
            preset,
        })
    }

    /// The initial predicates, conjoined left to right into one action
    /// named after the first.
    fn init_action(&mut self, roles: &[Role]) -> Result<Action, Error> {
        let [first, rest @ ..] = roles else {
            return Err(Error::internal("no initial predicate"));
        };
        if rest.is_empty() {
            return self.action(first, true);
        }
        self.init_mode = true;
        let mut items = Vec::with_capacity(roles.len());
        let mut presets = Vec::new();
        for (i, r) in roles.iter().enumerate() {
            let (env, preset) = if i == 0 {
                self.role_env(r, false)?
            } else {
                self.role_env_after(r, false)?
            };
            presets.extend(preset);
            let g = self.g(r.expr, env)?;
            let p = self.p(r.expr, env, Mode::Plain)?;
            items.push((g, p));
        }
        let g = self.gpush(GNode::Conj(items.into()))?;
        Ok(Action {
            name: first.name.clone(),
            g,
            frame: self.next_slot,
            preset: presets,
        })
    }

    fn check(&mut self, r: &Role) -> Result<Check, Error> {
        self.init_mode = false;
        // The parameters of a check, such as those of one copy of a property
        // `\A i \in S : P(i)`, have one value for the whole run, so they are
        // constants of the compiled check. An optional atom's are installed
        // by its caller.
        self.fixed_slots = self.bound_preset.is_none();
        let bound = self.role_env(r, false);
        self.fixed_slots = false;
        let (env, preset) = bound?;
        if let Some(bound) = &mut self.bound_preset {
            bound.extend(preset);
        }
        let replaced = !self.step && self.names_successor(r.expr);
        let mut parts = Vec::new();
        self.conjuncts(r.expr, env, &mut parts)?;
        let mut conjuncts = Vec::new();
        for (k, (e, env)) in parts.into_iter().enumerate() {
            let p = self.p(e, env, Mode::Plain)?;
            // Only what can get to the primed variable is evaluated in full
            // (#3133). A value bound around the role, as a substitution, is
            // not part of `e`: it shows in the node, unless a call hides it.
            let hidden = {
                let info = &self.info[p as usize];
                info.primed != 0 || info.calls && !(r.substs.is_empty() && r.outer.is_empty())
            };
            if replaced && (hidden || self.names_successor(e)) {
                conjuncts.push(Conjunct {
                    p: self.push(Node::StateOnly(p))?,
                    reads: u64::MAX,
                    skippable: false,
                    site: None,
                });
                continue;
            }
            let info = self.info[p as usize].clone();
            let skippable = info.free.is_empty() && info.primed == 0 && !info.effect;
            let reads = info.vars;
            let (p, site) = match self.site(format!("{}#{k}", r.name), p)? {
                Some(m) => {
                    let site = match self.code.nodes.get(m as usize) {
                        Some(Node::Memo { site, .. }) => Some(*site),
                        _ => None,
                    };
                    (m, site)
                }
                None => (p, None),
            };
            conjuncts.push(Conjunct {
                p,
                reads,
                skippable,
                site,
            });
        }
        Ok(Check {
            name: r.name.clone(),
            conjuncts,
            frame: self.next_slot,
        })
    }

    /// Retain the leading operands whose destination reads are inside the mask. In a false existential every witness
    /// failed this prefix. The ordinary body therefore demanded exactly the
    /// same values, in the same order, for each witness. A true prefix or
    /// any error provides no conclusion about the original.
    fn necessary_guard(&mut self, p: P, depth: usize, mask: u64) -> Result<Option<P>, Error> {
        // One extra node per level at most. Guard construction is optional
        // and must leave the ordinary bound test within its inlining limit.
        if depth > MAX_GUARD_DEPTH
            || (depth == 0 && self.code.nodes.len() > MAX_NODES - MAX_GUARD_DEPTH - 1)
        {
            return Ok(None);
        }
        let fits = |p: P| {
            let info = &self.info[p as usize];
            (info.primed & !mask == 0 && !info.effect && !info.calls && !info.nested_query)
                || (info.nested_query && self.atom_source_reads(p).is_some())
        };
        if fits(p) {
            return Ok(Some(p));
        }
        let projected = match self.code.nodes[p as usize].clone() {
            Node::And(operands) => {
                let mut prefix = Vec::new();
                for &operand in &operands {
                    if fits(operand) {
                        prefix.push(operand);
                    } else {
                        prefix.extend(self.necessary_guard(operand, depth + 1, mask)?);
                        break;
                    }
                }
                if prefix.is_empty() {
                    return Ok(None);
                }
                Node::And(prefix.into())
            }
            // Only the action root may cache a weaker result. No other
            // operand can subsequently read its slot, and this fresh frame
            // has no preset value for it.
            Node::Lazy { slot, body } if depth == 0 && !self.preset_slot(slot) => {
                let Some(body) = self.necessary_guard(body, depth + 1, mask)? else {
                    return Ok(None);
                };
                Node::Lazy { slot, body }
            }
            Node::Scope { reset, body } => {
                let Some(body) = self.necessary_guard(body, depth + 1, mask)? else {
                    return Ok(None);
                };
                Node::Scope { reset, body }
            }
            Node::Quant {
                kind: Quant::Exists,
                binds,
                body,
            } if binds.iter().all(|bind| fits(bind.domain)) => {
                let Some(body) = self.necessary_guard(body, depth + 1, mask)? else {
                    return Ok(None);
                };
                Node::Quant {
                    kind: Quant::Exists,
                    binds,
                    body,
                }
            }
            _ => return Ok(None),
        };
        self.push(projected).map(Some)
    }

    // Follow only the prefix forms that necessary_guard can project.
    // A variable read by a later conjunct cannot justify skipping an earlier
    // failing evaluation. Unknown or wider supports use the ordinary test.
    fn first_destination(&self, p: P, depth: usize) -> Option<u64> {
        let info = &self.info[p as usize];
        if depth > MAX_GUARD_DEPTH
            || info.calls
            || info.effect
            || info.nested_query
            || info.primed == 0
        {
            return None;
        }
        if info.primed.is_power_of_two() {
            return Some(info.primed);
        }
        let next = match &self.code.nodes[p as usize] {
            Node::And(args) => *args.iter().find(|&&a| self.info[a as usize].primed != 0)?,
            Node::Scope { body, .. } => *body,
            Node::Lazy { slot, body } if depth == 0 && !self.preset_slot(*slot) => *body,
            Node::Quant {
                kind: Quant::Exists,
                binds,
                body,
            } if binds
                .iter()
                .all(|b| self.info[b.domain as usize].primed == 0) =>
            {
                *body
            }
            _ => return None,
        };
        self.first_destination(next, depth + 1)
    }

    fn preset_slot(&self, slot: u32) -> bool {
        self.bound_preset
            .as_ref()
            .is_some_and(|preset| preset.iter().any(|&(s, _)| s == slot))
    }

    fn bound_test(&mut self, r: &Role, test: BoundTest) -> Result<Check, Error> {
        if matches!(test, BoundTest::Predicate) {
            let check = self.step_check(r)?;
            self.bound_guards.state_reads = check.conjuncts.iter().try_fold(0, |reads, part| {
                self.atom_source_reads(part.p).map(|part| reads | part)
            });
            return Ok(check);
        }
        self.init_mode = false;
        let (env, preset) = self.role_env(r, false)?;
        if let Some(bound) = &mut self.bound_preset {
            bound.extend(preset);
        } else if !preset.is_empty() {
            return Err(Error::internal(
                "a bound atom outside bound-test compilation",
            ));
        }
        let p = match test {
            BoundTest::Enabled(sub) => {
                let p = self.enabled(Some(r.expr), sub, env, Mode::Plain)?;
                self.bound_guards.closed_enabled = self.closed_enabled(p);
                self.bound_guards.state_reads = self.enabled_atom_reads(p);
                self.bound_guards.enabled_prefix = self.enabled_prefix(p)?;
                p
            }
            BoundTest::Nonstuttering(sub) => {
                // Unlike ENABLED, the reference Nonstuttering wrapper evaluates
                // two ordinary scoped state values and then the action. It
                // creates no branch cutoff; retain actual substitutions in
                // both modes rather than applying ENABLED's identity proof.
                self.step = true;
                let (same, _, _) = self.changed_test(sub, env)?;
                let changed = self.push(Node::Not(same))?;
                let action = self.p(r.expr, env, Mode::Plain)?;
                self.step = false;
                let complete = self.push(Node::And([changed, action].into()))?;
                if self.with_target_guard && !self.m.heap.store().semantics().tlc_comparisons {
                    self.bound_guards.batch = self.action_batch(action, same);
                }
                // SameVars is total on the materialized physical row pairs
                // admitted by the native reader, absent a forced alias or
                // TLC's shape-sensitive comparisons. On an unchanged pair
                // the conjunction is false immediately; on a changed one the
                // action follows these three machine nodes.
                if !self.m.heap.store().semantics().tlc_comparisons
                    && let Node::SameVars { thunks, .. } = &self.code.nodes[same as usize]
                    && thunks.iter().all(|&slot| !self.preset_slot(slot))
                {
                    // Bound-test compilation disables folding, so the
                    // projected wrappers retain their ordinary fuel charges.
                    self.bound_guards.direct_stutter = true;
                    self.bound_guards.source = self.necessary_guard(action, 0, 0)?;
                    self.bound_guards.guard_reads = self
                        .bound_guards
                        .source
                        .and_then(|p| self.atom_source_reads(p));
                    if self.with_target_guard
                        && let Some(mask) = self.first_destination(action, 0)
                        && let Some(prefix) = self.necessary_guard(action, 0, mask)?
                        && self.info[prefix as usize].primed == mask
                        && self.info[prefix as usize]
                            .free
                            .iter()
                            .all(|&slot| self.preset_slot(slot))
                    {
                        self.bound_guards.unchanged =
                            Some((prefix, mask.trailing_zeros() as usize));
                    }
                }
                complete
            }
            BoundTest::Predicate => return Err(Error::internal("ordinary bound test dispatch")),
        };
        Ok(Check {
            name: r.name.clone(),
            conjuncts: vec![Conjunct {
                p,
                reads: u64::MAX,
                skippable: false,
                site: None,
            }],
            frame: self.next_slot,
        })
    }

    /// A step predicate: a check whose conjuncts are never skipped, since
    /// the parent-delta skip compares a state with its parent and a step
    /// predicate has no such parent.
    fn step_check(&mut self, r: &Role) -> Result<Check, Error> {
        self.step = true;
        let k = self.check(r);
        self.step = false;
        let mut k = k?;
        k.conjuncts.iter_mut().for_each(|j| j.skippable = false);
        Ok(k)
    }

    /// `VIEW`: one value-valued conjunct, the whole expression.
    fn view(&mut self, r: &Role) -> Result<Check, Error> {
        self.init_mode = false;
        let (env, preset) = self.role_env(r, false)?;
        if !preset.is_empty() {
            return Err(Error::unsupported("a VIEW with bound parameters (core)"));
        }
        let mut p = self.p(r.expr, env, Mode::Plain)?;
        let reads = self.info[p as usize].vars;
        if self.names_successor(r.expr) {
            p = self.push(Node::StateOnly(p))?;
        }
        Ok(Check {
            name: r.name.clone(),
            conjuncts: vec![Conjunct {
                p,
                reads,
                skippable: false,
                site: None,
            }],
            frame: self.next_slot,
        })
    }

    /// Whether evaluating the expression at `root`, outside of an `ENABLED`,
    /// can get to a primed variable. The level of a state predicate says it
    /// cannot, but the configuration can put an action in place of a
    /// constant or a definition, which no level check sees.
    fn names_successor(&self, root: ExprId) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut entered = std::collections::HashSet::new();
        let mut stack = vec![root];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let node = self.ir.expr(e);
            let mut used = Vec::new();
            match node {
                Expr::Var { primed: true, .. }
                | Expr::SubstRef { primed: true, .. }
                | Expr::Prime(_)
                | Expr::Unchanged(_)
                | Expr::StepBox { .. }
                | Expr::StepAngle { .. } => return true,
                Expr::Enabled(_) => continue,
                Expr::Def(d) => used.push(*d),
                Expr::Let { defs, .. } => used.extend(defs.iter().copied()),
                Expr::Const(c) => used.extend(self.constant_definition(*c)),
                _ => {}
            }
            for op in node.op_refs() {
                match op {
                    OpRef::Def(d) => used.push(*d),
                    OpRef::Const(c) => used.extend(self.constant_definition(*c)),
                    OpRef::Std(s) => used.extend(self.h.std_redirects.get(s).copied()),
                    _ => {}
                }
            }
            for d in used {
                let d = self.redirect(d);
                if entered.insert(d) && self.ir.def(d).std.is_none() {
                    stack.push(self.ir.def(d).body);
                }
            }
            node.for_each_child(|child| stack.push(child));
        }
        false
    }

    /// The definition the configuration puts in place of a constant.
    fn constant_definition(&self, c: dive_ir::ConstId) -> Option<DefId> {
        match self.h.constants.get(c.index())?.as_ref()? {
            ConstBinding::Def(d) => Some(*d),
            ConstBinding::Value(_) => None,
        }
    }

    /// Flattens a conjunction, through zero-arity definitions, into its
    /// conjuncts in order.
    fn conjuncts(
        &mut self,
        e: ExprId,
        env: usize,
        out: &mut Vec<(ExprId, usize)>,
    ) -> Result<(), Error> {
        self.step()?;
        if let Some(d) = self.replacement(e) {
            let body = self.ir.def(d).body;
            let inner = self.new_env(d, None);
            return self.expand(inner, |c| c.conjuncts(body, inner, out));
        }
        match &self.ir.node(e).expr {
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => {
                for &i in items {
                    self.conjuncts(i, env, out)?;
                }
                Ok(())
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.conjuncts(*body, env, out),
            Expr::Def(d) => {
                let d = self.redirect(*d);
                let def = self.ir.def(d);
                if self.has_startup_value(d)
                    || def.std.is_some()
                    || def.recursive
                    || !def.params.is_empty()
                    || matches!(def.scope, DefScope::LetValue { .. })
                {
                    out.push((e, env));
                    return Ok(());
                }
                let parent = self.lexical_parent(d, env)?;
                let inner = self.new_env(d, parent);
                self.expand(inner, |c| c.conjuncts(def.body, inner, out))
            }
            _ => {
                out.push((e, env));
                Ok(())
            }
        }
    }

    // ------------------------------------------------------------------
    // Value compilation
    // ------------------------------------------------------------------

    /// Runs `compile` for an expression of frame `env`, refusing to expand a
    /// definition inside itself without end.
    fn expand<T>(
        &mut self,
        env: usize,
        compile: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        if !self.redirected || self.expanding.last() == Some(&env) {
            return compile(self);
        }
        let d = self.envs[env].def;
        let nested = self
            .expanding
            .iter()
            .filter(|&&outer| self.envs[outer].def == d)
            .count();
        if nested >= MAX_NESTED_EXPANSIONS && !self.ir.def(d).recursive {
            self.cycle.set(Some(d));
            return Err(Error::unsupported("a self-referential substitution"));
        }
        self.expanding.push(env);
        let result = compile(self);
        self.expanding.pop();
        result
    }

    fn p(&mut self, e: ExprId, env: usize, mode: Mode) -> Result<P, Error> {
        self.step()?;
        let Some(levels) = &mut self.levels else {
            return self.expand(env, |c| c.p_mapped(e, env, mode));
        };
        levels.push(Operands::default());
        let result = self.expand(env, |c| c.p_mapped(e, env, mode));
        let level = self.levels.as_mut().and_then(Vec::pop).unwrap_or_default();
        if let Ok(p) = result {
            self.keep_form(e, p, &level);
            if let Some(outer) = self.levels.as_mut().and_then(|levels| levels.last_mut()) {
                outer.parts.push((e, p));
            }
        }
        result
    }

    /// Keeps with the node `p` what is known of the form of `e`, which it was
    /// compiled from.
    fn keep_form(&mut self, e: ExprId, p: P, level: &Operands) {
        use crate::certain::Step;
        let form = dive_ir::certain::form(self.ir, &Configured(self), e);
        let source = crate::certain::Source {
            e,
            passes_on: dive_ir::certain::passes_on(self.ir, &Configured(self), e),
        };
        // Another expression already became this node, as the argument did
        // that a name stands for. Then both have to be proven.
        if self.code.certain.has(p) {
            self.code.certain.also(p, source, form != Form::MayFail);
            return;
        }
        let part = |e: ExprId| {
            level
                .parts
                .iter()
                .find(|part| part.0 == e)
                .map(|part| part.1)
        };
        let step = match form {
            Form::MayFail => Some(Step::MayFail),
            Form::Is(kind) => Some(Step::Is(kind)),
            Form::Read => Some(Step::Held),
            Form::Same => match (self.code.nodes.get(p as usize), &self.ir.node(e).expr) {
                (
                    Some(
                        Node::Lazy { body, .. }
                        | Node::Scope { body, .. }
                        | Node::Memo { body, .. }
                        | Node::Spec(body),
                    ),
                    _,
                ) => Some(Step::Wraps(*body)),
                (_, Expr::Local(_)) => Some(Step::Held),
                // A constant part may still have an answer.
                _ => Some(Step::MayFail),
            },
            Form::Of(rule, parts) => parts
                .into_iter()
                .map(part)
                .collect::<Option<Box<[P]>>>()
                .map(|parts| Step::Of(rule, parts)),
            Form::Each(binder, bounds, body) => {
                let mut slots = level.slots.as_slice();
                let mut domains = Vec::with_capacity(bounds.len());
                for bound in bounds {
                    let own = slots.split_at_checked(bound.vars.len());
                    let (Some((own, rest)), Some(domain)) = (own, bound.domain.and_then(part))
                    else {
                        break;
                    };
                    slots = rest;
                    domains.push((domain, own.into()));
                }
                part(body)
                    .filter(|_| domains.len() == bounds.len())
                    .map(|body| Step::Each(binder, domains.into(), body))
            }
            Form::Field(record, at) => part(record).map(|record| Step::Field(record, at)),
        };
        let step = step.unwrap_or(Step::MayFail);
        // `push_lazy` puts the node itself below another one.
        let mut below = p;
        let called = |code: &Code, p: P| {
            matches!(
                code.nodes.get(p as usize),
                Some(Node::Call { .. } | Node::Late { .. })
            )
        };
        while let Some(&Node::Spec(body)) = self.code.nodes.get(below as usize)
            && !self.code.certain.has(body)
        {
            let calls = called(&self.code, body);
            self.code.certain.keep(body, source, calls, step.clone());
            below = body;
        }
        let calls = called(&self.code, below);
        self.code.certain.keep(p, source, calls, step);
    }

    fn p_mapped(&mut self, e: ExprId, env: usize, mode: Mode) -> Result<P, Error> {
        if self.code.source_map.is_none() {
            return self.p_inner(e, env, mode);
        }
        let previous = self.debug_current;
        self.debug_current = self.debug_context(e, env)?;
        let result = self.p_inner(e, env, mode);
        self.debug_current = previous;
        result
    }

    #[allow(clippy::too_many_lines, reason = "one arm per expression kind")]
    fn p_inner(&mut self, e: ExprId, env: usize, mode: Mode) -> Result<P, Error> {
        let expr = &self.ir.node(e).expr;
        match expr {
            Expr::Bool(b) => self.konst(Handle::bool(*b)),
            Expr::Num(s) => {
                if self.m.heap.int_mode() == crate::int::IntMode::Tlc && s.parse::<i32>().is_err() {
                    // TLC rejects the numeral before checking starts.
                    return Err(Error::unsupported(format!(
                        "the numeral {s}, outside TLC's 32-bit integers (--compat=tlc)"
                    )));
                }
                let v = if let Some(h) = s.parse::<i64>().ok().and_then(Handle::int) {
                    h
                } else {
                    // Outside the inline range: a big integer constant.
                    let b = s
                        .parse::<num_bigint::BigInt>()
                        .map_err(|_| Error::unsupported(format!("the numeral {s}")))?;
                    let h = self.m.heap.int_from_big(&b);
                    let h = self.m.heap.intern_const(h);
                    self.m.heap.reset();
                    h?
                };
                self.konst(v)
            }
            Expr::Decimal { .. } => Err(Error::unsupported("decimal numbers")),
            Expr::Str(s) => {
                let h = self.string(s)?;
                self.konst(h)
            }
            Expr::Var { var, primed } => {
                #[allow(clippy::cast_possible_truncation, reason = "at most 64 variables")]
                let i = var.index() as u16;
                if self.init_mode {
                    if *primed || mode == Mode::Primed {
                        return Err(Error::unsupported(
                            "a primed variable in an initial predicate",
                        ));
                    }
                    return self.push(Node::Primed(i));
                }
                match (*primed, mode) {
                    (false, Mode::Plain) => self.push(Node::Var(i)),
                    (true, Mode::Plain) | (false, Mode::Primed) => self.push(Node::Primed(i)),
                    (true, Mode::Primed) => Err(Error::unsupported("a doubly primed variable")),
                }
            }
            Expr::Const(c) => self.const_expr(*c, env, mode),
            Expr::Local(r) => self.local(*r, env, mode),
            Expr::Def(d) => self.def_use(*d, env, mode),
            Expr::Apply { callee, args } => self.apply(callee, args, env, mode),
            Expr::Builtin { op, args } => self.builtin(*op, args, env, mode),
            Expr::Junction { kind, items, .. } => {
                let mut ps = Vec::with_capacity(items.len());
                for &i in items {
                    ps.push(self.p(i, env, mode)?);
                }
                match kind {
                    JunctionKind::And => self.push(Node::And(ps.clone().into())),
                    JunctionKind::Or => self.push(Node::Or(ps.clone().into())),
                }
            }
            Expr::Not(a) => {
                let a = self.p(*a, env, mode)?;
                self.push(Node::Not(a))
            }
            Expr::Implies(a, b) => {
                let a = self.p(*a, env, mode)?;
                let b = self.p(*b, env, mode)?;
                self.push(Node::Implies(a, b))
            }
            Expr::Equiv(a, b) => {
                let a = self.p(*a, env, mode)?;
                let b = self.p(*b, env, mode)?;
                self.push(Node::Equiv(a, b))
            }
            Expr::If { cond, then, other } => {
                let c = self.p(*cond, env, mode)?;
                let t = self.p(*then, env, mode)?;
                let o = self.p(*other, env, mode)?;
                self.push(Node::If(c, t, o))
            }
            Expr::Case { arms, other } => {
                let mut out = Vec::with_capacity(arms.len());
                for a in arms {
                    let g = self.p(a.guard, env, mode)?;
                    let v = self.p(a.value, env, mode)?;
                    out.push((g, v));
                }
                let o = match other {
                    Some(o) => Some(self.p(*o, env, mode)?),
                    None => None,
                };
                self.push(Node::Case(out.into(), o))
            }
            Expr::Quant { kind, bounds, body } => {
                if *kind == QuantKind::Choose
                    && !self.m.heap.store().semantics().tlc_comparisons
                    && let Some(equation) = self.ir.prefix_equation(bounds, *body)
                {
                    return self.prefix_function(equation, env, mode);
                }
                let kind = match kind {
                    QuantKind::Exists => Quant::Exists,
                    QuantKind::Forall => Quant::Forall,
                    QuantKind::Choose => Quant::Choose,
                };
                if bounds.iter().any(|bound| bound.domain.is_none()) {
                    let hint = self.ir.unbounded_hint(self.envs[env].def).map(Into::into);
                    return self.push(Node::Unbounded { kind, hint });
                }
                let (mut binds, saved) = self.binds(bounds, env, mode)?;
                let b = self.p(*body, env, mode);
                self.unbind_bounds(saved);
                let b = b?;
                if matches!(kind, Quant::Exists) {
                    self.eligible_subset(&mut binds, b)?;
                }
                self.push(Node::Quant {
                    kind,
                    binds: binds.into(),
                    body: b,
                })
            }
            Expr::SetFilter { bound, pred } => {
                let (mut binds, saved) = self.binds(std::slice::from_ref(bound), env, mode)?;
                let b = self.p(*pred, env, mode);
                self.unbind_bounds(saved);
                let b = b?;
                let bind = binds
                    .pop()
                    .ok_or_else(|| Error::internal("filter without a bound"))?;
                let subset = self.subset_rewrite(&bind, b)?;
                self.push_lazy(Node::Filter {
                    bind,
                    pred: b,
                    subset,
                })
            }
            Expr::SetMap { expr, bounds } => {
                let (binds, saved) = self.binds(bounds, env, mode)?;
                let b = self.p(*expr, env, mode);
                self.unbind_bounds(saved);
                let b = b?;
                self.push(Node::Map {
                    binds: binds.into(),
                    body: b,
                })
            }
            Expr::FcnCons { bounds, body } => {
                let (binds, saved) = self.binds(bounds, env, mode)?;
                let b = self.p(*body, env, mode);
                self.unbind_bounds(saved);
                let b = b?;
                self.push_lazy(Node::FcnCons {
                    binds: binds.into(),
                    body: b,
                })
            }
            Expr::RecFcn { bounds, .. } => self.rec_value(e, bounds, env, mode),
            Expr::SetEnum(items) => {
                let ps = self.ps(items, env, mode)?;
                self.push(Node::SetEnum(ps.into()))
            }
            Expr::Tuple(items) => {
                let ps = self.ps(items, env, mode)?;
                self.push(Node::Tuple(ps.into()))
            }
            Expr::Cartesian(items) => {
                let ps = self.ps(items, env, mode)?;
                self.push(Node::Product(ps.clone().into()))
            }
            Expr::Record(fields) | Expr::RecordSet(fields) => {
                let is_set = matches!(expr, Expr::RecordSet(_));
                let mut out = Vec::with_capacity(fields.len());
                for f in fields {
                    let name = self.string(&f.name)?;
                    let v = self.p(f.value, env, mode)?;
                    out.push((name, v));
                }
                out.sort_by(|a, b| self.m.heap.cmp(a.0, b.0));
                if out.windows(2).any(|w| w[0].0 == w[1].0) {
                    return Err(Error::unsupported("a record with a repeated field"));
                }
                if is_set {
                    if !self.init_mode {
                        return self.push(Node::RecSet(out.into(), Box::default()));
                    }
                    let mut order = Vec::with_capacity(fields.len());
                    for field in fields {
                        let name = self.string(&field.name)?;
                        let index = out
                            .binary_search_by(|f| self.m.heap.cmp(f.0, name))
                            .map_err(|_| Error::internal("missing record set field"))?;
                        order.push(index);
                    }
                    self.push(Node::RecSet(out.into(), order.into()))
                } else {
                    self.push(Node::Record(out.into()))
                }
            }
            Expr::FcnSet { domain, range } => {
                let d = self.p(*domain, env, mode)?;
                let r = self.p(*range, env, mode)?;
                self.push(Node::FcnSet(d, r))
            }
            Expr::FcnApply { fcn, arg } => {
                let (fcn, arg) = (*fcn, *arg);
                if let Some(fun) = self.rec_target(fcn, env, mode)? {
                    let a = self.p(arg, env, mode)?;
                    return self.fun_call(fun, vec![a]);
                }
                let f = self.p(fcn, env, mode)?;
                let a = self.p(arg, env, mode)?;
                self.apply_value(f, a)
            }
            Expr::RecordSelect { record, field } => {
                let r = self.p(*record, env, mode)?;
                let f = self.string(field)?;
                self.push(Node::Select(r, f))
            }
            Expr::Except { base, updates } => {
                let b = self.p(*base, env, mode)?;
                let mut out = Vec::with_capacity(updates.len());
                for u in updates {
                    let path = self.ps(&u.path, env, mode)?;
                    let at = self.alloc();
                    let lexical = u.at_slot.filter(|_| {
                        self.m.heap.store().semantics().except_at
                            == crate::store::ExceptAtBinding::Lexical
                    });
                    let saved = lexical.map(|slot| self.bind(env, slot.index(), Sb::Flat(at)));
                    self.at_stack.push(at);
                    let v = self.p(u.value, env, mode);
                    self.at_stack.pop();
                    self.unbind(saved.into_iter().collect());
                    out.push(Update {
                        path: path.into(),
                        at,
                        value: v?,
                    });
                }
                let row_fields = self.row_fields(&out).map(|fields| {
                    Box::new(crate::plan::RowUpdate {
                        fields,
                        site: self.row_update_site(&out),
                    })
                });
                self.push(Node::Except {
                    row_fields,
                    base: b,
                    updates: out.into(),
                })
            }
            Expr::ExceptAt
                if self.m.heap.store().semantics().except_at
                    == crate::store::ExceptAtBinding::Lexical =>
            {
                let reference = self
                    .ir
                    .lexical_at(e)
                    .ok_or_else(|| Error::unsupported("unavailable lexical EXCEPT @ binding"))?;
                self.local(reference, env, mode)
            }
            Expr::ExceptAt => match self.at_stack.last() {
                Some(&at) => self.push(Node::Slot(at)),
                None => Err(Error::unsupported("@ outside EXCEPT")),
            },
            Expr::Let { defs, body } => {
                let body = *body;
                let defs = defs.clone();
                let (b, reset) = self.let_scope(&defs, env, |c| c.p(body, env, mode))?;
                if reset.is_empty() {
                    Ok(b)
                } else {
                    self.push(Node::Scope {
                        reset: reset.into(),
                        body: b,
                    })
                }
            }
            Expr::Selected(a) | Expr::Label { body: a, .. } => self.p(*a, env, mode),
            Expr::Prime(a) => {
                if mode == Mode::Primed {
                    return Err(Error::unsupported("a doubly primed expression"));
                }
                if self.init_mode {
                    return Err(Error::unsupported(
                        "a primed expression in an initial predicate",
                    ));
                }
                self.p(*a, env, Mode::Primed)
            }
            Expr::Unchanged(a) => self.unchanged_value(*a, env, mode),
            Expr::Subst { bindings, body } => {
                let (bindings, body) = (bindings.clone(), *body);
                let (b, reset) =
                    self.subst_scope(&bindings, env, mode, |c| c.p(body, env, mode))?;
                if reset.is_empty() {
                    Ok(b)
                } else {
                    self.push(Node::Scope {
                        reset: reset.into(),
                        body: b,
                    })
                }
            }
            Expr::SubstRef { decl, primed } => {
                let (decl, primed) = (*decl, *primed);
                if primed && mode == Mode::Primed {
                    return Err(Error::unsupported("a doubly primed expression"));
                }
                let mode = if primed { Mode::Primed } else { mode };
                self.subst_ref(decl, env, mode)
            }
            // `[A]_v` is `A \/ UNCHANGED v`; `<<A>>_v` is `A /\ v' # v`
            // (TLC's `OPCODE_sa`, `OPCODE_aa` in `eval`).
            Expr::StepBox { action, sub } | Expr::StepAngle { action, sub } => {
                if mode == Mode::Primed || self.init_mode {
                    return Err(Error::unsupported(
                        "[A]_v under a prime or in an initial predicate (M1 core)",
                    ));
                }
                let boxed = matches!(expr, Expr::StepBox { .. });
                let (action, sub) = (*action, *sub);
                let a = self.p(action, env, mode)?;
                let x = self.p(sub, env, Mode::Plain)?;
                let y = self.p(sub, env, Mode::Primed)?;
                let same = self.subscript_eq(x, y)?;
                if boxed {
                    self.push(Node::Or([a, same].into()))
                } else {
                    let changed = self.push(Node::Not(same))?;
                    self.push(Node::And([a, changed].into()))
                }
            }
            Expr::Enabled(a) => self.enabled(Some(*a), None, env, mode),
            Expr::Cdot(a, b) => self.composition_value(*a, *b, env, mode),
            Expr::Always(_)
            | Expr::Eventually(_)
            | Expr::LeadsTo(..)
            | Expr::WhilePlus(..)
            | Expr::Wf { .. }
            | Expr::Sf { .. }
            | Expr::TemporalQuant { .. } => Err(Error::unsupported(
                "a temporal formula in a state or action role",
            )),
            Expr::Unbound(n) => Err(Error::unsupported(format!("the unbound name {n}"))),
            Expr::Unevaluable(_) => Err(Error::unsupported("an unevaluable expression")),
        }
    }

    /// A configured constant, including an imported declaration in an INSTANCE.
    fn const_expr(&mut self, c: dive_ir::ConstId, env: usize, mode: Mode) -> Result<P, Error> {
        match self.h.constants.get(c.index()).cloned().flatten() {
            Some(ConstBinding::Value(v)) => {
                let h = if let Some(&h) = self.consts.get(&c.index()) {
                    h
                } else {
                    let h = self.convert(&v)?;
                    self.consts.insert(c.index(), h);
                    h
                };
                self.konst(h)
            }
            Some(ConstBinding::Def(d)) => {
                let d = self.redirect(d);
                let body = if self.h.overrides.contains(&d) {
                    self.def_use(d, env, mode)?
                } else {
                    // A configured constant names the target's body, not the
                    // startup value of that target. Ordinary helpers retain
                    // their own legitimate startup values.
                    self.def_body(d, env, mode)?
                };
                self.configured_result(body)
            }
            None => Err(Error::unsupported("an unbound constant")),
        }
    }

    /// Unknown calls cannot establish a configured target's runtime effects.
    fn configured_result(&self, body: P) -> Result<P, Error> {
        if self.info[body as usize].calls {
            return Err(Error::unsupported(
                "a configured constant target with unresolved recursive or ENABLED calls (core)",
            ));
        }
        Ok(body)
    }

    fn ps(&mut self, items: &[ExprId], env: usize, mode: Mode) -> Result<Vec<P>, Error> {
        let mut out = Vec::with_capacity(items.len());
        for &i in items {
            out.push(self.p(i, env, mode)?);
        }
        Ok(out)
    }

    fn unchanged_value(&mut self, a: ExprId, env: usize, mode: Mode) -> Result<P, Error> {
        if mode == Mode::Primed || self.init_mode {
            return Err(Error::unsupported(
                "UNCHANGED under a prime or in an initial predicate",
            ));
        }
        let x = self.p(a, env, Mode::Plain)?;
        let y = self.p(a, env, Mode::Primed)?;
        self.push(Node::Eq(x, y))
    }

    /// Compiles bound groups: the domains first, then each variable gets a
    /// fresh slot. Returns the saved bindings to restore.
    fn binds(
        &mut self,
        bounds: &[Bound],
        env: usize,
        mode: Mode,
    ) -> Result<(Vec<Bind>, Saved), Error> {
        let mut domains = Vec::with_capacity(bounds.len());
        for b in bounds {
            let Some(d) = b.domain else {
                return Err(Error::unsupported("an unbounded quantifier or CHOOSE"));
            };
            domains.push(self.p(d, env, mode)?);
        }
        let mut saved = Vec::new();
        let mut binds = Vec::with_capacity(bounds.len());
        for (b, domain) in bounds.iter().zip(domains) {
            let mut slots = Vec::with_capacity(b.vars.len());
            for v in &b.vars {
                let flat = self.alloc();
                saved.push(self.bind(env, v.index(), Sb::Flat(flat)));
                slots.push(flat);
                if let Some(level) = self.levels.as_mut().and_then(|levels| levels.last_mut()) {
                    level.slots.push(flat);
                }
            }
            binds.push(Bind {
                slots: slots.into(),
                tuple: b.tuple,
                domain,
                eligible: None,
            });
        }
        // What is compiled until `unbind_bounds` may be evaluated once per
        // binding (`Self::effect_thunk_use`).
        self.loops += 1;
        Ok((binds, saved))
    }

    /// Restores what [`Self::binds`] bound.
    fn unbind_bounds(&mut self, saved: Saved) {
        self.unbind(saved);
        self.loops = self.loops.saturating_sub(1);
    }

    fn prefix_function(
        &mut self,
        equation: dive_ir::PrefixEquation<'_>,
        env: usize,
        mode: Mode,
    ) -> Result<P, Error> {
        if !self.h.redirects.is_empty()
            || !self.h.std_redirects.is_empty()
            || self
                .h
                .constants
                .iter()
                .flatten()
                .any(|value| matches!(value, ConstBinding::Def(_)))
        {
            return Err(Error::unsupported(
                "finite function equations with configured operator overrides",
            ));
        }
        let (mut binds, mut saved) = self.binds(std::slice::from_ref(equation.index), env, mode)?;
        let bind = binds
            .pop()
            .ok_or_else(|| Error::internal("prefix function without a bound"))?;
        let function = self.alloc();
        saved.push(self.bind(env, equation.function.index(), Sb::Flat(function)));
        let body = self.p(equation.entry, env, mode);
        self.unbind_bounds(saved);
        let body = body?;
        if [bind.domain, body].into_iter().any(|node| {
            let info = &self.info[node as usize];
            info.effect || info.calls || info.nested_query
        }) {
            return Err(Error::unsupported(
                "an effectful or unresolved finite function equation",
            ));
        }
        self.push(Node::PrefixFcn {
            bind,
            function,
            body,
        })
    }

    fn unbind(&mut self, saved: Saved) {
        for (env, slot, old) in saved.into_iter().rev() {
            if let Some(s) = self.envs[env].slots.get_mut(slot) {
                *s = old;
            }
            if let Some(l) = self.lifts.last_mut().filter(|l| env < l.floor) {
                l.own.pop();
            }
        }
    }

    /// Binds `slot` of `env` to `value` and returns what [`Self::unbind`]
    /// restores, in reverse order.
    fn bind(&mut self, env: usize, slot: usize, value: Sb) -> (usize, usize, Sb) {
        let old = self.envs[env]
            .slots
            .get_mut(slot)
            .map_or(Sb::Unset, |s| std::mem::replace(s, value));
        if let Some(l) = self.lifts.last_mut().filter(|l| env < l.floor) {
            l.own.push((env, slot));
        }
        (env, slot, old)
    }

    /// Whether `slot` of `env` is bound outside the innermost lifted
    /// function, in a frame that encloses it.
    fn foreign(&self, env: usize, slot: usize) -> bool {
        self.lifts
            .last()
            .is_some_and(|l| env < l.floor && !l.own.contains(&(env, slot)))
    }

    /// Binds a `LET`'s zero-arity definitions as lazy values in `env`, runs
    /// `f`, and returns its result with the thunk slots to reset on entry.
    fn let_scope<T>(
        &mut self,
        defs: &[DefId],
        env: usize,
        f: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<(T, Vec<u32>), Error> {
        let owner = self.reset_stack.len();
        self.reset_stack.push(Vec::new());
        let origin = self.origin();
        let mut saved = Vec::new();
        for &d in defs {
            if let DefScope::LetValue { parent, slot, .. } = self.ir.def(d).scope {
                let target = self.find_env(env, parent).unwrap_or(env);
                let value = Sb::LetVal {
                    def: d,
                    env: target,
                    thunk: None,
                    by_name: None,
                    initial: None,
                    owner,
                    origin,
                };
                saved.push(self.bind(target, slot.index(), value));
            }
        }
        let r = f(self);
        self.unbind(saved);
        let reset = self.reset_stack.pop().unwrap_or_default();
        Ok((r?, reset))
    }

    fn frame_env(&self, env: usize, up: u32) -> Result<usize, Error> {
        let mut e = env;
        for _ in 0..up {
            e = self.envs[e]
                .parent
                .ok_or_else(|| Error::internal("a local reference beyond the outermost frame"))?;
        }
        Ok(e)
    }

    /// The value of a parameter fixed for the whole role, also where a
    /// recursive definition would capture it.
    fn fixed_value(&self, mut env: usize, mut slot: usize) -> Option<Handle> {
        loop {
            match self.envs[env].slots.get(slot)? {
                Sb::Value(h) => return Some(*h),
                &Sb::Enclosing { env: e, slot: s } => (env, slot) = (e, s),
                _ => return None,
            }
        }
    }

    fn local(&mut self, r: LocalRef, env: usize, mode: Mode) -> Result<P, Error> {
        let fe = self.frame_env(env, r.up)?;
        if let Some(h) = self.fixed_value(fe, r.slot.index()) {
            return self.konst(h);
        }
        if self.foreign(fe, r.slot.index()) {
            return self.capture(fe, r.slot.index(), mode);
        }
        let sb = self.envs[fe]
            .slots
            .get(r.slot.index())
            .cloned()
            .unwrap_or(Sb::Unset);
        match sb {
            Sb::Flat(f) => self.push(Node::Slot(f)),
            Sb::Value(h) => self.konst(h),
            Sb::Late { slot, arg } => self.push(Node::Late { slot, arg }),
            // The argument was a constant before the role's substitutions.
            Sb::SplitConstant(d) => self.outside(0, |c| c.def_use(d, fe, Mode::Plain)),
            Sb::SplitFilter { expr, env } => self.outside(0, |c| c.p(expr, env, Mode::Plain)),
            Sb::Arg {
                expr,
                env: aenv,
                how,
            } => match (how, mode) {
                (ArgHow::Alias(p), Mode::Plain) if self.built(p) => self.p(expr, aenv, mode),
                (ArgHow::Alias(p), Mode::Plain) => Ok(p),
                (ArgHow::Alias(p), Mode::Primed) => match self.code.nodes.get(p as usize) {
                    Some(Node::Var(i)) => {
                        let i = *i;
                        self.push(Node::Primed(i))
                    }
                    Some(Node::Const(_) | Node::Slot(_)) => Ok(p),
                    _ => {
                        self.stats.by_name += 1;
                        self.p(expr, aenv, Mode::Primed)
                    }
                },
                (ArgHow::Thunk(slot, body), Mode::Plain) => {
                    let outer = (fe, r.slot.index());
                    if let Some(p) = self
                        .query_value(outer, (slot, body), expr, |c| c.p(expr, aenv, Mode::Plain))?
                    {
                        return Ok(p);
                    }
                    let single = self.named_effect((fe, r.slot.index()), body, expr, false)?;
                    self.effect_thunk_use(slot, body, true, expr, single)?;
                    self.push(Node::Lazy { slot, body })
                }
                (ArgHow::Thunk(..), Mode::Primed) | (ArgHow::ByName, _) => {
                    self.stats.by_name += 1;
                    let p = self.p(expr, aenv, mode)?;
                    self.named_effect((fe, r.slot.index()), p, expr, true)?;
                    Ok(p)
                }
            },
            Sb::LetVal { .. } => self.let_value(fe, r.slot.index(), &sb, mode),
            Sb::RecSelf(..) => Err(Error::unsupported(
                "a recursive function used other than applied (M1 core)",
            )),
            Sb::Enclosing { env, slot } => self.capture(env, slot, mode),
            Sb::OpArg { .. } => Err(Error::internal("an operator parameter used as a value")),
            Sb::Unset => Err(Error::internal(format!(
                "unbound local {} in {}",
                self.ir
                    .def(self.envs[fe].def)
                    .frame
                    .get(r.slot.index())
                    .map_or("?", |s| s.name.as_str()),
                self.ir.def(self.envs[fe].def).name
            ))),
        }
    }

    /// A use of the `LET` value `sb`, bound in slot `at` of `fe`: a thunk, or
    /// its body when that reads a successor still being built.
    fn let_value(&mut self, fe: usize, at: usize, sb: &Sb, mode: Mode) -> Result<P, Error> {
        let (slot, body) = match self.let_body(fe, at, sb, mode, true)? {
            LetBody::Evaluated(p) => return Ok(p),
            LetBody::Kept(slot, body) => (slot, body),
        };
        let &Sb::LetVal { def, .. } = sb else {
            return Err(Error::internal("a LET value of another binding"));
        };
        if self.is_trivial(body) {
            return Ok(body);
        }
        // The query can read its own copy again when all that the value does
        // beside computing is to read the level.
        let copied = (self.query_lets.get(&(self.frame, fe, at))).is_some_and(|t| t.0 == slot);
        let free = copied && !self.info[body as usize].calls && !self.level_effects(body).1;
        if !free {
            let source = self.ir.def(def).body;
            // A query draws its own copy.
            let again = copied
                && !self.m.heap.store().semantics().tlc_exploration
                && self.hidden_effects(body, source).1;
            let single = self.named_effect((fe, at), body, source, again)?;
            self.effect_thunk_use(slot, body, false, source, single)?;
        }
        self.push(Node::Lazy { slot, body })
    }

    /// The value of the `LET` name `sb`, bound in slot `at` of `fe`. One that
    /// is not kept is `counted` as a reading.
    fn let_body(
        &mut self,
        fe: usize,
        at: usize,
        sb: &Sb,
        mode: Mode,
        counted: bool,
    ) -> Result<LetBody, Error> {
        let &Sb::LetVal {
            def,
            env: lenv,
            thunk,
            by_name,
            initial,
            owner,
            origin,
        } = sb
        else {
            return Err(Error::internal("a LET value of another binding"));
        };
        let d = self.ir.def(def);
        if mode == Mode::Primed || d.level >= Level::Action {
            let p = self.p(d.body, lenv, mode)?;
            if counted {
                self.named_effect((fe, at), p, d.body, true)?;
            }
            return Ok(LetBody::Evaluated(p));
        }
        // A step predicate reads a finished pair; anything else
        // may still be building the successor.
        let fixed = |c: &Self, body: P| c.step || c.info[body as usize].primed == 0;
        let own = (self.frame, fe, at);
        let queried = self.queried(owner);
        let shared = match thunk.filter(|t| fixed(self, t.1)) {
            Some(t) if queried && self.level_differs(t.1, d.body)? => None,
            shared => shared,
        };
        let (slot, body) = if let Some(t) = shared {
            t
        } else if let Some(&t) = self.query_lets.get(&own) {
            t
        } else {
            let compiled = if self.init_mode { initial } else { by_name };
            if let Some(body) = compiled.filter(|_| !self.step) {
                return self.let_by_name(def, body, false).map(LetBody::Evaluated);
            }
            self.in_value += 1;
            let body = self.p(d.body, lenv, Mode::Plain);
            self.in_value -= 1;
            let body = body?;
            if !fixed(self, body) {
                if counted {
                    self.named_effect((fe, at), body, d.body, true)?;
                }
                let body = self.let_by_name(def, body, true)?;
                let init = self.init_mode;
                let shared = if init {
                    // Without a memo site each use would evaluate the body
                    // again: a chain of such values is compiled at each use
                    // and refused by its size, not evaluated without end.
                    !self.info[body as usize].effect && self.kept_or_cheap(body)
                } else {
                    !self.queried(owner)
                };
                if shared
                    && let Some(Sb::LetVal {
                        by_name, initial, ..
                    }) = self.envs[fe].slots.get_mut(at)
                {
                    *(if init { initial } else { by_name }) = Some(body);
                }
                return Ok(LetBody::Evaluated(body));
            }
            let slot = self.alloc();
            self.thunk_origins.insert((self.frame, slot), origin);
            // An `ENABLED` query of an initial predicate and the scope around
            // it read the state being built differently, and the scope meets
            // several such states: a value that depends on the state or its
            // level is the query's own (`Self::enabled` resets it).
            let private = queried
                && (self.level_differs(body, d.body)? || self.info[body as usize].vars != 0);
            let mut kept = Vec::new();
            let body = self.keep_filters(body, &mut kept)?;
            if private {
                self.query_lets.insert(own, (slot, body));
            } else {
                if let Some(Sb::LetVal { thunk, .. }) = self.envs[fe].slots.get_mut(at) {
                    *thunk = Some((slot, body));
                }
                if let Some(list) = self.reset_stack.get_mut(owner) {
                    list.push(slot);
                    list.append(&mut kept);
                }
            }
            (slot, body)
        };
        Ok(LetBody::Kept(slot, body))
    }

    /// A `LET` value whose `body` reads the successor being built, through
    /// an operator argument for instance. One evaluation of its scope meets
    /// several successors: the candidates of `x' \in S`, and those of an
    /// `ENABLED` query. So the body is evaluated at each use, as TLC does,
    /// behind a memo site keyed on what it reads where it can have one.
    fn let_by_name(&mut self, def: DefId, body: P, first: bool) -> Result<P, Error> {
        if !first {
            if self.info[body as usize].effect {
                return Err(Error::unsupported(
                    "a LET-bound definition with an effect (Print, PrintT, RandomElement) that reads the next state, used more than once (M1 core)",
                ));
            }
            return Ok(body);
        }
        self.stats.by_name += 1;
        // An initial predicate can bind values around the `LET`, as in
        // `\E m \in S : LET v == x + m IN ..`: they are part of the key.
        if !self.init_mode {
            return self.primed_site(def, Mode::Plain, body, Vec::new());
        }
        if self.lambda(body).is_some() {
            return self.keep_elements(def, body);
        }
        let slots = self.info[body as usize].free.clone();
        self.primed_site(def, Mode::Plain, body, slots)
    }

    /// The function constructor `body`, the value of the `LET` definition
    /// `def` in an initial predicate, with each element behind a memo site
    /// keyed on its argument too. Applying it evaluates one element, as
    /// before, and that element once for each candidate: a site for the whole
    /// function would evaluate elements that nothing asks for.
    fn keep_elements(&mut self, def: DefId, body: P) -> Result<P, Error> {
        let kept = match self.code.nodes.get(body as usize).cloned() {
            Some(Node::Scope { reset, body: inner }) => {
                let kept = self.keep_elements(def, inner)?;
                (kept != inner).then_some(Node::Scope { reset, body: kept })
            }
            Some(Node::Spec(inner)) => {
                let kept = self.keep_elements(def, inner)?;
                (kept != inner).then_some(Node::Spec(kept))
            }
            Some(Node::FcnCons {
                binds,
                body: element,
            }) => {
                let kept = if self.lambda(element).is_some() {
                    self.keep_elements(def, element)?
                } else {
                    let slots = self.info[element as usize].free.clone();
                    self.primed_site(def, Mode::Plain, element, slots)?
                };
                (kept != element).then_some(Node::FcnCons { binds, body: kept })
            }
            _ => None,
        };
        kept.map_or(Ok(body), |node| self.push(node))
    }

    /// Whether a second use of `body` costs little: it is behind a memo site,
    /// or trivial, or assembled from such parts. The elements of a function
    /// constructor are what counts.
    fn kept_or_cheap(&self, mut body: P) -> bool {
        while let Some(function) = self.lambda(body)
            && let Some(Node::FcnCons { body: element, .. }) =
                self.code.nodes.get(function as usize)
        {
            body = *element;
        }
        matches!(self.code.nodes.get(body as usize), Some(Node::Memo { .. }))
            || self.is_trivial(body)
            || self.assembles(body)
    }

    /// Whether the definition `d`, compiled now, can evaluate `ENABLED`
    /// while its operands' successor is not the query's. An initial state
    /// is complete where a query reads it, and a primed variant holds no
    /// query.
    fn queries(&self, d: DefId, mode: Mode) -> bool {
        mode == Mode::Plain
            && !self.init_mode
            && self
                .ir
                .def(d)
                .effects
                .intersects(dive_ir::Effects::USES_ENABLED)
    }

    /// Whether a local bound in `env` can read the successor.
    fn slot_reads_next(&self, env: usize, slot: usize) -> bool {
        match self.envs[env].slots.get(slot) {
            Some(Sb::Late { .. }) => true,
            Some(Sb::Enclosing { env, slot }) => self.slot_reads_next(*env, *slot),
            Some(Sb::Arg { how, .. }) => match how {
                ArgHow::Alias(p) | ArgHow::Thunk(_, p) => self.info[*p as usize].primed != 0,
                ArgHow::ByName => true,
            },
            Some(Sb::LetVal { def, .. }) => self.reads_next(self.ir.def(*def).level),
            _ => false,
        }
    }

    /// Whether a local of `env` or of a frame enclosing it can read the
    /// successor. A `LET` value reads it through one that can.
    fn scope_reads_next(&self, mut env: Option<usize>) -> bool {
        while let Some(e) = env {
            if (0..self.envs[e].slots.len()).any(|slot| self.slot_reads_next(e, slot)) {
                return true;
            }
            env = self.envs[e].parent;
        }
        false
    }

    /// Whether the capture of `slot` of `env` is a lazy operand of the
    /// innermost lifted function.
    fn late_capture(&self, mut env: usize, mut slot: usize) -> bool {
        if !self.lifts.last().is_some_and(|l| l.late_caps) {
            return false;
        }
        while let Some(&Sb::Enclosing { env: e, slot: s }) = self.envs[env].slots.get(slot) {
            (env, slot) = (e, s);
        }
        matches!(self.envs[env].slots.get(slot), Some(Sb::LetVal { .. }))
            || self.slot_reads_next(env, slot)
    }

    /// Compiles a lazy operand. It is evaluated inside a query too, so it
    /// must not share the caller's thunks of a step predicate's pair.
    fn late_operand(&mut self, f: impl FnOnce(&mut Self) -> Result<P, Error>) -> Result<P, Error> {
        let p = self.beside_step(f)?;
        // Refuses an effect, which would be repeated.
        if self.info[p as usize].effect {
            return self.push(Node::Spec(p));
        }
        Ok(p)
    }

    /// Compiles what is not evaluated on a step predicate's pair.
    fn beside_step<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let step = std::mem::replace(&mut self.step, false);
        let cache = std::mem::take(&mut self.def_cache);
        let r = f(self);
        self.step = step;
        self.def_cache = cache;
        r
    }

    /// Compiles the lazy operand `value`, argument `arg` of a call of `fun`,
    /// as an action too when `fun` uses it as one (`GNode::LateAction`).
    /// Whether an unfinished function does is not known yet: then it may.
    fn late_generator(
        &mut self,
        fun: u32,
        arg: u32,
        value: P,
        f: impl FnOnce(&mut Self) -> Result<G, Error>,
    ) -> Result<(), Error> {
        let unfinished = self.lifts.iter().any(|l| l.fun == fun);
        if !unfinished && !self.late_actions.contains(&(fun, arg)) {
            return Ok(());
        }
        // An operand passed on: the search goes on in the caller's caller.
        if let Some(&Node::Late { arg: passed, .. }) = self.code.nodes.get(value as usize) {
            if let Some(l) = self.lifts.last()
                && (l.fun, passed) != (fun, arg)
            {
                let caller = l.fun;
                self.late_actions.insert((caller, passed));
            }
            return Ok(());
        }
        // An effect would be repeated; its value is refused.
        if self.info[value as usize].effect || self.code.late_actions.contains_key(&value) {
            return Ok(());
        }
        let g = self.beside_step(f)?;
        if !matches!(self.code.gnodes.get(g as usize), Some(GNode::Guard(_))) {
            self.code.late_actions.insert(value, g);
        }
        Ok(())
    }

    /// Whether `slot` of `env` belongs to a frame outside the innermost
    /// lifted function, which reads it as a capture.
    fn outside_lift(&self, env: usize, slot: usize) -> bool {
        self.foreign(env, slot)
            || matches!(self.envs[env].slots.get(slot), Some(Sb::Enclosing { .. }))
    }

    /// Whether `env` is a lexical environment of the innermost lifted
    /// function's definition.
    fn encloses(&self, env: usize) -> bool {
        let mut at = self.lifts.last().and_then(|l| l.parent);
        while let Some(e) = at {
            if e == env {
                return true;
            }
            at = self.envs[e].parent;
        }
        false
    }

    /// The local `r` used as an action.
    fn g_local(&mut self, r: LocalRef, env: usize) -> Result<G, Error> {
        let fe = self.frame_env(env, r.up)?;
        let slot = r.slot.index();
        let binding = self.envs[fe].slots.get(slot).cloned();
        let outside = self.outside_lift(fe, slot);
        // An expression of an enclosing definition is inlined; one of its
        // caller has no meaning here, but its capture has.
        let inlined = match binding {
            Some(Sb::Arg { env, .. } | Sb::LetVal { env, .. }) => !outside || self.encloses(env),
            _ => false,
        };
        match binding {
            Some(Sb::Arg {
                expr, env: aenv, ..
            }) if inlined => {
                if let Some(value) = self.inlined_effect(r, env, (fe, slot), expr)? {
                    return self.guard(value);
                }
                self.stats.by_name += 1;
                self.g(expr, aenv)
            }
            Some(Sb::LetVal { def, env: lenv, .. }) if inlined => {
                let body = self.ir.def(def).body;
                if let Some(value) = self.inlined_effect(r, env, (fe, slot), body)? {
                    return self.guard(value);
                }
                self.g(body, lenv)
            }
            _ => {
                let value = self.local(r, env, Mode::Plain)?;
                if let Some(&Node::Late { arg, .. }) = self.code.nodes.get(value as usize)
                    && let Some(l) = self.lifts.last()
                {
                    let fun = l.fun;
                    self.late_actions.insert((fun, arg));
                    // The operand can have several successors.
                    self.branch();
                    return self.gpush(GNode::LateAction { arg, value });
                }
                self.guard(value)
            }
        }
    }

    /// A reference, inside a lifted function, to a local of an enclosing
    /// definition: a capture slot of the function.
    fn capture(&mut self, fe: usize, slot: usize, mode: Mode) -> Result<P, Error> {
        // A function's captures are computed once per call, in its mode: a
        // read in the other mode would need a second value of the capture.
        match (self.lifts.last().map(|l| l.mode), mode) {
            (None | Some(Mode::Plain), Mode::Primed) => {
                return Err(Error::unsupported(
                    "a recursive LET definition reading an enclosing local under a prime (M1 core)",
                ));
            }
            (Some(Mode::Primed), Mode::Plain) => {
                return Err(Error::unsupported(
                    "a recursive LET definition under a prime reading an enclosing local unprimed (M1 core)",
                ));
            }
            _ => {}
        }
        if matches!(self.envs[fe].slots.get(slot), Some(Sb::RecSelf(..))) {
            return Err(Error::unsupported(
                "a recursive function used inside a nested recursive definition (M1 core)",
            ));
        }
        let Some(l) = self.lifts.last() else {
            return Err(Error::internal("a capture outside a lifted function"));
        };
        // An operator argument reads the environment it was written in, which
        // need not be a lexical one of the definition that received it.
        if l.parent.is_none() {
            return Err(Error::unsupported(
                "a recursive function with a dynamic INSTANCE capture outside its lexical activation (M1 core)",
            ));
        }
        let (at, c, late) = if let Some((i, &(_, _, c, late))) = l
            .caps
            .iter()
            .enumerate()
            .find(|(_, c)| c.0 == fe && c.1 == slot)
        {
            (i, c, late)
        } else {
            let (at, late) = (l.caps.len(), self.late_capture(fe, slot));
            let c = self.alloc();
            if let Some(l) = self.lifts.last_mut() {
                l.caps.push((fe, slot, c, late));
            }
            (at, c, late)
        };
        self.push(self.captured(c, at, late))
    }

    /// The node of the innermost lifted function's capture number `at`, in
    /// slot `slot`.
    fn captured(&self, slot: u32, at: usize, late: bool) -> Node {
        if !late {
            return Node::Slot(slot);
        }
        let params = self
            .lifts
            .last()
            .and_then(|l| self.code.funs.get(l.fun as usize))
            .map_or(0, |f| f.params);
        #[allow(clippy::cast_possible_truncation, reason = "frame slots are u32")]
        let arg = params + at as u32;
        Node::Late { slot, arg }
    }

    /// A call of a compiled function: the arguments, then the captures
    /// (compiled at the call site), or, inside the function itself, its own
    /// capture slots (filled in when its body is complete).
    fn fun_call(&mut self, fun: u32, mut ps: Vec<P>) -> Result<P, Error> {
        if let Some(i) = self.lifts.iter().position(|l| l.fun == fun) {
            // Top-level functions still need the substitution frame boundary,
            // but have no lexical captures to pass along a mutual back-edge.
            if i + 1 != self.lifts.len() && self.lifts[i].parent.is_some() {
                return Err(Error::unsupported(
                    "mutually recursive nested definitions (M1 core)",
                ));
            }
            let call = self.push(Node::Call {
                fun,
                args: ps.into(),
            })?;
            if let Some(l) = self.lifts.get_mut(i) {
                l.self_calls.push(call);
            }
            return Ok(call);
        }
        let caps = self.fun_caps.get(&fun).cloned().unwrap_or_default();
        if !caps.is_empty() {
            let mode = if self.primed_funs.contains(&fun) {
                Mode::Primed
            } else {
                Mode::Plain
            };
            for (from, slot, late) in caps {
                #[allow(clippy::cast_possible_truncation, reason = "frame slots are u32")]
                let r = LocalRef {
                    up: 0,
                    slot: dive_ir::Slot(slot as u32),
                };
                let v = if late {
                    self.late_operand(|c| c.local(r, from, mode))?
                } else {
                    self.local(r, from, mode)?
                };
                self.late_calls |= self.info[v as usize].calls;
                let v = if late || self.is_trivial(v) {
                    v
                } else {
                    self.stats.speculative += 1;
                    self.push(Node::Spec(v))?
                };
                if late {
                    #[allow(clippy::cast_possible_truncation, reason = "frame slots are u32")]
                    let arg = ps.len() as u32;
                    self.late_generator(fun, arg, v, |c| c.g_local(r, from))?;
                }
                ps.push(v);
            }
        }
        self.push(Node::Call {
            fun,
            args: ps.into(),
        })
    }

    /// Starts a fresh runtime frame for `d`, including top-level definitions.
    /// Its boundary prevents caller substitutions from reusing frame slots;
    /// a nested definition's lexical parent supplies its captures.
    fn begin_fun(
        &mut self,
        d: DefId,
        fun: u32,
        env: usize,
        mode: Mode,
        late: u64,
        action: bool,
    ) -> Result<(usize, bool), Error> {
        let parent = self.lexical_parent(d, env)?;
        let late_caps = self.late_captures(d, fun, parent, mode, action);
        let inner = self.new_env(d, parent);
        self.lifts.push(Lift {
            floor: inner,
            parent,
            fun,
            def: d,
            action,
            caps: Vec::new(),
            late,
            late_caps,
            own: Vec::new(),
            self_calls: Vec::new(),
            mode,
        });
        Ok((inner, true))
    }

    /// LET values use their owner's frame layout, rather than owning a frame.
    fn begin_recfun(
        &mut self,
        d: DefId,
        fun: u32,
        env: usize,
        owner: Option<usize>,
        mode: Mode,
    ) -> Result<(usize, bool), Error> {
        if !matches!(self.ir.def(d).scope, DefScope::LetValue { .. }) {
            return self.begin_fun(d, fun, env, mode, 0, false);
        }
        let owner = owner.ok_or_else(|| Error::internal("recursive LET function owner"))?;
        let inner = self.new_env(self.envs[owner].def, self.envs[owner].parent);
        for (slot, binding) in self.envs[inner].slots.iter_mut().enumerate() {
            *binding = Sb::Enclosing { env: owner, slot };
        }
        let late_caps = self.late_captures(d, fun, Some(owner), mode, false);
        self.lifts.push(Lift {
            floor: inner,
            parent: Some(owner),
            fun,
            def: d,
            action: false,
            caps: Vec::new(),
            late: 0,
            late_caps,
            own: Vec::new(),
            self_calls: Vec::new(),
            mode,
        });
        Ok((inner, true))
    }

    /// Whether captures of `fun`, compiled from `d`, can be lazy operands.
    /// Its calls then read the successor, which one compiled inside its own
    /// body must know.
    fn late_captures(
        &mut self,
        d: DefId,
        fun: u32,
        parent: Option<usize>,
        mode: Mode,
        action: bool,
    ) -> bool {
        let late = (action || self.queries(d, mode)) && self.scope_reads_next(parent);
        if late {
            self.next_funs.insert(fun);
        }
        late
    }

    /// Ends `begin_fun`: records the captures and completes the recursive
    /// calls with them.
    fn end_fun(&mut self, fun: u32, lifted: bool) -> Result<(), Error> {
        if !lifted {
            return Ok(());
        }
        let Some(l) = self.lifts.last() else {
            return Err(Error::internal("unbalanced lifted function"));
        };
        let slots: Vec<u32> = l.caps.iter().map(|c| c.2).collect();
        let nodes: Vec<Node> = l
            .caps
            .iter()
            .enumerate()
            .map(|(at, c)| self.captured(c.2, at, c.3))
            .collect();
        let Some(l) = self.lifts.pop() else {
            return Err(Error::internal("unbalanced lifted function"));
        };
        for &call in &l.self_calls {
            let mut extra = Vec::with_capacity(slots.len());
            for n in &nodes {
                extra.push(self.push(n.clone())?);
            }
            if let Some(Node::Call { args, .. }) = self.code.nodes.get_mut(call as usize) {
                let mut v = args.to_vec();
                v.extend(extra);
                *args = v.into();
            }
        }
        if let Some(f) = self.code.funs.get_mut(fun as usize) {
            f.caps = slots.clone().into();
            let late: Vec<bool> = (0..f.params)
                .map(|i| l.late.checked_shr(i).is_some_and(|bits| bits & 1 != 0))
                .chain(l.caps.iter().map(|c| c.3))
                .collect();
            if late.contains(&true) {
                f.late = late.into();
            }
        }
        self.fun_caps
            .insert(fun, l.caps.iter().map(|c| (c.0, c.1, c.3)).collect());
        Ok(())
    }

    /// Binds an instance's substitutions for `f`, as operator arguments are
    /// bound (`inline`): each expression value is compiled outside the
    /// substitution, then aliased, made a thunk, or passed by name. Returns
    /// `f`'s result with the thunk slots to reset on entry.
    fn subst_scope<T>(
        &mut self,
        bindings: &[dive_ir::SubstBinding],
        env: usize,
        mode: Mode,
        f: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<(T, Vec<u32>), Error> {
        let depth = self.substs.len();
        let mut reset = Vec::new();
        let mut entries = Vec::with_capacity(bindings.len());
        for b in bindings {
            let how = match &b.value {
                Arg::Expr { expr, .. } => {
                    let before = self.readings.clone();
                    let cp = self.p(*expr, env, mode)?;
                    if self.opts.eager && self.is_trivial(cp) {
                        self.stats.aliased += 1;
                        ArgHow::Alias(cp)
                    } else if self.info[cp as usize].primed == 0 {
                        self.stats.thunks += 1;
                        let slot = self.alloc();
                        reset.push(slot);
                        self.thunk_origins.insert((self.frame, slot), self.origin());
                        ArgHow::Thunk(slot, self.keep_filters(cp, &mut reset)?)
                    } else {
                        // Each use evaluates it again and counts what it
                        // reads.
                        self.readings = before;
                        ArgHow::ByName
                    }
                }
                Arg::Op { .. } => ArgHow::ByName,
            };
            let id = self.subst_id();
            let bound = self.bound(b, bindings, env);
            entries.push(SubstEntry {
                id,
                decl: b.decl,
                bound,
                value: Ok(b.value.clone()),
                env,
                how,
                depth,
                origin: self.origin(),
            });
        }
        self.stats.substituted += entries.len();
        self.substs.extend(entries);
        let r = f(self);
        self.substs.truncate(depth);
        Ok((r?, reset))
    }

    /// Runs `f` in the dynamic context of depth `depth` (outside the
    /// substitutions above it).
    fn outside<T>(&mut self, depth: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        let inner = self.substs.split_off(depth.min(self.substs.len()));
        let r = f(self);
        self.substs.extend(inner);
        r
    }

    /// The operator an operator declaration stands for: the innermost
    /// active substitution, followed through substitutions by declarations
    /// of enclosing instances (`INSTANCE M WITH F <- F`, nested), each
    /// looked up in the context outside its own substitution. Returns it with
    /// the environment it is written in, or `env` for one with no parent
    /// frame.
    fn subst_op(&mut self, decl: dive_ir::DeclId, env: usize) -> Result<(OpRef, usize), Error> {
        let mut decl = decl;
        let mut limit = self.substs.len();
        loop {
            let Some(i) = self.substs[..limit].iter().rposition(|s| s.decl == decl) else {
                return match self.ir.decl(decl).constant {
                    Some(c) => Ok((OpRef::Const(c), env)),
                    None => Err(Error::unsupported(
                        "an unsubstituted operator declaration (M1 core)",
                    )),
                };
            };
            let s = &self.substs[i];
            match &s.value {
                Ok(Arg::Op {
                    op: OpRef::Subst(d2),
                    ..
                }) => {
                    decl = *d2;
                    limit = s.depth.min(i);
                }
                Ok(Arg::Op {
                    op: OpRef::Def(d), ..
                }) if self.ir.def(self.redirect(*d)).scope != DefScope::TopLevel => {
                    let (d, env) = (*d, s.env);
                    let floor = self.lifts.last().map_or(0, |l| l.floor);
                    if self.ir.def(self.redirect(d)).recursive
                        || (env < floor && self.reads_frame(&OpRef::Def(d)))
                    {
                        return Err(Error::unsupported(
                            "an INSTANCE substitution of an operator by a LAMBDA or LET operator that reads its context, inside a recursive function (core)",
                        ));
                    }
                    return Ok((OpRef::Def(d), env));
                }
                Ok(Arg::Op {
                    op: op @ (OpRef::Def(_) | OpRef::Std(_) | OpRef::Builtin(_) | OpRef::Const(_)),
                    ..
                }) => return Ok((op.clone(), env)),
                _ => {
                    return Err(Error::unsupported(
                        "an INSTANCE substitution of an operator by an operator parameter (core)",
                    ));
                }
            }
        }
    }

    /// Whether `expr`, substituted as `how`, draws and reads no state. In the
    /// default profile it has its value in the next state too (D-050); TLC
    /// draws again there.
    fn constant_draw(&self, how: &ArgHow, expr: ExprId) -> bool {
        let ArgHow::Thunk(_, body) = how else {
            return false;
        };
        !self.m.heap.store().semantics().tlc_exploration
            && self.ir.node(expr).level == Level::Constant
            && self.info[*body as usize].vars == 0
            && self.hidden_effects(*body, expr).1
    }

    /// A reference to a substituted declaration: the innermost active
    /// substitution, or else the declaration itself (a root variable or a
    /// constant).
    fn subst_ref(&mut self, decl: dive_ir::DeclId, env: usize, mode: Mode) -> Result<P, Error> {
        let Some(i) = self.substs.iter().rposition(|s| s.decl == decl) else {
            let d = self.ir.decl(decl);
            #[allow(clippy::cast_possible_truncation, reason = "at most 64 variables")]
            return match (d.var, d.constant) {
                (Some(v), _) if self.init_mode => {
                    if mode == Mode::Primed {
                        return Err(Error::unsupported(
                            "a primed variable in an initial predicate",
                        ));
                    }
                    self.push(Node::Primed(v.index() as u16))
                }
                (Some(v), _) => match mode {
                    Mode::Plain => self.push(Node::Var(v.index() as u16)),
                    Mode::Primed => self.push(Node::Primed(v.index() as u16)),
                },
                (None, Some(c)) => self.const_expr(c, env, mode),
                (None, None) => Err(Error::unsupported(format!(
                    "the unsubstituted variable {} of an instantiated module (M1 core)",
                    d.name
                ))),
            };
        };
        let SubstEntry {
            id,
            value,
            env,
            how,
            depth,
            origin,
            ..
        } = self.substs[i].clone();
        let expr = match value {
            Ok(Arg::Expr { expr, .. }) => expr,
            Err(p) => return Ok(p),
            Ok(Arg::Op { .. }) => {
                return Err(Error::unsupported(
                    "an operator substitution used as a value (M1 core)",
                ));
            }
        };
        if self.lifts.last().is_some_and(|lift| env < lift.floor) {
            // Caller aliases and thunk slots belong to another runtime frame.
            // Constants are frame-independent; otherwise compile fresh nodes
            // here. Existing capture resolution refuses non-lexical locals.
            if let ArgHow::Alias(mut p) | ArgHow::Thunk(_, mut p) = how {
                // Disabling eager aliases can wrap the same constant in
                // caller thunks. Reuse only the constant, never their slots.
                while let Some(Node::Lazy { body, .. }) = self.code.nodes.get(p as usize) {
                    p = *body;
                }
                if matches!(self.code.nodes.get(p as usize), Some(Node::Const(_))) {
                    return Ok(p);
                }
            }
            let body = self.outside(depth, |c| c.p(expr, env, mode))?;
            if self.info[body as usize].effect || self.info[body as usize].calls {
                return Err(Error::unsupported(
                    "an effectful or recursive INSTANCE substitution inside a recursive function (M1 core)",
                ));
            }
            return Ok(body);
        }
        let mode = if self.constant_draw(&how, expr) {
            Mode::Plain
        } else {
            mode
        };
        let name = Named::substituted(origin);
        match (how, mode) {
            (ArgHow::Alias(p), Mode::Plain) if self.built(p) => {
                self.outside(depth, |c| c.p(expr, env, mode))
            }
            (ArgHow::Alias(p), Mode::Plain) => Ok(p),
            (ArgHow::Alias(p), Mode::Primed) => match self.code.nodes.get(p as usize) {
                Some(Node::Var(v)) => {
                    let v = *v;
                    self.push(Node::Primed(v))
                }
                Some(Node::Const(_) | Node::Slot(_)) => Ok(p),
                _ => {
                    self.stats.by_name += 1;
                    self.outside(depth, |c| c.p(expr, env, Mode::Primed))
                }
            },
            (ArgHow::Thunk(slot, body), Mode::Plain) => {
                self.count_reading(&name, body, expr, false)?;
                self.effect_thunk_use(slot, body, true, expr, false)?;
                self.push(Node::Lazy { slot, body })
            }
            (ArgHow::Thunk(..), Mode::Primed) | (ArgHow::ByName, _) => {
                self.stats.by_name += 1;
                let p = if self.step {
                    self.step_cached(Cached::Subst(id, mode), |c| {
                        c.outside(depth, |c| c.p(expr, env, mode))
                    })?
                } else {
                    self.outside(depth, |c| c.p(expr, env, mode))?
                };
                self.count_reading(&name, p, expr, true)?;
                Ok(p)
            }
        }
    }

    /// A fresh `SubstEntry::id`.
    fn subst_id(&mut self) -> u32 {
        self.subst_ids += 1;
        self.subst_ids
    }

    /// In a step predicate, a body evaluated at most once per frame
    /// activation: the pair does not change within one, so a pure body
    /// with no bound variable has one value. TLC evaluates it by name at
    /// each use; the result, or the first error, is the same. The thunk
    /// counts as by-name for the function-application rule
    /// (`def_slots`).
    fn step_cached(
        &mut self,
        key: Cached,
        compile: impl FnOnce(&mut Self) -> Result<P, Error>,
    ) -> Result<P, Error> {
        if let Some(&(slot, body)) = self.def_cache.get(&key) {
            return self.push(Node::Lazy { slot, body });
        }
        let body = compile(self)?;
        let info = &self.info[body as usize];
        if !info.free.is_empty() || info.effect || info.calls || self.is_trivial(body) {
            return Ok(body);
        }
        let body = self.keep_filters(body, &mut Vec::new())?;
        let body = self.step_site(key, body)?;
        let slot = self.alloc();
        self.def_cache.insert(key, (slot, body));
        self.def_slots.insert(slot);
        self.stats.cached_defs += 1;
        self.push(Node::Lazy { slot, body })
    }

    /// Whether a body is already cached (a thunk or a memo site), or only
    /// assembles a tuple, record or set from leaves and thunks (such as a
    /// `vars` tuple): rebuilding it is cheaper than keeping an interned
    /// copy of each.
    fn assembles(&self, mut body: P) -> bool {
        while let Some(Node::Scope { body: b, .. } | Node::Spec(b)) =
            self.code.nodes.get(body as usize)
        {
            body = *b;
        }
        let leaf = |p: &P| {
            matches!(
                self.code.nodes.get(*p as usize),
                Some(
                    Node::Const(_)
                        | Node::Slot(_)
                        | Node::Var(_)
                        | Node::Primed(_)
                        | Node::Lazy { .. }
                        | Node::Memo { .. }
                )
            )
        };
        match self.code.nodes.get(body as usize) {
            Some(Node::Lazy { .. } | Node::Memo { .. }) => true,
            Some(Node::Tuple(items) | Node::SetEnum(items)) => items.iter().all(leaf),
            Some(Node::Record(fields)) => fields.iter().all(|(_, p)| leaf(p)),
            _ => false,
        }
    }

    /// A step predicate's cached body as a memo site keyed on the
    /// variables it reads, primed and unprimed (`Opts::step_memo`): its
    /// value is a function of them, the same for every pair that agrees
    /// on them, such as the successors of one state.
    fn step_site(&mut self, key: Cached, body: P) -> Result<P, Error> {
        if !self.opts.step_memo || self.assembles(body) {
            return Ok(body);
        }
        let info = &self.info[body as usize];
        let bits = |m: u64| -> Vec<u16> {
            #[allow(clippy::cast_possible_truncation, reason = "at most 64 variables")]
            (0..64u16).filter(|&v| m & (1u64 << v) != 0).collect()
        };
        let (vars, primed) = (bits(info.vars), bits(info.primed));
        if vars.len() + primed.len() > MAX_KEY || (vars.is_empty() && primed.is_empty()) {
            return Ok(body);
        }
        let name = match key {
            Cached::Def(d, mode, _) => format!("{} ({mode:?}, step)", self.ir.def(d).name),
            Cached::Subst(id, mode) => format!("substitution {id} ({mode:?}, step)"),
        };
        #[allow(clippy::cast_possible_truncation, reason = "bounded")]
        let site = self.code.sites.len() as u32;
        self.code.sites.push(MemoSite {
            row_input: false,
            name: name.clone(),
            vars: vars.into(),
            slots: Box::new([]),
            primed: primed.into(),
            step: true,
            candidate: false,
        });
        self.site_names.push(name);
        self.push(Node::Memo { site, body })
    }

    /// Whether the innermost substitution of a declaration is a value
    /// (`RoleSubst::Value`).
    fn subst_is_value(&self, decl: dive_ir::DeclId) -> bool {
        self.substs
            .iter()
            .rev()
            .find(|s| s.decl == decl)
            .is_some_and(|s| s.value.is_err())
    }

    /// The substitution for a declaration, if one is active: its expression,
    /// environment and dynamic depth.
    fn subst_expr(&self, decl: dive_ir::DeclId) -> Option<Result<(ExprId, usize, usize), Error>> {
        let i = self.substs.iter().rposition(|s| s.decl == decl)?;
        let s = &self.substs[i];
        Some(match &s.value {
            Ok(Arg::Expr { expr, .. }) => Ok((*expr, s.env, s.depth)),
            Ok(Arg::Op { .. }) => Err(Error::unsupported(
                "an operator substitution used as a value (M1 core)",
            )),
            Err(_) => Err(Error::unsupported(
                "a substitution by a value used as an action or a variable (M1 core)",
            )),
        })
    }

    /// A use of a zero-arity definition.
    fn def_use(&mut self, d: DefId, env: usize, mode: Mode) -> Result<P, Error> {
        let r = self.redirect(d);
        if r != d
            && !self.h.overrides.contains(&r)
            && self.ir.def(r).effects.intersects(dive_ir::Effects::IMPURE)
        {
            // `Op <- D`: `Op`'s tool object is `D`'s node, whose body TLC
            // evaluates at every use, not `D`'s own startup value. A pure
            // body's startup value is the same, so only an impure one
            // (`RandomElement`, ...) is compiled again.
            return self.def_body(r, env, mode);
        }
        let d = r;
        if let Some(h) = self.precomputed(d)? {
            // The body shows how an empty set TLC keeps lazy is written.
            if self.tlc()
                && self.empty_set(h)
                && !self.h.overrides.contains(&d)
                && let Ok(p) = self.def_body(d, env, mode)
                && self.kept(p)
            {
                return Ok(p);
            }
            return self.konst(h);
        }
        if self.substs.is_empty()
            && let Some(&Some(h)) = self.settled.get(&d)
        {
            return self.konst(h);
        }
        self.def_body(d, env, mode)
    }

    /// Evaluates the compiled body of a closed zero-arity top-level
    /// definition once, when its constant fold ran out of [`FOLD_FUEL`]
    /// (`Info::heavy`): within [`SETTLE_FUEL`], what is left of
    /// [`SETTLE_BUDGET`] and [`STARTUP_TRANSIENT_BYTES`], into the permanent
    /// store, as TLC evaluates a constant definition at start-up
    /// (`SpecProcessor.processConstantDefns`). Its uses then read the value
    /// instead of rebuilding it in every state. The body is the same
    /// node a fold would replace, with the same reducibility, so its uses
    /// behave as they do for a folded one.
    ///
    /// An evaluation that fails, refuses, or runs out of fuel or memory
    /// changes nothing: the body is evaluated where it is used, as before,
    /// so an error surfaces only where TLC raises it. Only a definition
    /// outside any `INSTANCE` substitution is evaluated, so that its value
    /// depends on the definition alone and is kept for all its uses.
    fn settle(&mut self, d: DefId, body: P) -> P {
        // A deferred definition was evaluated without a fuel bound already
        // (`Self::startup_values`): one that is still compiled failed there.
        if !self.opts.fold
            || !self.substs.is_empty()
            || self.h.deferred.contains(&d)
            || self.settled.contains_key(&d)
        {
            return body;
        }
        let Some(info) = self.info.get(body as usize) else {
            return body;
        };
        let closed = info.vars == 0
            && info.primed == 0
            && info.free.is_empty()
            && !info.calls
            && !info.effect;
        if !closed || !info.heavy || self.is_trivial(body) {
            return body;
        }
        let fuel = SETTLE_FUEL.min(SETTLE_BUDGET.saturating_sub(self.settle_fuel));
        if fuel == 0 {
            return body;
        }
        let started = std::time::Instant::now();
        self.m.set_fuel(fuel);
        let bound = std::mem::replace(&mut self.m.transient_bound, STARTUP_TRANSIENT_BYTES);
        let old = self.m.enter(self.next_slot + 1);
        let r = self.m.eval(&self.code, body);
        self.m.leave(old);
        self.m.transient_bound = bound;
        let spent = fuel - self.m.fuel;
        let exhausted = self.m.fuel == 0;
        self.m.set_fuel(u64::MAX);
        let r = r.and_then(|h| self.m.heap.intern_const(h));
        self.m.heap.reset();
        self.settle_fuel += spent;
        self.stats.startup_nanos += u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX);
        match r {
            Ok(h) if !exhausted && !h.is_empty() => {
                self.code.nodes[body as usize] = Node::Const(h);
                let info = &mut self.info[body as usize];
                *info = Info {
                    red: info.red,
                    kept: info.kept,
                    stays: info.stays,
                    lazy: info.lazy,
                    initial_set: info.initial_set,
                    ..Info::default()
                };
                self.settled.insert(d, Some(h));
                self.stats.startup_values += 1;
            }
            _ => {
                self.settled.insert(d, None);
            }
        }
        body
    }

    /// Compiles a definition's body without replacing it by its startup value.
    fn def_body(&mut self, d: DefId, env: usize, mode: Mode) -> Result<P, Error> {
        let def = self.ir.def(d);
        if let Some(op) = def.std {
            return self.std_apply(op, &[], env, mode);
        }
        if !def.params.is_empty() {
            return Err(Error::unsupported(format!(
                "the operator {} used as a value",
                def.name
            )));
        }
        if def.recursive {
            return self.call(d, &[], env, mode, false);
        }
        let key = Cached::Def(d, mode, self.substs.last().map(|s| s.id));
        if self.step && !self.init_mode && def.scope == DefScope::TopLevel {
            let parent = self.lexical_parent(d, env)?;
            return self.step_cached(key, |c| {
                let inner = c.new_env(d, parent);
                let body = c.p(def.body, inner, mode)?;
                c.note_kept(d, body);
                Ok(c.settle(d, body))
            });
        }
        let cacheable = mode == Mode::Plain && !self.init_mode && def.scope == DefScope::TopLevel;
        if cacheable && let Some(&(slot, body)) = self.def_cache.get(&key) {
            return self.push(Node::Lazy { slot, body });
        }
        let parent = self.lexical_parent(d, env)?;
        let inner = self.new_env(d, parent);
        let body = self.p(def.body, inner, mode)?;
        self.note_kept(d, body);
        let body = self.settle(d, body);
        // A state-level definition is a pure function of the current state:
        // evaluate it at most once per frame activation (the state does not
        // change within one). TLC re-evaluates it; the result is the same.
        let info = &self.info[body as usize];
        if cacheable
            && info.free.is_empty()
            && info.primed == 0
            && !info.effect
            && !info.calls
            && !self.is_trivial(body)
        {
            // A frame starts with every slot of a definition empty.
            let body = self.keep_filters(body, &mut Vec::new())?;
            let slot = self.alloc();
            self.def_cache.insert(key, (slot, body));
            self.def_slots.insert(slot);
            self.stats.cached_defs += 1;
            return self.push(Node::Lazy { slot, body });
        }
        if def.scope == DefScope::TopLevel && !self.init_mode {
            return self.primed_site(d, mode, body, Vec::new());
        }
        Ok(body)
    }

    /// A zero-arity top-level definition that a next-state action reads
    /// primed, such as `totalOpOrder'` in `InnerSerial`, as a memo site
    /// keyed on the variables it reads, primed and unprimed
    /// (`Opts::primed_memo`).
    ///
    /// The body is pure (no effect), makes no call and reads no bound
    /// variable outside `slots`, so its value is a function of the key alone. At run time
    /// the site is used only once every primed variable of its key is
    /// assigned (`Machine::memo_eval` bypasses an unassigned one, and the
    /// body then raises the error it raises), so a body that does not read
    /// the variable an enumeration `x' \in S` assigns is evaluated once
    /// per distinct key, not once per candidate. Errors are never cached.
    fn primed_site(&mut self, d: DefId, mode: Mode, body: P, slots: Vec<u32>) -> Result<P, Error> {
        if !self.opts.primed_memo
            || self.assembles(body)
            || self.is_trivial(body)
            || self.structural(body)
        {
            return Ok(body);
        }
        let def_name = &self.ir.def(d).name;
        self.primed_value_site(body, slots, || format!("{def_name} ({mode:?}, action)"))
    }

    /// A computed generator assignment demands the complete component value.
    /// It can memoize a function constructor even where applying the same
    /// syntax as an operator would have demanded only one cell. `slots` are
    /// the free slots the key holds; a body that reads another has no site.
    fn primed_value_site(
        &mut self,
        body: P,
        slots: Vec<u32>,
        name: impl FnOnce() -> String,
    ) -> Result<P, Error> {
        let info = &self.info[body as usize];
        if info.primed == 0
            || info.free.iter().any(|slot| !slots.contains(slot))
            || info.effect
            || info.calls
        {
            return Ok(body);
        }
        let bits = |m: u64| -> Vec<u16> {
            #[allow(clippy::cast_possible_truncation, reason = "at most 64 variables")]
            (0..64u16).filter(|&v| m & (1u64 << v) != 0).collect()
        };
        let (vars, primed) = (bits(info.vars), bits(info.primed));
        if vars.len() + primed.len() + slots.len() > MAX_KEY {
            return Ok(body);
        }
        let name = name();
        #[allow(clippy::cast_possible_truncation, reason = "bounded")]
        let site = self.code.sites.len() as u32;
        self.code.sites.push(MemoSite {
            row_input: false,
            name: name.clone(),
            vars: vars.into(),
            slots: slots.into(),
            primed: primed.into(),
            step: true,
            candidate: true,
        });
        self.site_names.push(name);
        self.push(Node::Memo { site, body })
    }

    /// Whether a primed definition's body is a value its consumers may
    /// use without building it, so that a memo site, which builds it,
    /// would change what is evaluated: a function constructor (applied
    /// through `Node::Beta`, or its `DOMAIN` taken, without being built)
    /// or a symbolic set constructor (`SUBSET`, `\X`, `[S -> T]`, a
    /// record set, `Seq`), whose value is a description and which a
    /// filter over it may rewrite (`Compiler::subset_rewrite`). A filter
    /// or set operation stays eligible: membership in it is decided on the
    /// body through the site (`Compiler::lazy_set`), and an enumeration
    /// streams a filter's body (`Machine::assign_in`); every other
    /// consumer builds it.
    fn structural(&self, body: P) -> bool {
        if self.lambda(body).is_some() {
            return true;
        }
        let mut p = body;
        while let Some(Node::Scope { body: b, .. } | Node::Spec(b)) =
            self.code.nodes.get(p as usize)
        {
            p = *b;
        }
        matches!(
            self.code.nodes.get(p as usize),
            Some(
                Node::Powerset(_)
                    | Node::Product(_)
                    | Node::FcnSet(..)
                    | Node::RecSet(_, _)
                    | Node::Std(StdFn::Seq, _)
            )
        )
    }

    fn apply(&mut self, callee: &OpRef, args: &[Arg], env: usize, mode: Mode) -> Result<P, Error> {
        match callee {
            OpRef::Def(d) => {
                let d = self.redirect(*d);
                let def = self.ir.def(d);
                if self.h.overrides.contains(&d) {
                    return self.def_use(d, env, mode);
                }
                if let Some(op) = def.std {
                    return self.std_apply(op, args, env, mode);
                }
                if args.is_empty() {
                    return self.def_use(d, env, mode);
                }
                if def.recursive {
                    return self.call(d, args, env, mode, false);
                }
                self.inline_apply(d, args, env, env, mode)
            }
            OpRef::Std(op) => {
                if let Some(&t) = self.h.std_redirects.get(op) {
                    return self.apply(&OpRef::Def(t), args, env, mode);
                }
                self.std_apply(*op, args, env, mode)
            }
            OpRef::Param(r) => self.apply_param(*r, args, env, env, mode),
            OpRef::Builtin(op) => self.builtin_apply(*op, args, env, mode),
            // `CONSTANT F(_)` with `F <- D` in the configuration.
            OpRef::Const(c) => match self.h.constants.get(c.index()).cloned().flatten() {
                Some(ConstBinding::Def(_)) if args.is_empty() => self.const_expr(*c, env, mode),
                Some(ConstBinding::Def(d)) => {
                    let body = self.apply(&OpRef::Def(d), args, env, mode)?;
                    self.configured_result(body)
                }
                _ => Err(Error::unsupported(
                    "a constant operator the configuration does not bind to a definition (M1 core)",
                )),
            },
            // The operator is resolved outside the substitution; the
            // arguments are compiled here, and TLC applies the operator in
            // the current (dynamic) context.
            OpRef::Subst(decl) => {
                let (op, aenv) = self.subst_op(*decl, env)?;
                self.apply_in(&op, args, env, aenv, mode)
            }
            OpRef::Unbound(n) => Err(Error::unsupported(format!("the unbound operator {n}"))),
        }
    }

    /// Applies a built-in operator passed as an operator argument (for
    /// example `ReduceSet(\intersect, S, b)` applying `op(x, y)`) to
    /// expression arguments compiled in `env`, as the built-in written
    /// in place would be. Only the value operators of
    /// [`builtin_value_arg`] are applied; the others stay refused.
    fn builtin_apply(
        &mut self,
        op: BuiltinOp,
        args: &[Arg],
        env: usize,
        mode: Mode,
    ) -> Result<P, Error> {
        if !builtin_value_arg(op) {
            return Err(Error::unsupported(format!(
                "the built-in {} as an operator argument (M0 core)",
                op.sany_name()
            )));
        }
        let mut exprs = Vec::with_capacity(args.len());
        for a in args {
            let Arg::Expr { expr, .. } = a else {
                return Err(Error::unsupported(format!(
                    "the built-in {} applied to an operator argument",
                    op.sany_name()
                )));
            };
            exprs.push(*expr);
        }
        if builtin_arity(op) != Some(exprs.len()) {
            return Err(Error::internal(format!(
                "the built-in {} applied to {} arguments",
                op.sany_name(),
                exprs.len()
            )));
        }
        self.builtin(op, &exprs, env, mode)
    }

    /// Inlines a non-recursive operator applied to `args`, which are
    /// compiled in `env`; the operator's lexical parent is found from
    /// `def_env` (the caller's, or where an operator argument was passed).
    fn inline_apply(
        &mut self,
        d: DefId,
        args: &[Arg],
        env: usize,
        def_env: usize,
        mode: Mode,
    ) -> Result<P, Error> {
        let body = self.ir.def(d).body;
        let (inner, reset) = self.inline(d, args, env, def_env, mode)?;
        let b = self.p(body, inner, mode)?;
        if reset.is_empty() {
            Ok(b)
        } else {
            self.push(Node::Scope {
                reset: reset.into(),
                body: b,
            })
        }
    }

    /// Inlines a non-recursive operator applied as an action (see
    /// [`Self::inline_apply`]).
    fn g_inline(&mut self, d: DefId, args: &[Arg], env: usize, def_env: usize) -> Result<G, Error> {
        let body = self.ir.def(d).body;
        let (inner, reset) = self.inline(d, args, env, def_env, Mode::Plain)?;
        let g = self.g(body, inner)?;
        if reset.is_empty() {
            Ok(g)
        } else {
            self.gpush(GNode::Scope {
                reset: reset.into(),
                body: g,
            })
        }
    }

    /// Applies, as an action, an operator resolved from a constant, a
    /// substitution or a parameter; `aenv` is where it was resolved.
    fn g_apply_op(
        &mut self,
        op: &OpRef,
        args: &[Arg],
        e: ExprId,
        env: usize,
        aenv: usize,
    ) -> Result<G, Error> {
        let d = match *op {
            OpRef::Def(d) => d,
            OpRef::Const(c) => match self.h.constants.get(c.index()).cloned().flatten() {
                Some(ConstBinding::Def(d)) => d,
                _ => return self.guard_expr(e, env),
            },
            // TLC's action splitting of a passed built-in (`Op(\/)`,
            // `Op(=)` with a primed operand) is not reproduced.
            OpRef::Builtin(b) => {
                return Err(Error::unsupported(format!(
                    "the built-in {} passed as an operator argument and applied as an action (M1 core)",
                    b.sany_name()
                )));
            }
            _ => return self.guard_expr(e, env),
        };
        let d = self.redirect(d);
        let def = self.ir.def(d);
        if self.h.overrides.contains(&d) || def.std.is_some() || args.is_empty() {
            return self.guard_expr(e, env);
        }
        if def.recursive {
            // A nested one is refused as an operator argument.
            return if def.scope == DefScope::TopLevel {
                self.g_call(d, args, e, env)
            } else {
                self.guard_expr(e, env)
            };
        }
        let def_env = if def.scope == DefScope::TopLevel {
            env
        } else {
            aenv
        };
        self.g_inline(d, args, env, def_env)
    }

    /// An operator argument as a function of `arity` fresh frame slots, for
    /// the standard modules' higher-order operators (`SelectSeq`, the
    /// Folds, ...): the slots, and its body compiled with its parameters
    /// bound to them. The caller sets the slots and evaluates the body for
    /// each element. The body's free slots include the parameter slots,
    /// which the caller's node must treat as bound, as a binder's are.
    ///
    /// The operator is resolved as an application of it would be:
    /// - through operator parameters passed on;
    /// - through constant operators bound in the configuration
    ///   (`F <- D`);
    /// - through `INSTANCE` substitutions.
    ///
    /// A `LAMBDA` or `LET` operator's body is compiled in the environment
    /// where it was written, so it reads the caller's locals. Under a prime
    /// (`mode`) it reads the next state, as the whole call does.
    ///
    /// # Errors
    /// Unsupported for an operator that may have an effect under a prime, a
    /// std or built-in operator passed as the argument (`FoldSet(+, 0, S)`),
    /// a recursive operator, or an expression argument; internal for an arity
    /// mismatch.
    pub(crate) fn op_fn(
        &mut self,
        a: &Arg,
        env: usize,
        arity: usize,
        mode: Mode,
    ) -> Result<(Box<[u32]>, P), Error> {
        let Arg::Op { op, .. } = a else {
            return Err(Error::unsupported(
                "an expression where an operator argument is expected (M1 core)",
            ));
        };
        let (op, aenv, enclosing) = match op {
            OpRef::Param(r) => self.resolve_param(*r, env)?,
            OpRef::Subst(decl) => {
                let (op, aenv) = self.subst_op(*decl, env)?;
                (op, aenv, false)
            }
            op => (op.clone(), env, false),
        };
        let d = match op {
            OpRef::Def(d) => d,
            OpRef::Std(s) => match self.h.std_redirects.get(&s) {
                Some(&t) => t,
                None => return self.std_op_fn(s, arity),
            },
            OpRef::Const(c) => match self.h.constants.get(c.index()).cloned().flatten() {
                Some(ConstBinding::Def(d)) => d,
                _ => {
                    return Err(Error::unsupported(
                        "a constant operator the configuration does not bind to a definition (M1 core)",
                    ));
                }
            },
            _ => {
                return Err(Error::unsupported(
                    "a built-in operator passed to a higher-order operator (M1 core)",
                ));
            }
        };
        let mut d = self.redirect(d);
        if let Some(s) = self.ir.def(d).std {
            match self.h.std_redirects.get(&s) {
                Some(&t) if t != d => d = self.redirect(t),
                _ => {
                    if self.ir.def(d).params.len() != arity {
                        return Err(Error::internal(format!(
                            "{} passed where an operator of {arity} arguments is expected",
                            self.ir.def(d).name
                        )));
                    }
                    return self.std_op_fn(s, arity);
                }
            }
        }
        let def = self.ir.def(d);
        if self.h.overrides.contains(&d) {
            return Err(Error::unsupported(
                "configured operator value passed to a native higher-order operator",
            ));
        }
        if def.std.is_some() || def.recursive {
            return Err(Error::unsupported(
                "a std or recursive operator passed to a higher-order operator (M1 core)",
            ));
        }
        if def.params.len() != arity {
            return Err(Error::internal(format!(
                "{} passed where an operator of {arity} arguments is expected",
                def.name
            )));
        }
        let body = def.body;
        let def_env = if def.scope == DefScope::TopLevel {
            env
        } else {
            aenv
        };
        let parent = self.lexical_parent(d, def_env)?;
        let inner = self.new_env(d, parent);
        let mut slots = Vec::with_capacity(arity);
        for i in 0..arity {
            let slot = self.alloc();
            if let Some(s) = self.envs[inner].slots.get_mut(i) {
                *s = Sb::Flat(slot);
            }
            slots.push(slot);
        }
        let b = self.p(body, inner, mode)?;
        if mode == Mode::Primed
            && (self.info[b as usize].effect || self.calls_act(b, Some(def.effects)))
        {
            return Err(Error::unsupported(
                "an operator argument that may have an effect under a prime (M1 core)",
            ));
        }
        self.enclosing_op_body(b, enclosing, Some(def.effects))?;
        Ok((slots.into(), b))
    }

    /// A value-only standard operator (`+`, `\\o`, ...) passed as an
    /// operator argument, as the `LAMBDA` of its arity that applies it: TLC
    /// passes its `MethodValue`, which the override applies to values.
    /// TLC wraps an error the operator raises there in the override's
    /// `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` report, which the core does
    /// not reproduce: the body is a `Node::Spec`, so any such error is
    /// reported as `unsupported`.
    ///
    /// # Errors
    /// Unsupported for an operator with operator arguments, an effectful
    /// or nullary one, one of another arity, or one the core does not
    /// apply to values.
    fn std_op_fn(&mut self, op: StdOp, arity: usize) -> Result<(Box<[u32]>, P), Error> {
        if crate::stdlib::higher_order(op) || op.impure() || arity == 0 {
            return Err(Error::unsupported(format!(
                "{} passed to a higher-order operator (M1 core)",
                op.qualified_name()
            )));
        }
        if usize::try_from(op.java_arity()).ok() != Some(arity) {
            return Err(Error::unsupported(format!(
                "{} passed where an operator of {arity} arguments is expected",
                op.qualified_name()
            )));
        }
        let mut slots = Vec::with_capacity(arity);
        let mut ps = Vec::with_capacity(arity);
        for _ in 0..arity {
            let slot = self.alloc();
            slots.push(slot);
            ps.push(self.push(Node::Slot(slot))?);
        }
        let body = self.std_node(op, ps, None)?;
        let body = self.push(Node::Spec(body))?;
        Ok((slots.into(), body))
    }

    /// The operator argument an operator parameter is bound to, following
    /// parameters passed on and recursive LET-function views. The original
    /// argument environment is retained; the boolean records a function view.
    fn resolve_param(
        &mut self,
        r: LocalRef,
        look_env: usize,
    ) -> Result<(OpRef, usize, bool), Error> {
        let mut r = r;
        let mut look = look_env;
        let mut enclosing = false;
        loop {
            let fe = self.frame_env(look, r.up)?;
            // A recursive LET function is compiled for the bindings of its
            // enclosing activation alone, so it can read them. A recursive
            // operator is not.
            if !enclosing && self.lifts.last().is_some_and(|l| fe < l.floor) {
                enclosing = self
                    .lifts
                    .iter()
                    .filter(|l| fe < l.floor)
                    .all(|l| matches!(self.ir.def(l.def).scope, DefScope::LetValue { .. }));
                if !enclosing {
                    return Err(Error::unsupported(
                        "an enclosing operator parameter inside a recursive LET definition (M1 core)",
                    ));
                }
            }
            let mut binding = self.envs[fe].slots.get(r.slot.index());
            while let Some(Sb::Enclosing { env, slot }) = binding {
                // This is compile-time operator metadata, not a captured
                // runtime value. The inlined body still resolves every value
                // through `local`/`capture` in its original environment.
                enclosing = true;
                binding = self.envs[*env].slots.get(*slot);
            }
            let Some(Sb::OpArg { op, env }) = binding.cloned() else {
                return Err(Error::unsupported(
                    "an operator parameter of a recursive operator (M1 core)",
                ));
            };
            match op {
                OpRef::Param(r2) => {
                    r = r2;
                    look = env;
                }
                // An operator the instance received, passed on.
                OpRef::Subst(decl) => {
                    let (op, env) = self.subst_op(decl, env)?;
                    return Ok((op, env, enclosing));
                }
                op => return Ok((op, env, enclosing)),
            }
        }
    }

    /// Refuses an effect of an operator argument that a recursive function
    /// applies: it would hide behind the function's call node. `effects` are
    /// those of the operator itself. The calls of its arguments are the
    /// function's own, as in `op(y, f[n - 1])`.
    fn enclosing_op_body(
        &mut self,
        body: P,
        enclosing: bool,
        effects: Option<dive_ir::Effects>,
    ) -> Result<(), Error> {
        if !enclosing {
            return Ok(());
        }
        if self.info[body as usize].effect {
            return Err(Error::unsupported(
                "an enclosing operator argument with effects inside a recursive function (M1 core)",
            ));
        }
        self.note_calls(body, effects);
        Ok(())
    }

    /// Records in [`Self::late_calls`] that `p` calls a compiled function
    /// that can have an effect. `Info` does not follow the call; `effects`,
    /// those of the source, do.
    fn note_calls(&mut self, p: P, effects: Option<dive_ir::Effects>) {
        self.late_calls |= self.calls_act(p, effects);
    }

    /// Whether `p` calls a compiled function that can have an effect, as
    /// far as [`Self::note_calls`] knows.
    fn calls_act(&self, p: P, effects: Option<dive_ir::Effects>) -> bool {
        let acts = dive_ir::Effects::IMPURE
            .union(dive_ir::Effects::LIVE_TLCGET)
            .union(dive_ir::Effects::OPEN);
        self.info[p as usize].calls
            && (!self.h.redirects.is_empty() || effects.is_none_or(|e| e.intersects(acts)))
    }

    /// Applies an operator parameter: the operator argument bound to it.
    /// The arguments are compiled in `env`; the parameter is looked up from
    /// `look_env`. TLC applies the argument as a closure over the caller's
    /// context, which inlining it there reproduces.
    fn apply_param(
        &mut self,
        r: LocalRef,
        args: &[Arg],
        env: usize,
        look_env: usize,
        mode: Mode,
    ) -> Result<P, Error> {
        let (op, aenv, enclosing) = self.resolve_param(r, look_env)?;
        let body = self.apply_in(&op, args, env, aenv, mode)?;
        // A built-in has no body of its own: its application is the
        // built-in written in place, over arguments compiled in `env`,
        // so any recursive call or effect in it is the caller's own and
        // nothing is hidden behind an enclosing callback.
        if !matches!(op, OpRef::Builtin(_)) {
            let effects = match &op {
                OpRef::Def(d) => Some(self.ir.def(self.redirect(*d)).effects),
                _ => None,
            };
            self.enclosing_op_body(body, enclosing, effects)?;
        }
        Ok(body)
    }

    /// Applies the resolved operator `op` to arguments compiled in `env`. The
    /// body of a `LAMBDA` or `LET` operator reads `aenv`, where it is written.
    fn apply_in(
        &mut self,
        op: &OpRef,
        args: &[Arg],
        env: usize,
        aenv: usize,
        mode: Mode,
    ) -> Result<P, Error> {
        match op {
            OpRef::Param(_) | OpRef::Subst(_) => {
                Err(Error::internal("an unresolved operator argument"))
            }
            OpRef::Def(d) => {
                let d = self.redirect(*d);
                let def = self.ir.def(d);
                if def.std.is_some() || def.scope == DefScope::TopLevel {
                    self.apply(&OpRef::Def(d), args, env, mode)
                } else if def.recursive {
                    Err(Error::unsupported(
                        "a recursive LET operator passed as an operator argument (M1 core)",
                    ))
                } else {
                    self.inline_apply(d, args, env, aenv, mode)
                }
            }
            OpRef::Builtin(b) => self.builtin_apply(*b, args, env, mode),
            OpRef::Std(_) | OpRef::Const(_) | OpRef::Unbound(_) => self.apply(op, args, env, mode),
        }
    }

    /// Binds an inlined operator's parameters: returns its environment and
    /// the thunk slots to reset on entry.
    fn inline(
        &mut self,
        d: DefId,
        args: &[Arg],
        env: usize,
        def_env: usize,
        mode: Mode,
    ) -> Result<(usize, Vec<u32>), Error> {
        let def = self.ir.def(d);
        if def.params.len() != args.len() {
            return Err(Error::internal(format!(
                "{} applied to {} arguments",
                def.name,
                args.len()
            )));
        }
        let parent = self.lexical_parent(d, def_env)?;
        let inner = self.new_env(d, parent);
        let mut reset = Vec::new();
        self.stats.inlined += 1;
        for (i, a) in args.iter().enumerate() {
            let expr = match a {
                Arg::Expr { expr, .. } => expr,
                Arg::Op { op, .. } => {
                    if let Some(s) = self.envs[inner].slots.get_mut(i) {
                        *s = Sb::OpArg {
                            op: op.clone(),
                            env,
                        };
                    }
                    continue;
                }
            };
            let before = self.readings.clone();
            let cp = self.p(*expr, env, mode)?;
            let how = if self.opts.eager && self.is_trivial(cp) {
                self.stats.aliased += 1;
                ArgHow::Alias(cp)
            } else if self.info[cp as usize].primed == 0 {
                self.stats.thunks += 1;
                let slot = self.alloc();
                reset.push(slot);
                self.thunk_origins.insert((self.frame, slot), self.origin());
                ArgHow::Thunk(slot, self.keep_filters(cp, &mut reset)?)
            } else {
                // Each use evaluates it again and counts what it reads.
                self.readings = before;
                ArgHow::ByName
            };
            if let Some(s) = self.envs[inner].slots.get_mut(i) {
                *s = Sb::Arg {
                    expr: *expr,
                    env,
                    how,
                };
            }
        }
        Ok((inner, reset))
    }

    /// A recursive operator call. Under a prime, `op(a)'` is `op` applied to
    /// `a'` and evaluated in the next state: the call is of `op`'s
    /// next-state variant, whose body is compiled primed. A prime or
    /// `ENABLED` inside that body stays refused (a doubly primed expression,
    /// a primed `ENABLED`).
    ///
    /// An `action` is compiled as one too (`GNode::Call`), as is every call
    /// of `d` inside its own action.
    fn call(
        &mut self,
        d: DefId,
        args: &[Arg],
        env: usize,
        mode: Mode,
        action: bool,
    ) -> Result<P, Error> {
        let action =
            action || (mode == Mode::Plain && self.lifts.iter().any(|l| l.action && l.def == d));
        // Inside `ENABLED` an operand that reads the successor reads the
        // query's, not the one its caller has built, and an action reads the
        // one it is building. An operator that can ask or assign gets such
        // an operand unevaluated.
        let lazy = action || self.queries(d, mode);
        let eager = if lazy {
            None
        } else {
            Some(self.fun(d, env, mode, 0, false)?)
        };
        let mut late = 0u64;
        let mut ps = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let Arg::Expr { expr, .. } = a else {
                return Err(Error::unsupported("operator arguments (M0 core)"));
            };
            // TLC passes a recursive operator's arguments lazily; the core
            // evaluates them at the call, speculatively.
            let a = self.p(*expr, env, mode)?;
            let a = if lazy && self.info[a as usize].primed != 0 {
                if i >= 64 {
                    return Err(Error::unsupported(
                        "a recursive operator of more than 64 parameters (M1 core)",
                    ));
                }
                late |= 1 << i;
                self.late_operand(|c| c.p(*expr, env, mode))?
            } else if self.is_trivial(a) {
                a
            } else {
                self.stats.speculative += 1;
                self.push(Node::Spec(a))?
            };
            ps.push(a);
        }
        let fun = match (eager, self.enclosing_fun(d, env, mode, late, action)?) {
            (Some(fun), _) | (None, Some(fun)) => fun,
            (None, None) => self.fun(d, env, mode, late, action)?,
        };
        // The function can take more operands lazily than this call asked.
        let taken = self.late_params(fun);
        for (i, a) in (0u32..).zip(args) {
            if taken & !late & 1u64.checked_shl(i).unwrap_or(0) != 0
                && let Arg::Expr { expr, .. } = a
            {
                ps[i as usize] = self.late_operand(|c| c.p(*expr, env, mode))?;
            }
        }
        let late = late | taken;
        for (i, a) in (0u32..).zip(args) {
            if late.checked_shr(i).is_some_and(|bits| bits & 1 != 0)
                && let Arg::Expr { expr, .. } = a
            {
                self.late_generator(fun, i, ps[i as usize], |c| c.g(*expr, env))?;
            }
        }
        let call = self.fun_call(fun, ps)?;
        self.level_argument(call, args.len())?;
        Ok(call)
    }

    /// The function being compiled, when it is of the nested definition `d`
    /// that a call in `env` applies. It passes its captures only to itself,
    /// so it must do for this call too: one that has not all of the lazy
    /// parameters `late`, or is no `action`, is compiled again.
    fn enclosing_fun(
        &mut self,
        d: DefId,
        env: usize,
        mode: Mode,
        late: u64,
        action: bool,
    ) -> Result<Option<u32>, Error> {
        let Some(l) = self.lifts.last() else {
            return Ok(None);
        };
        let (fun, has) = (l.fun, (l.late, l.action));
        if l.def != d || l.parent.is_none() {
            return Ok(None);
        }
        let key = (
            d,
            mode,
            self.init_mode,
            self.lexical_parent(d, env)?,
            self.context(),
        );
        if self.funs.get(&(key, has.0, has.1)) != Some(&fun) {
            return Ok(None);
        }
        if late & !has.0 != 0 || (action && !has.1) {
            let needs = self.needs.entry(fun).or_default();
            needs.late |= late;
            needs.action |= action;
        }
        Ok(Some(self.reenter(fun)))
    }

    /// The parameters of `fun` that are lazy operands, as bits.
    fn late_params(&self, fun: u32) -> u64 {
        if let Some(l) = self.lifts.iter().find(|l| l.fun == fun) {
            return l.late;
        }
        self.code.funs.get(fun as usize).map_or(0, |f| {
            (0..f.params.min(64))
                .zip(&*f.late)
                .filter(|&(_, &late)| late)
                .fold(0, |bits, (i, _)| bits | 1 << i)
        })
    }

    /// A recursive operator used as an action: the expression `e` applies
    /// `d` to `args`. One whose body assigns nothing is a predicate, tested
    /// once.
    fn g_call(&mut self, d: DefId, args: &[Arg], e: ExprId, env: usize) -> Result<G, Error> {
        let def = self.ir.def(d);
        // `ENABLED` in an initial predicate reads the state being built
        // as complete, which an operand read there cannot follow.
        if self.init_mode && def.effects.intersects(dive_ir::Effects::USES_ENABLED) {
            return self.guard_expr(e, env);
        }
        let parent = self.lexical_parent(d, env)?;
        let mut acts = self.reads_next(def.level) || self.scope_reads_next(parent);
        for a in args {
            if acts {
                break;
            }
            if let Arg::Expr { expr, .. } = a {
                let p = self.twin(*expr, env)?;
                acts = self.info[p as usize].primed != 0;
            }
        }
        if !acts {
            return self.guard_expr(e, env);
        }
        let call = self.call(d, args, env, Mode::Plain, true)?;
        let Some(&Node::Call { fun, .. }) = self.code.nodes.get(call as usize) else {
            return Err(Error::internal("a recursive call that is not one"));
        };
        if !self.open_funs.contains(&fun) && !self.assigning.contains(&fun) {
            // An operand it does not read may read a variable that has no
            // value yet.
            let lazy = self
                .code
                .funs
                .get(fun as usize)
                .is_some_and(|f| !f.late.is_empty());
            return if lazy {
                self.guard(call)
            } else {
                self.guard_expr(e, env)
            };
        }
        // It can have several successors.
        self.branch();
        self.gpush(GNode::Call(call))
    }

    /// Whether the action `g` of `fun` can assign a variable. A call of a
    /// function still being compiled may.
    fn assigns(&self, fun: u32, g: G) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut stack = vec![g];
        while let Some(g) = stack.pop() {
            if !seen.insert(g) {
                continue;
            }
            match self.code.gnodes.get(g as usize) {
                None | Some(GNode::Guard(_) | GNode::LabelGuard(..)) => {}
                Some(GNode::Conj(items) | GNode::LabelArm(items, _)) => {
                    stack.extend(items.iter().map(|&(g, _)| g));
                }
                Some(GNode::Disj(items)) => stack.extend(items.iter().copied()),
                Some(GNode::If { then, other, .. }) => stack.extend([*then, *other]),
                Some(GNode::Case { arms, other }) => {
                    stack.extend(arms.iter().map(|&(_, g)| g).chain(*other));
                }
                Some(
                    GNode::Exists { body, .. }
                    | GNode::Forall { body, .. }
                    | GNode::FcnAction { body, .. }
                    | GNode::Scope { body, .. }
                    | GNode::Implies { rhs: body, .. },
                ) => stack.push(*body),
                Some(GNode::Call(call)) => match self.code.nodes.get(*call as usize) {
                    Some(&Node::Call { fun: f, .. }) if f == fun => {}
                    _ => return true,
                },
                Some(
                    GNode::Composition { .. }
                    | GNode::LateTarget { .. }
                    | GNode::LateAction { .. }
                    | GNode::Assign { .. }
                    | GNode::AssignIn { .. }
                    | GNode::AssignInRaw { .. }
                    | GNode::Unchanged(_)
                    | GNode::StepBox { .. }
                    | GNode::StepAngle { .. },
                ) => return true,
            }
        }
        false
    }

    /// The function of the recursive operator `d` whose parameters `late`,
    /// as bits, are lazy operands, compiled as an `action` too or not.
    fn fun(
        &mut self,
        d: DefId,
        call_env: usize,
        mode: Mode,
        late: u64,
        action: bool,
    ) -> Result<u32, Error> {
        let key = (
            (
                d,
                mode,
                self.init_mode,
                self.lexical_parent(d, call_env)?,
                self.context(),
            ),
            late,
            action,
        );
        if let Some(&f) = self.funs.get(&key) {
            return Ok(self.reenter(f));
        }
        self.nest(d)?;
        let mut needs = Needs {
            late,
            action,
            next: false,
        };
        loop {
            let id = self.fun_for(d, call_env, key.0, needs)?;
            let Some(missing) = self.discarded(id) else {
                self.funs.insert(key, id);
                return Ok(id);
            };
            needs.late |= missing.late;
            needs.action |= missing.action;
            needs.next |= missing.next;
        }
    }

    /// What `fun`, just compiled, needs beyond what it was compiled for, if
    /// anything. It is not used then, and neither is a function compiled
    /// inside it, which can call it.
    fn discarded(&mut self, fun: u32) -> Option<Needs> {
        let needs = self.needs.remove(&fun)?;
        self.funs.retain(|_, &mut f| f < fun);
        self.recfuns.retain(|_, &mut f| f < fun);
        Some(needs)
    }

    /// Compiles the recursive operator `d` for `needs`. It can turn out to
    /// need more (`Self::needs`); then its calls are not complete.
    fn fun_for(
        &mut self,
        d: DefId,
        call_env: usize,
        key: RecKey,
        needs: Needs,
    ) -> Result<u32, Error> {
        let Needs { late, action, next } = needs;
        let mode = key.1;
        let def = self.ir.def(d);
        #[allow(clippy::cast_possible_truncation, reason = "bounded")]
        let id = self.code.funs.len() as u32;
        #[allow(
            clippy::cast_possible_truncation,
            reason = "parameter counts are small"
        )]
        let params = def.params.len() as u32;
        self.code.funs.push(Fun {
            name: def.name.clone(),
            params,
            frame: params,
            body: 0,
            action: None,
            caps: Box::new([]),
            late: Box::new([]),
        });
        self.funs.insert((key, late, action), id);
        self.open_fun(id, mode, def.level);
        if late != 0 || next {
            self.next_funs.insert(id);
        }
        let saved_slot = self.next_slot;
        let saved_resets = std::mem::take(&mut self.reset_stack);
        let saved_cache = std::mem::take(&mut self.def_cache);
        let saved_at = std::mem::take(&mut self.at_stack);
        self.next_slot = params;
        let saved_frame = self.new_frame();
        let (env, lifted) = match self.begin_fun(d, id, call_env, mode, late, action) {
            Ok(x) => x,
            Err(e) => {
                self.frame = saved_frame;
                self.next_slot = saved_slot;
                self.reset_stack = saved_resets;
                self.def_cache = saved_cache;
                self.at_stack = saved_at;
                return Err(e);
            }
        };
        for i in 0..def.params.len() {
            #[allow(
                clippy::cast_possible_truncation,
                reason = "parameter counts are small"
            )]
            let s = if late.checked_shr(i as u32).is_some_and(|bits| bits & 1 != 0) {
                Sb::Late {
                    slot: i as u32,
                    arg: i as u32,
                }
            } else {
                Sb::Flat(i as u32)
            };
            if let Some(x) = self.envs[env].slots.get_mut(i) {
                *x = s;
            }
        }
        // The body is compiled once for all calls.
        let twin = std::mem::take(&mut self.twin);
        let body = self.fun_body(def.body, env, mode, action);
        self.twin = twin;
        let ended = self.end_fun(id, lifted);
        self.frame = saved_frame;
        let frame = self.next_slot;
        self.next_slot = saved_slot;
        self.reset_stack = saved_resets;
        self.def_cache = saved_cache;
        self.at_stack = saved_at;
        self.open_funs.remove(&id);
        let (action, body) = body?;
        ended?;
        if self.needs.contains_key(&id) {
            self.reentered_funs.remove(&id);
            return Ok(id);
        }
        if !self.note_next_reads(id, &[body]) {
            return Ok(id);
        }
        if mode == Mode::Primed && self.info[body as usize].effect {
            return Err(Error::unsupported(
                "an effectful recursive operator under a prime (M1 core)",
            ));
        }
        if let Some(g) = action {
            self.complete_action(id, g);
        }
        self.complete_fun(id, body, frame);
        Ok(id)
    }

    /// A recursive operator's body, as an `action` too or not.
    fn fun_body(
        &mut self,
        body: ExprId,
        env: usize,
        mode: Mode,
        action: bool,
    ) -> Result<(Option<G>, P), Error> {
        if action {
            let g = self.g(body, env)?;
            Ok((Some(g), self.twin(body, env)?))
        } else {
            Ok((None, self.p(body, env, mode)?))
        }
    }

    /// Records the completed action of `fun`, and whether it assigns.
    fn complete_action(&mut self, fun: u32, action: G) {
        if self.assigns(fun, action) {
            self.assigning.insert(fun);
        }
        if let Some(f) = self.code.funs.get_mut(fun as usize) {
            f.action = Some(action);
        }
    }

    /// Records the completed body and frame size of `fun`, and its
    /// [`Self::fun_summary`].
    fn complete_fun(&mut self, fun: u32, body: P, frame: u32) {
        if let Some(f) = self.code.funs.get_mut(fun as usize) {
            f.body = body;
            f.frame = frame;
        }
        if let Some(vars) = self.fun_summary(fun, body) {
            self.fun_reads.insert(fun, vars);
        }
    }

    /// The unprimed variables that evaluating `body`, the completed body of
    /// `fun`, can read, when that is provably a function of the call's
    /// frame and those variables alone; `None` otherwise.
    ///
    /// A node without calls contributes its own read set. A recursive call
    /// of `fun` itself contributes only its arguments: the reads of `fun`
    /// are the least set closed under its body, and a self-call adds
    /// nothing beyond that set. A call of another completed function
    /// contributes that function's summary. Anything else (an effect, a
    /// nested `ENABLED` or composition query, a call of an open or
    /// unsummarized function) gives `None`, and calls of `fun` keep reading
    /// every variable.
    fn fun_summary(&self, fun: u32, body: P) -> Option<u64> {
        let mut vars = 0u64;
        let mut seen = std::collections::HashSet::new();
        let mut stack = vec![body];
        while let Some(p) = stack.pop() {
            if !seen.insert(p) {
                continue;
            }
            let info = self.info.get(p as usize)?;
            if info.effect || info.nested_query {
                return None;
            }
            if !info.calls {
                vars |= info.vars;
                continue;
            }
            let node = self.code.nodes.get(p as usize)?;
            match node {
                Node::Call { fun: g, .. } if *g != fun => {
                    if self.open_funs.contains(g) {
                        return None;
                    }
                    vars |= *self.fun_reads.get(g)?;
                }
                Node::Enabled { .. } | Node::Composition { .. } => return None,
                _ => {}
            }
            push_operands(node, &mut stack);
        }
        Some(vars)
    }

    /// A call of `fun` found compiled: notes a call from inside its own
    /// compilation.
    fn reenter(&mut self, fun: u32) -> u32 {
        if self.open_funs.contains(&fun) {
            self.reentered_funs.insert(fun);
        }
        fun
    }

    /// Starts compiling `fun`, a `mode` variant of a definition at `level`.
    fn open_fun(&mut self, fun: u32, mode: Mode, level: Level) {
        if mode == Mode::Primed {
            self.primed_funs.insert(fun);
        }
        if mode == Mode::Primed || self.reads_next(level) {
            self.next_funs.insert(fun);
        }
        self.open_funs.insert(fun);
    }

    /// Whether a plain-mode function of a definition at `level`, in the
    /// active substitutions, may read primed variables: an action-level
    /// definition, or a state-level one while compiling an initial
    /// predicate (which reads the state being built as primed), or any
    /// definition under a substitution whose value is at that level.
    fn reads_next(&self, level: Level) -> bool {
        let at = if self.init_mode {
            Level::State
        } else {
            Level::Action
        };
        level >= at
            || self.substs.iter().any(|s| match &s.value {
                Ok(Arg::Expr { expr, .. }) => self.ir.node(*expr).level >= at,
                Ok(Arg::Op { level, .. }) => *level >= at,
                Err(p) => self.info.get(*p as usize).is_none_or(|i| i.primed != 0),
            })
    }

    /// Records that a call of `fun` reads primed variables when its compiled
    /// `parts` do, although [`Self::reads_next`] did not predict it. Calls
    /// compiled while `fun` was open assumed it did not, so then the
    /// function must be compiled again (`Self::needs`), and this is `false`.
    fn note_next_reads(&mut self, fun: u32, parts: &[P]) -> bool {
        let reentered = self.reentered_funs.remove(&fun);
        if self.next_funs.contains(&fun) || parts.iter().all(|&p| self.info[p as usize].primed == 0)
        {
            return true;
        }
        if reentered {
            self.needs.entry(fun).or_default().next = true;
            return false;
        }
        self.next_funs.insert(fun);
        true
    }

    /// A [`crate::stdlib`] operator with operator arguments
    /// (`Node::LibHo`): each operator argument is compiled with
    /// [`Self::op_fn`] at the arity the library expects.
    fn lib_ho(&mut self, op: StdOp, args: &[Arg], env: usize, mode: Mode) -> Result<P, Error> {
        let mut out = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            match (crate::stdlib::op_arity(op, i), a) {
                (Some(arity), _) => {
                    let (params, body) = self.op_fn(a, env, arity, mode)?;
                    if crate::stdlib::takes_op_value(op)
                        && matches!(self.code.nodes.get(body as usize), Some(Node::Const(_)))
                    {
                        return Err(Error::unsupported(format!(
                            "{} with an operator whose body is constant: TLC may fail to apply it",
                            op.qualified_name()
                        )));
                    }
                    out.push(LibArg::Op { params, body });
                }
                (None, Arg::Expr { expr, .. }) => {
                    out.push(LibArg::Value(self.p(*expr, env, mode)?));
                }
                (None, Arg::Op { .. }) => {
                    return Err(Error::unsupported(format!(
                        "{} with an operator where a value is expected",
                        op.qualified_name()
                    )));
                }
            }
        }
        self.push(Node::LibHo(op, out.into()))
    }

    /// Records whether a value-only library call can replace a repeated-demand
    /// TLA+ definition without changing argument effects.
    fn lib_node(&self, op: StdOp, args: Vec<P>) -> Node {
        let repeatable_args = args.iter().all(|&p| {
            let info = &self.info[p as usize];
            // Calls and free slots can hide effects in a callee or capture.
            !info.effect && !info.calls && info.free.is_empty()
        });
        Node::Lib {
            op,
            args: args.into(),
            repeatable_args,
        }
    }

    fn std_apply(&mut self, op: StdOp, args: &[Arg], env: usize, mode: Mode) -> Result<P, Error> {
        if let Some(&t) = self.h.std_redirects.get(&op) {
            return if args.is_empty() {
                self.def_use(t, env, mode)
            } else {
                self.apply(&OpRef::Def(t), args, env, mode)
            };
        }
        if crate::stdlib::higher_order(op) {
            return self.lib_ho(op, args, env, mode);
        }
        // TLC evaluates a primed expression in the successor state, so a
        // primed `TLCGet("level")` is the successor's level, which the core
        // does not track: `Machine::level` is the source's in a step.
        if mode == Mode::Primed
            && op == StdOp::TlcTLCGet
            && !matches!(args, [Arg::Expr { expr, .. }]
                if matches!(&self.ir.node(*expr).expr, Expr::Num(_))
                    || matches!(&self.ir.node(*expr).expr, Expr::Str(k) if k.as_ref() != "level"))
        {
            return Err(Error::unsupported(
                "TLCGet(\"level\") under a prime, which TLC evaluates at the successor's level (M1 core)",
            ));
        }
        let exit_read = if op == StdOp::TlcTLCSet {
            self.exit_condition_read(args)
        } else {
            None
        };
        let outer = self.exit_read;
        if op == StdOp::TlcTLCSet {
            self.exit_read = exit_read;
        }
        let mut ps = Vec::with_capacity(args.len());
        for a in args {
            let Arg::Expr { expr, .. } = a else {
                self.exit_read = outer;
                return Err(Error::unsupported(format!(
                    "{} with an operator argument",
                    op.qualified_name()
                )));
            };
            match self.p(*expr, env, mode) {
                Ok(p) => ps.push(p),
                Err(error) => {
                    self.exit_read = outer;
                    return Err(error);
                }
            }
        }
        if op == StdOp::TlcTLCSet {
            // A read the condition did not consume was compiled elsewhere.
            if exit_read.is_some() && self.exit_read.is_some() {
                self.effects.duration_outside_exit = true;
            }
            self.exit_read = outer;
        }
        self.std_node(op, ps, Some(args))
    }

    /// The standard operator `callee` names, unless the run overrides or
    /// redirects it.
    fn std_callee(&self, callee: &OpRef) -> Option<StdOp> {
        match callee {
            OpRef::Def(d) => {
                let d = self.redirect(*d);
                if self.h.overrides.contains(&d) {
                    return None;
                }
                self.ir.def(d).std
            }
            OpRef::Std(op) if !self.h.std_redirects.contains_key(op) => Some(*op),
            _ => None,
        }
    }

    /// The `"duration"` literal of `e` when `e` is `TLCGet("duration")`.
    fn duration_read(&self, e: ExprId) -> Option<ExprId> {
        let Expr::Apply { callee, args } = &self.ir.node(e).expr else {
            return None;
        };
        let [Arg::Expr { expr: key, .. }] = args.as_ref() else {
            return None;
        };
        (self.std_callee(callee) == Some(StdOp::TlcTLCGet)
            && matches!(&self.ir.node(*key).expr, Expr::Str(k) if k.as_ref() == "duration"))
        .then_some(*key)
    }

    /// The `"duration"` literal read by `TLCSet("exit", c)` when `c` is a
    /// comparison (`<`, `<=`, `>`, `>=`, `=`, `/=`) of `TLCGet("duration")`
    /// with an operand that does not read it. Both operands are always
    /// evaluated and `TLCSet` returns `TRUE`, so the elapsed time decides
    /// only whether the run stops (D-057).
    fn exit_condition_read(&self, args: &[Arg]) -> Option<ExprId> {
        let [Arg::Expr { expr: key, .. }, Arg::Expr { expr: cond, .. }] = args else {
            return None;
        };
        if !matches!(&self.ir.node(*key).expr, Expr::Str(k) if k.as_ref() == "exit") {
            return None;
        }
        let (a, b) = match &self.ir.node(*cond).expr {
            Expr::Apply { callee, args } => {
                let comparison = matches!(
                    self.std_callee(callee),
                    Some(
                        StdOp::NaturalsLt
                            | StdOp::IntegersLt
                            | StdOp::NaturalsLeq
                            | StdOp::IntegersLeq
                            | StdOp::NaturalsGt
                            | StdOp::IntegersGt
                            | StdOp::NaturalsGeq
                            | StdOp::IntegersGeq
                    )
                );
                match args.as_ref() {
                    [Arg::Expr { expr: a, .. }, Arg::Expr { expr: b, .. }] if comparison => {
                        (*a, *b)
                    }
                    _ => return None,
                }
            }
            Expr::Builtin {
                op: BuiltinOp::Eq | BuiltinOp::Neq,
                args,
            } => match args.as_ref() {
                [a, b] => (*a, *b),
                _ => return None,
            },
            _ => return None,
        };
        match (self.duration_read(a), self.duration_read(b)) {
            (Some(k), None) | (None, Some(k)) => Some(k),
            _ => None,
        }
    }

    /// The node of the value-only standard operator `op` applied to the
    /// compiled arguments `ps`; `args` are their source arguments, absent
    /// when the operator is applied by a higher-order operator to values.
    fn std_node(&mut self, op: StdOp, ps: Vec<P>, args: Option<&[Arg]>) -> Result<P, Error> {
        use StdOp as S;
        let arg = |i: usize| {
            ps.get(i)
                .copied()
                .ok_or_else(|| Error::internal("missing argument"))
        };
        let arith = |o: Arith| -> Result<Node, Error> { Ok(Node::Arith(o, arg(0)?, arg(1)?)) };
        let cmp = |o: Cmp| -> Result<Node, Error> { Ok(Node::Cmp(o, arg(0)?, arg(1)?)) };
        let n = match op {
            S::NaturalsPlus | S::IntegersPlus => arith(Arith::Add)?,
            S::NaturalsMinus | S::IntegersMinus => arith(Arith::Sub)?,
            S::NaturalsTimes | S::IntegersTimes => arith(Arith::Mul)?,
            S::IntegersDiv => arith(Arith::Div)?,
            S::NaturalsDiv => arith(Arith::DivNaturals)?,
            S::NaturalsMod | S::IntegersMod => arith(Arith::Mod)?,
            S::NaturalsExpt | S::IntegersExpt => arith(Arith::Pow)?,
            S::NaturalsLt | S::IntegersLt => cmp(Cmp::Lt)?,
            S::NaturalsLeq | S::IntegersLeq => cmp(Cmp::Le)?,
            S::NaturalsGt | S::IntegersGt => cmp(Cmp::Gt)?,
            S::NaturalsGeq | S::IntegersGeq => cmp(Cmp::Ge)?,
            S::NaturalsDotDot | S::IntegersDotDot => Node::Range(arg(0)?, arg(1)?),
            S::IntegersNeg => Node::Neg(arg(0)?),
            S::NaturalsNat | S::IntegersNat => {
                let h = self.m.heap.symbolic(Kind::Nat, 0, &[]);
                let h = self.m.heap.intern_const(h)?;
                Node::Const(h)
            }
            S::IntegersInt => {
                let h = self.m.heap.symbolic(Kind::Int, 0, &[]);
                let h = self.m.heap.intern_const(h)?;
                Node::Const(h)
            }
            S::SequencesLen => Node::Std(StdFn::Len, ps.into()),
            S::SequencesHead => Node::Std(StdFn::Head, ps.into()),
            S::SequencesTail => Node::Std(StdFn::Tail, ps.into()),
            S::SequencesAppend => Node::Std(StdFn::Append, ps.into()),
            S::SequencesConcat => Node::Std(StdFn::Concat, ps.into()),
            S::SequencesSubSeq => Node::Std(StdFn::SubSeq, ps.into()),
            S::SequencesSeq => Node::Std(StdFn::Seq, ps.into()),
            S::FiniteSetsCardinality => Node::Std(StdFn::Cardinality, ps.into()),
            S::FiniteSetsIsFiniteSet => Node::Std(StdFn::IsFiniteSet, ps.into()),
            S::BagsEmptyBag => Node::Std(StdFn::EmptyBag, ps.into()),
            S::BagsSetToBag => Node::Std(StdFn::SetToBag, ps.into()),
            S::BagsBagToSet => Node::Std(StdFn::BagToSet, ps.into()),
            S::BagsBagIn => Node::Std(StdFn::BagIn, ps.into()),
            S::BagsCopiesIn => Node::Std(StdFn::CopiesIn, ps.into()),
            S::TlcTLCGet => {
                // TLC wraps an error raised while evaluating the argument as
                // TLCGet's own (`TLCGetEval`), so the argument is a literal;
                // `"level"` is the engine's, any other key a register.
                let lit = match args {
                    Some([Arg::Expr { expr, .. }]) => match &self.ir.node(*expr).expr {
                        Expr::Str(k) => Some((k.as_ref() != "level", k.as_ref() != "level")),
                        Expr::Num(_) => Some((true, false)),
                        _ => None,
                    },
                    _ => None,
                };
                let Some((register, changes)) = lit else {
                    return Err(Error::unsupported(
                        "TLCGet of an expression other than a literal, whose errors TLC reports inside TLCGet (M1 core)",
                    ));
                };
                self.effects.registers |= register;
                self.effects.register_changes |= changes;
                self.effects.level |= !register;
                if !register {
                    self.level_keys.extend(ps.iter().copied());
                }
                if let Some([Arg::Expr { expr, .. }]) = args
                    && matches!(&self.ir.node(*expr).expr, Expr::Str(k) if k.as_ref() == "duration")
                {
                    if self.exit_read == Some(*expr) {
                        self.exit_read = None;
                    } else {
                        self.effects.duration_outside_exit = true;
                    }
                }
                self.lib_node(op, ps)
            }
            S::TlcJavaTime => {
                // One value for the whole run (D-054), so a constant.
                let Some(time) = self.h.java_time else {
                    return Err(Error::unsupported(
                        "TLC!JavaTime (this run fixes no JavaTime value)",
                    ));
                };
                Node::Const(
                    Handle::int(i64::from(time))
                        .ok_or_else(|| Error::internal("JavaTime outside the inline integers"))?,
                )
            }
            other if crate::stdlib::implements(other) => self.lib_node(other, ps),
            other => {
                return Err(Error::unsupported(format!(
                    "the standard operator {} (M0 core)",
                    other.qualified_name()
                )));
            }
        };
        self.push(n)
    }

    /// UNION of enumerations combines their elements eagerly. With an
    /// interval among its operands even a singleton union stays lazy.
    fn initial_union(&self, args: &[ExprId], env: usize) -> InitialSet {
        let [arg] = args else {
            return InitialSet::Uncertain;
        };
        let items = match &self.ir.node(*arg).expr {
            Expr::SetEnum(items) => items,
            Expr::Builtin {
                op: BuiltinOp::PowerSet,
                ..
            } => return InitialSet::Lazy,
            _ => return InitialSet::Uncertain,
        };
        let mut form = InitialSet::Ordinary;
        for &member in items {
            let mut item = member;
            if let Expr::Local(r) = self.ir.node(item).expr
                && let Ok(fe) = self.frame_env(env, r.up)
                && let Some(Sb::LetVal { def, .. }) = self.envs[fe].slots.get(r.slot.index())
            {
                item = self.ir.def(*def).body;
            }
            while let Expr::If { cond, then, other } = self.ir.node(item).expr
                && let Expr::Bool(test) = self.ir.node(cond).expr
            {
                item = if test { then } else { other };
            }
            match &self.ir.node(item).expr {
                Expr::SetEnum(_) => {}
                Expr::Apply { callee, .. }
                    if matches!(
                        self.std_callee(callee),
                        Some(StdOp::NaturalsDotDot | StdOp::IntegersDotDot)
                    ) =>
                {
                    return InitialSet::Lazy;
                }
                _ => form = InitialSet::Uncertain,
            }
        }
        form
    }

    /// `S` in `UNION {S}` when `S` is a set constructor (`[D -> R]`,
    /// `[a : R]`, `SUBSET R`, `A \X B`). `UNION {S}` is then `S`: TLC's
    /// `UnionValue` tests membership in each member, so `S` stays lazy
    /// instead of being enumerated as the element of a set in every state.
    /// Other operands keep TLC's check that the member is a set.
    fn union_of_one_constructor(&self, args: &[ExprId]) -> Option<ExprId> {
        let a = *args.first()?;
        let Expr::SetEnum(items) = &self.ir.node(a).expr else {
            return None;
        };
        let [item] = items.as_ref() else {
            return None;
        };
        matches!(
            &self.ir.node(*item).expr,
            Expr::FcnSet { .. }
                | Expr::RecordSet(_)
                | Expr::Cartesian(_)
                | Expr::Builtin {
                    op: BuiltinOp::PowerSet | BuiltinOp::Times,
                    ..
                }
        )
        .then_some(*item)
    }

    #[allow(clippy::too_many_lines, reason = "one arm per built-in operator")]
    fn builtin(
        &mut self,
        op: BuiltinOp,
        args: &[ExprId],
        env: usize,
        mode: Mode,
    ) -> Result<P, Error> {
        use BuiltinOp as B;
        match op {
            B::Prime => {
                let a = *args
                    .first()
                    .ok_or_else(|| Error::internal("prime without operand"))?;
                if mode == Mode::Primed || self.init_mode {
                    return Err(Error::unsupported(
                        "a doubly primed expression or a prime in Init",
                    ));
                }
                return self.p(a, env, Mode::Primed);
            }
            B::Unchanged => {
                let a = *args
                    .first()
                    .ok_or_else(|| Error::internal("UNCHANGED without operand"))?;
                return self.unchanged_value(a, env, mode);
            }
            B::Boolean => {
                let mut v = vec![Handle::FALSE, Handle::TRUE];
                let h = self.m.heap.set_from(&mut v);
                let h = self.m.heap.intern_const(h)?;
                return self.konst(h);
            }
            B::BigUnion => {
                if let Some(item) = self.union_of_one_constructor(args) {
                    return self.p(item, env, mode);
                }
            }
            B::In | B::NotIn => {
                if let [value, set] = args
                    && matches!(self.ir.node(*set).expr, Expr::Builtin { op: B::String, .. })
                {
                    // A membership test needs no enumeration of STRING.
                    let value = self.p(*value, env, mode)?;
                    let test = self.push(Node::Std(StdFn::StringMember, vec![value].into()))?;
                    return if op == B::NotIn {
                        self.push(Node::Not(test))
                    } else {
                        Ok(test)
                    };
                }
            }
            B::String => return Err(Error::unsupported("STRING (M0 core)")),
            B::Enabled => return self.enabled(args.first().copied(), None, env, mode),
            B::Cdot => {
                let [a, b] = args else {
                    return Err(Error::internal("action composition without two operands"));
                };
                return self.composition_value(*a, *b, env, mode);
            }
            B::Always | B::Eventually | B::LeadsTo | B::WhilePlus => {
                return Err(Error::unsupported(
                    "a temporal operator in a state or action role",
                ));
            }
            _ => {}
        }
        let ps = self.ps(args, env, mode)?;
        let a = |i: usize| {
            ps.get(i)
                .copied()
                .ok_or_else(|| Error::internal("missing operand"))
        };
        let n = match op {
            B::Cup | B::Cap | B::SetMinus => {
                self.kept_tests(args, &ps)?;
                let o = match op {
                    B::Cup => SetOp::Cup,
                    B::Cap => SetOp::Cap,
                    _ => SetOp::Minus,
                };
                return self.push_lazy(Node::SetBin(o, a(0)?, a(1)?));
            }
            B::In | B::NotIn => {
                let (x, set) = (a(0)?, a(1)?);
                let set = self.projected_lazy_set(set).unwrap_or(set);
                if self.lazy_set(set) {
                    self.kept_read(set);
                    return self.push(Node::InLazy {
                        elem: x,
                        set,
                        neg: op == B::NotIn,
                    });
                }
                if op == B::In {
                    Node::In(x, set)
                } else {
                    Node::NotIn(x, set)
                }
            }
            // In the default profile one plan for both operands marks
            // `e = e` (Leibniz, `Machine::eval_eq`).
            B::Eq | B::Neq
                if !self.m.heap.store().semantics().tlc_comparisons
                    && matches!(args, [x, y] if self.ir.same_pure_expression(*x, *y)) =>
            {
                let p = a(0)?;
                if op == B::Eq {
                    Node::Eq(p, p)
                } else {
                    Node::Neq(p, p)
                }
            }
            B::Eq => Node::Eq(a(0)?, a(1)?),
            B::Neq => Node::Neq(a(0)?, a(1)?),
            B::Subseteq => {
                self.kept_tests(args, &ps)?;
                Node::Subseteq(a(0)?, a(1)?)
            }
            B::PowerSet => Node::Powerset(a(0)?),
            B::BigUnion if self.init_mode => {
                let p = self.push(Node::BigUnion(a(0)?))?;
                self.info[p as usize].initial_set = self.initial_union(args, env);
                return Ok(p);
            }
            B::BigUnion => Node::BigUnion(a(0)?),
            B::Domain => {
                let f = a(0)?;
                if let Some(d) = self.lambda_domain(f)? {
                    return Ok(d);
                }
                Node::Domain(f)
            }
            B::Times => Node::Product(ps.clone().into()),
            B::Not => Node::Not(a(0)?),
            B::And => Node::And(ps.clone().into()),
            B::Or => Node::Or(ps.clone().into()),
            B::Implies => Node::Implies(a(0)?, a(1)?),
            B::Equiv => Node::Equiv(a(0)?, a(1)?),
            _ => {
                return Err(Error::unsupported(format!(
                    "the built-in {} (M0 core)",
                    op.sany_name()
                )));
            }
        };
        self.push(n)
    }

    // ------------------------------------------------------------------
    // Generator compilation
    // ------------------------------------------------------------------

    fn guard(&mut self, p: P) -> Result<G, Error> {
        let name = format!("{} guard", self.role_name);
        let p = self.site(name, p)?.unwrap_or(p);
        self.gpush(GNode::Guard(p))
    }

    fn guard_expr(&mut self, e: ExprId, env: usize) -> Result<G, Error> {
        let p = self.p(e, env, Mode::Plain)?;
        self.guard(p)
    }

    fn g(&mut self, e: ExprId, env: usize) -> Result<G, Error> {
        self.expand(env, |c| c.g_mapped(e, env))
    }

    fn g_mapped(&mut self, e: ExprId, env: usize) -> Result<G, Error> {
        if self.code.source_map.is_none() {
            return self.g_inner(e, env);
        }
        let previous = self.debug_current;
        self.debug_current = self.debug_context(e, env)?;
        let result = self.g_inner(e, env);
        self.debug_current = previous;
        result
    }

    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "one arm per generator rule"
    )]
    fn g_inner(&mut self, e: ExprId, env: usize) -> Result<G, Error> {
        // Each generator expression is evaluated by its own TLC call
        // (`Compiler::effect_thunk_use`).
        self.leaf += 1;
        if let Some(d) = self.replacement(e) {
            let body = self.ir.def(d).body;
            let inner = self.new_env(d, None);
            return self.g(body, inner);
        }
        let expr = &self.ir.node(e).expr;
        match expr {
            Expr::Cdot(a, b) => {
                self.branch();
                let (first, then, _) = self.composition_parts(*a, *b, env)?;
                self.composition_gen(first, then)
            }
            Expr::Builtin {
                op: BuiltinOp::Cdot,
                args,
            } if args.len() == 2 => {
                self.branch();
                let (first, then, _) = self.composition_parts(args[0], args[1], env)?;
                self.composition_gen(first, then)
            }
            Expr::Junction { kind, items, .. } => match kind {
                JunctionKind::And => {
                    let mut out = Vec::with_capacity(items.len());
                    for &i in items {
                        let g = self.g(i, env)?;
                        let p = self.twin(i, env)?;
                        out.push((g, p));
                    }
                    self.gpush(GNode::Conj(out.into()))
                }
                JunctionKind::Or => {
                    let mut out = Vec::with_capacity(items.len());
                    for &i in items {
                        out.push(self.g(i, env)?);
                    }
                    // TLC evaluates the conjuncts after a disjunction once
                    // per disjunct.
                    self.branch();
                    self.gpush(GNode::Disj(out.into()))
                }
            },
            Expr::Quant {
                kind: kind @ (QuantKind::Exists | QuantKind::Forall),
                bounds,
                body,
            } if bounds.iter().all(|b| b.domain.is_some()) => {
                let exists = *kind == QuantKind::Exists;
                let body = *body;
                let (binds, saved) = self.binds(bounds, env, Mode::Plain)?;
                let r = (|| {
                    let bg = self.g(body, env)?;
                    let bp = self.twin(body, env)?;
                    Ok((bg, bp))
                })();
                self.unbind_bounds(saved);
                let (bg, bp) = r?;
                // One successor per bound value: TLC evaluates the
                // conjuncts after it once per value.
                self.branch();
                let mut binds: Box<[Bind]> = binds.into();
                if exists {
                    self.eligible_subset(&mut binds, bp)?;
                }
                self.gpush(if exists {
                    GNode::Exists {
                        binds,
                        body: bg,
                        body_p: bp,
                    }
                } else {
                    GNode::Forall {
                        binds,
                        body: bg,
                        body_p: bp,
                    }
                })
            }
            Expr::If { cond, then, other } => {
                let c = self.p(*cond, env, Mode::Plain)?;
                let before = self.readings.clone();
                let t = self.g(*then, env)?;
                let after = self.other_arm(&before);
                let o = self.g(*other, env)?;
                self.join_arms(after);
                self.gpush(GNode::If {
                    cond: c,
                    then: t,
                    other: o,
                })
            }
            Expr::Case { arms, other } => {
                let mut out = Vec::with_capacity(arms.len());
                let mut ends = Vec::with_capacity(arms.len());
                for a in arms {
                    let p = self.p(a.guard, env, Mode::Plain)?;
                    let before = self.readings.clone();
                    let g = self.g(a.value, env)?;
                    ends.push(self.other_arm(&before));
                    out.push((p, g));
                }
                let o = match other {
                    Some(o) => Some(self.g(*o, env)?),
                    None => None,
                };
                for end in ends {
                    self.join_arms(end);
                }
                self.gpush(GNode::Case {
                    arms: out.into(),
                    other: o,
                })
            }
            Expr::Implies(a, b) => {
                let l = self.p(*a, env, Mode::Plain)?;
                let r = self.g(*b, env)?;
                self.gpush(GNode::Implies { lhs: l, rhs: r })
            }
            Expr::Builtin {
                op: BuiltinOp::Eq,
                args,
            } if args.len() == 2 => {
                if let Some(var) = self.target(args[0], env, false)? {
                    let rhs = self.p(args[1], env, Mode::Plain)?;
                    let rhs = if self.opts.primed_memo
                        && self.code.source_map.is_none()
                        && !self.init_mode
                        && !self.is_trivial(rhs)
                        && !self.info[rhs as usize].nested_query
                        && !matches!(self.code.nodes[rhs as usize], Node::Memo { .. })
                    {
                        self.primed_value_site(rhs, Vec::new(), || {
                            format!("successor component {var}")
                        })?
                    } else {
                        rhs
                    };
                    return self.gpush(GNode::Assign { var, rhs });
                }
                if let Some(arg) = self.late_target(args[0], env)? {
                    let rhs = self.p(args[1], env, Mode::Plain)?;
                    return self.late_assign(e, env, arg, |var| GNode::Assign { var, rhs });
                }
                self.guard_expr(e, env)
            }
            Expr::Builtin {
                op: BuiltinOp::In,
                args,
            } if args.len() == 2 => {
                if let Some(var) = self.target(args[0], env, false)? {
                    // TLC enumerates a lazy set in full, as the core does:
                    // no speculation.
                    let set = self.p(args[1], env, Mode::Plain)?;
                    let set = self.unspec(set);
                    // TLC enumerates a lazy union without normalizing it,
                    // so its elements can repeat (§6).
                    // The raw plan compiles the set again: the same use.
                    self.twin += 1;
                    let raw = self.raw_plan(args[1], env);
                    self.twin -= 1;
                    self.branch();
                    if let Some(raw) = raw? {
                        return self.gpush(GNode::AssignInRaw { var, set, raw });
                    }
                    return self.gpush(GNode::AssignIn { var, set });
                }
                if let Some(arg) = self.late_target(args[0], env)? {
                    let set = self.p(args[1], env, Mode::Plain)?;
                    let set = self.unspec(set);
                    return self.late_assign(e, env, arg, |var| GNode::AssignIn { var, set });
                }
                self.guard_expr(e, env)
            }
            Expr::Builtin {
                op: BuiltinOp::Subseteq,
                args,
            } if args.len() == 2 => {
                // `x' \subseteq S` enumerates `SUBSET S`, normalized
                // (`Tool.java:1379-1421`).
                if let Some(var) = self.target(args[0], env, false)? {
                    let base = self.p(args[1], env, Mode::Plain)?;
                    let set = self.push(Node::Powerset(base))?;
                    self.branch();
                    return self.gpush(GNode::AssignIn { var, set });
                }
                if let Some(arg) = self.late_target(args[0], env)? {
                    let base = self.p(args[1], env, Mode::Plain)?;
                    let set = self.push(Node::Powerset(base))?;
                    return self.late_assign(e, env, arg, |var| GNode::AssignIn { var, set });
                }
                self.guard_expr(e, env)
            }
            Expr::Builtin {
                op: BuiltinOp::Unchanged,
                args,
            } if args.len() == 1 => {
                if self.init_mode {
                    return self.guard_expr(e, env);
                }
                let mut items = Vec::new();
                self.unchanged_items(args[0], env, &mut items)?;
                self.gpush(GNode::Unchanged(items.into()))
            }
            Expr::Unchanged(a) => {
                if self.init_mode {
                    return self.guard_expr(e, env);
                }
                let mut items = Vec::new();
                self.unchanged_items(*a, env, &mut items)?;
                self.gpush(GNode::Unchanged(items.into()))
            }
            Expr::StepBox { action, sub } => {
                if self.init_mode {
                    return self.guard_expr(e, env);
                }
                let a = self.g(*action, env)?;
                let mut items = Vec::new();
                self.unchanged_items(*sub, env, &mut items)?;
                // `[A]_v` is `A \/ UNCHANGED v`.
                self.branch();
                self.gpush(GNode::StepBox {
                    action: a,
                    vars: items.into(),
                })
            }
            Expr::StepAngle { action, sub } => {
                if self.init_mode {
                    return self.guard_expr(e, env);
                }
                let (action, sub) = (*action, *sub);
                let a = self.g(action, env)?;
                let (same, free, plain) = self.changed_test(sub, env)?;
                self.gpush(GNode::StepAngle {
                    action: a,
                    same,
                    free,
                    plain,
                })
            }
            Expr::FcnApply { fcn, arg } => {
                let (fcn, arg) = (*fcn, *arg);
                if self.init_mode && self.rec_target(fcn, env, Mode::Plain)?.is_none() {
                    return self.initial_lookup(fcn, arg, env);
                }
                let Some((lambda, lenv)) = self.fcn_lambda(fcn, env, 0)? else {
                    // Applied recursive predicates are Boolean guards: Core
                    // counts the successors they emit rather than TLC's
                    // duplicate witnesses.
                    // Their whole-plan effect safety is checked after all
                    // function bodies and roles have been compiled.
                    if self.rec_target(fcn, env, Mode::Plain)?.is_some() {
                        self.recursive_action_predicate = true;
                    } else {
                        if let Some(g) = self.held_action(e, env)? {
                            return Ok(g);
                        }
                        let held = std::mem::replace(&mut self.held, false);
                        let g = self.selected_action(e, env);
                        self.held = held;
                        if let Some(g) = g? {
                            return Ok(g);
                        }
                    }
                    return self.guard_expr(e, env);
                };
                let Expr::FcnCons { bounds, body } = self.ir.node(lambda).expr.clone() else {
                    return self.guard_expr(e, env);
                };
                if bounds.iter().any(|b| b.domain.is_none()) {
                    return self.guard_expr(e, env);
                }
                let (binds, saved) = self.binds(&bounds, lenv, Mode::Plain)?;
                let r = (|| {
                    let a = self.p(arg, env, Mode::Plain)?;
                    let b = self.g(body, lenv)?;
                    Ok((a, b))
                })();
                self.unbind_bounds(saved);
                let (a, b) = r?;
                self.gpush(GNode::FcnAction {
                    binds: binds.into(),
                    arg: a,
                    body: b,
                })
            }
            Expr::RecordSelect { .. } => match self.held_action(e, env)? {
                Some(g) => Ok(g),
                None => self.guard_expr(e, env),
            },
            Expr::Let { defs, body } => {
                let body = *body;
                let defs = defs.clone();
                let (g, reset) = self.let_scope(&defs, env, |c| c.g(body, env))?;
                if reset.is_empty() {
                    Ok(g)
                } else {
                    self.gpush(GNode::Scope {
                        reset: reset.into(),
                        body: g,
                    })
                }
            }
            Expr::Selected(a) | Expr::Label { body: a, .. } => self.g(*a, env),
            Expr::Subst { bindings, body } => {
                let (bindings, body) = (bindings.clone(), *body);
                let (g, reset) =
                    self.subst_scope(&bindings, env, Mode::Plain, |c| c.g(body, env))?;
                if reset.is_empty() {
                    Ok(g)
                } else {
                    self.gpush(GNode::Scope {
                        reset: reset.into(),
                        body: g,
                    })
                }
            }
            // A substituted name used as an action is enumerated by name
            // (TLC binds substitutions uncached in the generator: B5).
            Expr::SubstRef {
                decl,
                primed: false,
            } if !self.subst_is_value(*decl) => match self.subst_expr(*decl) {
                Some(r) => {
                    let (expr, aenv, depth) = r?;
                    if let Some(value) = self.substituted_effect(*decl, env)? {
                        return self.guard(value);
                    }
                    self.stats.by_name += 1;
                    self.outside(depth, |c| c.g(expr, aenv))
                }
                None => self.guard_expr(e, env),
            },
            Expr::Def(d) => {
                let d = self.redirect(*d);
                let def = self.ir.def(d);
                if self.has_startup_value(d)
                    || self.h.unevaluated.contains(&d)
                    || def.std.is_some()
                    || !def.params.is_empty()
                    || matches!(def.scope, DefScope::LetValue { .. })
                {
                    return self.guard_expr(e, env);
                }
                if def.recursive {
                    return self.g_call(d, &[], e, env);
                }
                let parent = self.lexical_parent(d, env)?;
                let inner = self.new_env(d, parent);
                self.g(def.body, inner)
            }
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => {
                let d = self.redirect(*d);
                let def = self.ir.def(d);
                if self.h.overrides.contains(&d)
                    || def.std.is_some()
                    || def.recursive
                    || args.is_empty()
                {
                    if args.is_empty()
                        && def.std.is_none()
                        && !def.recursive
                        && !self.has_startup_value(d)
                        && !self.h.unevaluated.contains(&d)
                    {
                        let parent = self.lexical_parent(d, env)?;
                        let inner = self.new_env(d, parent);
                        return self.g(def.body, inner);
                    }
                    if def.recursive
                        && def.std.is_none()
                        && !args.is_empty()
                        && !self.h.overrides.contains(&d)
                    {
                        return self.g_call(d, args, e, env);
                    }
                    return self.guard_expr(e, env);
                }
                self.g_inline(d, args, env, env)
            }
            // An operator that stands for a definition, applied as an
            // action: a constant operator bound to a definition (`F <- D`),
            // an operator declaration an instance substitutes, or an
            // operator parameter (the argument, inlined where it was
            // passed).
            Expr::Apply {
                callee: OpRef::Const(c),
                args,
            } => self.g_apply_op(&OpRef::Const(*c), args, e, env, env),
            Expr::Apply {
                callee: OpRef::Subst(decl),
                args,
            } => {
                let (op, aenv) = self.subst_op(*decl, env)?;
                self.g_apply_op(&op, args, e, env, aenv)
            }
            Expr::Apply {
                callee: OpRef::Param(r),
                args,
            } => {
                let (op, aenv, enclosing) = self.resolve_param(*r, env)?;
                if enclosing {
                    if self.lifts.last().is_some_and(|l| l.action) {
                        return self.guard_expr(e, env);
                    }
                    return Err(Error::unsupported(
                        "an enclosing operator parameter used as an action inside a recursive function (M1 core)",
                    ));
                }
                self.g_apply_op(&op, args, e, env, aenv)
            }
            Expr::Local(r) => self.g_local(*r, env),
            _ => self.guard_expr(e, env),
        }
    }

    /// The lazy operand an assignment's left side names, by its index among
    /// the running call's arguments (`GNode::LateTarget`).
    fn late_target(&mut self, e: ExprId, env: usize) -> Result<Option<u32>, Error> {
        if self.lifts.is_empty() {
            return Ok(None);
        }
        let (mut e, mut env) = (e, env);
        loop {
            match self.ir.node(e).expr {
                Expr::Label { body, .. } | Expr::Selected(body) => e = body,
                Expr::Local(r) => {
                    let fe = self.frame_env(env, r.up)?;
                    let slot = r.slot.index();
                    // A capture stands for whatever the local leads to.
                    let late = self.outside_lift(fe, slot) && self.late_capture(fe, slot);
                    match self.envs[fe].slots.get(slot) {
                        _ if late => {}
                        Some(Sb::Late { .. }) => {}
                        Some(&Sb::Arg {
                            expr, env: aenv, ..
                        }) => {
                            (e, env) = (expr, aenv);
                            continue;
                        }
                        Some(&Sb::LetVal { def, env: lenv, .. }) => {
                            (e, env) = (self.ir.def(def).body, lenv);
                            continue;
                        }
                        _ => return Ok(None),
                    }
                    let p = self.local(r, env, Mode::Plain)?;
                    return Ok(match self.code.nodes.get(p as usize) {
                        Some(Node::Late { arg, .. }) => Some(*arg),
                        _ => None,
                    });
                }
                _ => return Ok(None),
            }
        }
    }

    /// The assignment or test `e` of the lazy operand `arg`.
    fn late_assign(
        &mut self,
        e: ExprId,
        env: usize,
        arg: u32,
        assign: impl Fn(u16) -> GNode,
    ) -> Result<G, Error> {
        #[allow(clippy::cast_possible_truncation, reason = "at most 64 variables")]
        let vars = self.ir.vars().len() as u16;
        let arms = (0..vars)
            .map(|var| self.gpush(assign(var)))
            .collect::<Result<Vec<G>, Error>>()?;
        let other = self.guard_expr(e, env)?;
        self.branch();
        self.gpush(GNode::LateTarget {
            arg,
            arms: arms.into(),
            other,
        })
    }

    /// The variable an assignment's left side names (TLC's `getPrimedVar`,
    /// or `getVar` in an initial predicate).
    fn target(&mut self, e: ExprId, env: usize, under_prime: bool) -> Result<Option<u16>, Error> {
        #[allow(clippy::cast_possible_truncation, reason = "at most 64 variables")]
        match &self.ir.node(e).expr {
            Expr::Var { var, primed } => {
                let ok = if self.init_mode {
                    !*primed && !under_prime
                } else {
                    *primed != under_prime
                };
                Ok(ok.then_some(var.index() as u16))
            }
            Expr::Prime(a) if !self.init_mode && !under_prime => self.target(*a, env, true),
            Expr::Builtin {
                op: BuiltinOp::Prime,
                args,
            } if !self.init_mode && !under_prime && args.len() == 1 => {
                self.target(args[0], env, true)
            }
            Expr::Label { body: a, .. } | Expr::Selected(a) => self.target(*a, env, under_prime),
            // A definition of an instance, as `J!A` with `A == a`: its body
            // names what the instance binds `a` to. The name is all that is
            // read here, so no slot of the scope needs a reset.
            Expr::Subst { bindings, body } => {
                let (bindings, body) = (bindings.clone(), *body);
                let (var, _) = self.subst_scope(&bindings, env, Mode::Plain, |c| {
                    c.target(body, env, under_prime)
                })?;
                Ok(var)
            }
            Expr::Let { defs, body } => {
                let (defs, body) = (defs.clone(), *body);
                let (var, _) = self.let_scope(&defs, env, |c| c.target(body, env, under_prime))?;
                Ok(var)
            }
            // `x'` with `x` substituted is the substitution's variable
            // (`getPrimedVar`); unsubstituted, the root variable.
            Expr::SubstRef { decl, primed } => {
                let (decl, primed) = (*decl, *primed);
                if primed && under_prime {
                    return Ok(None);
                }
                let under = under_prime || primed;
                if self.subst_is_value(decl) {
                    return Ok(None);
                }
                if let Some(r) = self.subst_expr(decl) {
                    let (expr, aenv, depth) = r?;
                    return self.outside(depth, |c| c.target(expr, aenv, under));
                }
                let Some(v) = self.ir.decl(decl).var else {
                    return Ok(None);
                };
                let ok = if self.init_mode { !under } else { under };
                Ok(ok.then_some(v.index() as u16))
            }
            Expr::Local(r) => {
                let fe = self.frame_env(env, r.up)?;
                match self.envs[fe].slots.get(r.slot.index()).cloned() {
                    Some(Sb::Arg {
                        expr, env: aenv, ..
                    }) => self.target(expr, aenv, under_prime),
                    Some(Sb::LetVal { def, env: lenv, .. }) => {
                        let body = self.ir.def(def).body;
                        self.target(body, lenv, under_prime)
                    }
                    _ => Ok(None),
                }
            }
            Expr::Def(d) => {
                let d = self.redirect(*d);
                let def = self.ir.def(d);
                if self.has_startup_value(d)
                    || def.std.is_some()
                    || !def.params.is_empty()
                    || def.recursive
                {
                    return Ok(None);
                }
                let parent = self.lexical_parent(d, env)?;
                let inner = self.new_env(d, parent);
                self.expand(inner, |c| c.target(def.body, inner, under_prime))
            }
            _ => Ok(None),
        }
    }
}
