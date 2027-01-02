//! The compiled plan: compact node arrays indexed by `u32`, not boxed trees.
//!
//! Value nodes ([`Node`]) evaluate to a handle. Generator nodes ([`GNode`])
//! enumerate successors with TLC's `getNextStates` rules. Every local is a
//! slot of one flat frame per role (or per recursive operator activation);
//! operator applications are inlined, with their arguments substituted,
//! cached in thunk slots, or re-evaluated by name.

use std::collections::{HashMap, HashSet};

use crate::handle::Handle;

/// A value node id.
pub type P = u32;
/// A generator node id.
pub type G = u32;

/// Integer arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arith {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `\div`
    Div,
    /// `\div` from `Naturals` without `Integers` (`Naturals.Divide`; floored
    /// in big mode, as `Div`).
    DivNaturals,
    /// `%`
    Mod,
    /// `^`
    Pow,
}

/// Integer comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp {
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
}

/// Binary set operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SetOp {
    /// `\cup`
    Cup,
    /// `\cap`
    Cap,
    /// `\`
    Minus,
}

/// Quantifiers in value position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quant {
    /// `\E`
    Exists,
    /// `\A`
    Forall,
    /// `CHOOSE`
    Choose,
}

/// Standard-module operators the core implements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StdFn {
    /// Direct membership in STRING.
    StringMember,
    /// `Len(s)`
    Len,
    /// `Head(s)`
    Head,
    /// `Tail(s)`
    Tail,
    /// `Append(s, e)`
    Append,
    /// `s \o t`
    Concat,
    /// `SubSeq(s, m, n)`
    SubSeq,
    /// `Cardinality(S)`
    Cardinality,
    /// `Seq(S)`
    Seq,
    /// `IsFiniteSet(S)`
    IsFiniteSet,
    /// `EmptyBag` (Bags)
    EmptyBag,
    /// `SetToBag(S)` (Bags)
    SetToBag,
    /// `BagToSet(B)` (Bags)
    BagToSet,
    /// `BagIn(e, B)` (Bags)
    BagIn,
    /// `CopiesIn(e, B)` (Bags)
    CopiesIn,
}

/// One bound group: `x, y \in S` or `<<x, y>> \in S`.
#[derive(Clone, Debug)]
pub struct Bind {
    /// The bound variables' frame slots.
    pub slots: Box<[u32]>,
    /// A tuple pattern.
    pub tuple: bool,
    /// The domain.
    pub domain: P,
    /// Eligible elements when a leading universal guard restricts this powerset.
    pub eligible: Option<P>,
}

/// Maximum number of disjoint row fields retained on the evaluator stack.
pub(crate) const MAX_ROW_FIELDS: usize = 16;

/// Disjoint field replacements localized to one selected row.
#[derive(Clone, Debug)]
pub struct RowUpdate {
    /// Named field of each clause, in source order.
    pub(crate) fields: Box<[Handle]>,
    /// Optional persistent row-transform site.
    pub(crate) site: Option<u32>,
}

/// One `EXCEPT` clause.
#[derive(Clone, Debug)]
pub struct Update {
    /// The path.
    pub path: Box<[P]>,
    /// The slot `@` is bound in.
    pub at: u32,
    /// The new value.
    pub value: P,
}

/// An argument of a higher-order library operator ([`Node::LibHo`]).
#[derive(Clone, Debug)]
pub enum LibArg {
    /// A value, evaluated (normalized) before the call.
    Value(P),
    /// An operator: its parameters' slots and its body, which the library
    /// evaluates once per application.
    Op {
        /// The parameters' slots.
        params: Box<[u32]>,
        /// The body.
        body: P,
    },
}

/// A value node.
#[derive(Clone, Debug)]
pub enum Node {
    /// A constant (persistent or scalar).
    Const(Handle),
    /// A frame slot holding a value.
    Slot(u32),
    /// A thunk: evaluated on first use and cached in its slot until the
    /// enclosing scope is entered again.
    Lazy {
        /// The cache slot.
        slot: u32,
        /// The argument.
        body: P,
    },
    /// A lazy operand of the running call ([`Fun::late`]): argument `arg` of
    /// the call, evaluated in the caller's frame. Its value is kept in `slot`
    /// for the `ENABLED` query the call was made in; a deeper query has a
    /// successor of its own and evaluates the operand again.
    Late {
        /// The operand's slot.
        slot: u32,
        /// The operand's index among the call's arguments.
        arg: u32,
    },
    /// An unprimed state variable.
    Var(u16),
    /// A primed state variable (the successor buffer).
    Primed(u16),
    /// `~e`
    Not(P),
    /// Conjunction, short-circuit.
    And(Box<[P]>),
    /// Disjunction, short-circuit.
    Or(Box<[P]>),
    /// `a => b`
    Implies(P, P),
    /// `a <=> b`
    Equiv(P, P),
    /// Pure bounded `A \\cdot B`, tested against the complete successor.
    Composition {
        /// Enumerable first-stage action.
        first: G,
        /// Deterministic action assigning every final variable.
        then: G,
        /// Captured lexical slots.
        free: Box<[u32]>,
        /// State-dependent thunk slots of this frame, reset whenever the
        /// stages change the rows they read.
        reset: Box<[u32]>,
    },
    /// `IF c THEN a ELSE b`
    If(P, P, P),
    /// `CASE`
    Case(Box<[(P, P)]>, Option<P>),
    /// `a = b`
    Eq(P, P),
    /// `a = b` for a temporal subscript `a` and its primed copy `b` in the
    /// default profile: two stored values TLA+ leaves open compare as
    /// different, since each is its own stored state (ADR 0172 rule 3).
    SameState(P, P),
    /// `e = e'` for a subscript `e` compiled to a tuple, possibly nested and
    /// behind thunks, of state variables (`changed_test`). `eq` is that
    /// `Eq`. Outside TLC comparisons, when no thunk on the way is forced and
    /// every leaf of both states is materialized, the result is each leaf's
    /// `Heap::eq`, without building either tuple or forcing a thunk;
    /// otherwise `eq` is evaluated.
    SameVars {
        /// The original `Eq` of the two tuples.
        eq: P,
        /// Each leaf variable and its depth (1 for an outer element).
        leaves: Box<[(u16, u8)]>,
        /// The slots of the thunks (`Node::Lazy`) between `eq` and the leaves.
        thunks: Box<[u32]>,
    },
    /// `a /= b`
    Neq(P, P),
    /// `a \in S`
    In(P, P),
    /// `a \notin S`
    NotIn(P, P),
    /// `A \subseteq B`
    Subseteq(P, P),
    /// Integer arithmetic.
    Arith(Arith, P, P),
    /// Integer comparison.
    Cmp(Cmp, P, P),
    /// `-a`
    Neg(P),
    /// `a..b`
    Range(P, P),
    /// `{a, b, ...}`; finite sets use canonical order by default.
    SetEnum(Box<[P]>),
    /// `A \cup B` and friends.
    SetBin(SetOp, P, P),
    /// `SUBSET S`
    Powerset(P),
    /// `UNION S`
    BigUnion(P),
    /// `S1 \X ... \X Sn`
    Product(Box<[P]>),
    /// `[D -> R]`
    FcnSet(P, P),
    /// `[f : S, ...]`, field names sorted, with the indices in source order
    /// for the emptiness test before initial enumeration. Other uses omit them.
    RecSet(Box<[(Handle, P)]>, Box<[usize]>),
    /// `{x \in S : P}`
    Filter {
        /// The bound.
        bind: Bind,
        /// The predicate.
        pred: P,
        /// A proven rewrite of `{E \in SUBSET T : \A e \in E : Q}` as
        /// `SUBSET F`: the node of `F = {e \in T : Q}`. The compiler sets it
        /// only when `Q` is pure, makes no call and does not read `E`, so
        /// the filter's elements are exactly the subsets of `F`. Only
        /// enumeration uses it; membership keeps the filter's own order of
        /// evaluation, and an evaluation error in `F` falls back to the
        /// filter itself.
        subset: Option<P>,
    },
    /// `{e : x \in S, ...}`
    Map {
        /// The bounds.
        binds: Box<[Bind]>,
        /// The element.
        body: P,
    },
    /// `[x \in S |-> e]`
    FcnCons {
        /// The bounds.
        binds: Box<[Bind]>,
        /// The body.
        body: P,
    },
    /// A finite function equation with only strict predecessor applications.
    PrefixFcn {
        /// The complete domain and the index slot.
        bind: Bind,
        /// The slot containing the predecessor entry as a singleton function.
        function: u32,
        /// The value at each index in ascending order.
        body: P,
    },
    /// `\E`, `\A`, `CHOOSE`.
    Quant {
        /// Which.
        kind: Quant,
        /// The bounds.
        binds: Box<[Bind]>,
        /// The body.
        body: P,
    },
    /// `f[a]`
    Apply(P, P),
    /// `r.f`
    Select(P, Handle),
    /// `DOMAIN f`
    Domain(P),
    /// `[f EXCEPT ...]`
    Except {
        /// The function.
        base: P,
        /// The clauses.
        updates: Box<[Update]>,
        /// Distinct named fields of one ground-indexed row, in clause order.
        row_fields: Option<Box<RowUpdate>>,
    },
    /// `<<a, b>>`
    Tuple(Box<[P]>),
    /// `[a |-> e, ...]`, field names sorted.
    Record(Box<[(Handle, P)]>),
    /// Resets thunk slots, then evaluates the body (an inlined operator or
    /// a `LET`).
    Scope {
        /// Thunk slots to reset.
        reset: Box<[u32]>,
        /// The body.
        body: P,
    },
    /// A call of a recursive operator, in a new frame.
    Call {
        /// The function.
        fun: u32,
        /// The arguments, evaluated eagerly.
        args: Box<[P]>,
    },
    /// A standard operator.
    Std(StdFn, Box<[P]>),
    /// A standard or CommunityModules operator implemented in
    /// [`crate::stdlib`], on normalized arguments.
    Lib {
        /// The library operator.
        op: dive_ir::StdOp,
        /// Its arguments, evaluated in source order.
        args: Box<[P]>,
        /// Whether reevaluation is proven effect-free without calls or free slots.
        repeatable_args: bool,
    },
    /// A [`crate::stdlib`] operator with operator arguments.
    LibHo(dive_ir::StdOp, Box<[LibArg]>),
    /// `ENABLED A`: whether the action `A` has a successor from the current
    /// state, complete or not (TLC's `Tool.enabled`). `free` holds the
    /// frame slots `A` reads from outside it.
    Enabled {
        /// The action.
        g: G,
        /// The slots read from outside the action.
        free: Box<[u32]>,
        /// Whether the current state is the initial state being built, which
        /// the initial predicate itself reads from the successor buffer.
        initial: bool,
    },
    /// An expression the core evaluates eagerly where TLC evaluates it
    /// lazily: an evaluation error inside it
    /// is reported as `unsupported`, because TLC might never raise it.
    Spec(P),
    /// A part of a state predicate or `VIEW` that names a primed variable,
    /// through an action the configuration puts in place of a constant or a
    /// definition. There is no successor to read: TLC reports an error when
    /// the evaluation gets to that variable.
    StateOnly(P),
    /// A `CHOOSE`, `\A` or `\E` without a domain. TLC has no value for it, so
    /// evaluating it always raises TLC's error. It is never folded.
    Unbounded {
        /// Which of the three it is.
        kind: Quant,
        /// The definition it stands in, for the report.
        hint: Option<std::sync::Arc<str>>,
    },
    /// `a \in S` (or `a \notin S` with `neg`) with `S` a set TLC keeps
    /// lazy: a filter or a binary set operation, possibly behind thunks.
    /// Membership is decided on the structure, as TLC's `SetPredValue`,
    /// `SetCupValue`, `SetCapValue` and `SetDiffValue` do, without building
    /// the set.
    InLazy {
        /// The element.
        elem: P,
        /// The set's node.
        set: P,
        /// `\notin`.
        neg: bool,
    },
    /// `f[arg]` with `f` a function constructor TLC keeps lazy
    /// (`FcnLambdaValue.apply`): the body is evaluated for `arg` alone, after
    /// a domain check. `chain` leads to the constructor `fc` through thunks;
    /// a thunk already forced is applied as a value.
    Beta {
        /// The function expression.
        chain: P,
        /// The `FcnCons` node, whose bound variables have no tuple pattern.
        fc: P,
        /// The argument.
        arg: P,
        /// In a direct Init guard the domain can require an eager build.
        initial: bool,
    },
    /// The body of a recursive function `f[x \in S] == e`: checks that the
    /// argument in `slot` is in `domain`, binds its parts, then evaluates
    /// `body`.
    DomCheck {
        /// The argument's slot.
        slot: u32,
        /// What the parts of an argument of `f[a \in S, b \in T]` or
        /// `f[<<a, b>> \in S]` are bound to; empty when `slot` is the
        /// function's one bound variable.
        binds: Box<[Bind]>,
        /// The domain.
        domain: P,
        /// The body.
        body: P,
    },
    /// A memoized pure body.
    Memo {
        /// The site.
        site: u32,
        /// The body.
        body: P,
    },
}

/// A compiled comparison of `table[slot]` or `table[slot].field` with a string.
#[derive(Clone, Copy, Debug)]
pub struct LabelTest {
    pub(crate) table: u16,
    pub(crate) slot: u32,
    pub(crate) field: Handle,
    pub(crate) selector: P,
    pub(crate) label: Handle,
}

/// A generator node.
#[derive(Clone, Debug)]
pub enum GNode {
    /// Pure bounded `A \\cdot B`, with complete intermediate rows and a
    /// deterministic tail assigning every final variable.
    Composition {
        /// Enumerable first-stage action.
        first: G,
        /// Fully assigning deterministic tail.
        then: G,
        /// State-dependent thunk slots of this frame, reset whenever the
        /// stages change the rows they read.
        reset: Box<[u32]>,
    },
    /// A conjunction: items processed left to right as continuations; each
    /// item has a boolean form for the all-assigned shortcut.
    Conj(Box<[(G, P)]>),
    /// A disjunction arm whose first demanded guard tests a bound process label.
    LabelArm(Box<[(G, P)]>, LabelTest),
    /// A disjunction.
    Disj(Box<[G]>),
    /// Bounded `\E`.
    Exists {
        /// The bounds.
        binds: Box<[Bind]>,
        /// The body.
        body: G,
        /// The body's boolean form.
        body_p: P,
    },
    /// Bounded `\A`: the first binding, then the others last first.
    Forall {
        /// The bounds.
        binds: Box<[Bind]>,
        /// The body.
        body: G,
        /// The body's boolean form.
        body_p: P,
    },
    /// `IF`
    If {
        /// The guard.
        cond: P,
        /// `THEN`
        then: G,
        /// `ELSE`
        other: G,
    },
    /// `CASE`
    Case {
        /// The arms.
        arms: Box<[(P, G)]>,
        /// `OTHER`
        other: Option<G>,
    },
    /// `P => Q`
    Implies {
        /// `P`
        lhs: P,
        /// `Q`
        rhs: G,
    },
    /// `x' = e`
    Assign {
        /// The variable.
        var: u16,
        /// The right side.
        rhs: P,
    },
    /// `x' \in S`
    AssignIn {
        /// The variable.
        var: u16,
        /// The set.
        set: P,
    },
    /// `p = e` or `p \in S` for a lazy operand `p` ([`Node::Late`]). The
    /// operand names a primed variable only at run time, and then the
    /// variable is assigned as `x' = e` does; otherwise this is a test.
    LateTarget {
        /// The operand's index among the call's arguments.
        arg: u32,
        /// The assignment of each variable, by its index.
        arms: Box<[G]>,
        /// The test.
        other: G,
    },
    /// A lazy operand ([`Node::Late`]) used as an action: the caller's
    /// expression generates in the caller's frame, so that it can assign
    /// variables.
    LateAction {
        /// The operand's index among the call's arguments.
        arg: u32,
        /// The operand as a value: a guard when [`Code::late_actions`] has
        /// no generator for it.
        value: P,
    },
    /// A recursive operator used as an action, by its [`Node::Call`]: its
    /// body generates in its own frame ([`Fun::action`]), so that it can
    /// assign variables.
    Call(P),
    /// `x' \in S` where TLC's `elements()` of `S` may list an element more
    /// than once (a lazy union): `raw`
    /// reproduces TLC's multiplicity, and the run refuses when it differs
    /// from the normalized set's.
    AssignInRaw {
        /// The variable.
        var: u16,
        /// The set.
        set: P,
        /// TLC's `elements()` structure.
        raw: Raw,
    },
    /// `UNCHANGED e`, decomposed by TLC's `processUnchanged` into items in
    /// order.
    Unchanged(Box<[Unch]>),
    /// `[A]_v`: `A`, then `UNCHANGED v`.
    StepBox {
        /// `A`
        action: G,
        /// `v`, decomposed.
        vars: Box<[Unch]>,
    },
    /// `<<A>>_v`: `A`, then a `CHANGED v` item.
    StepAngle {
        /// `A`
        action: G,
        /// `v = v'`, evaluated with `v` in `s0` and `v'` in `s1`.
        same: P,
        /// The state variables `v` is, or has as a tuple component, by the
        /// walk of `dive_ir::subscript` (D-060): inside `ENABLED`,
        /// when one of them is unassigned at the last pending item, `v` can
        /// change.
        free: Box<[u16]>,
        /// `v` in `s0`, evaluated before that answer as the comparison
        /// would.
        plain: P,
    },
    /// `f[a]` used as an action, where `f` is a function constructor TLC
    /// keeps lazy (`FcnLambdaValue`, `Tool.getFcnContext`): the body is
    /// enumerated with the parameters bound to the argument.
    FcnAction {
        /// The parameters, one group per bound.
        binds: Box<[Bind]>,
        /// The argument.
        arg: P,
        /// The body.
        body: G,
    },
    /// Thunk slots reset around a body (inlined operator or `LET`).
    Scope {
        /// The thunk slots.
        reset: Box<[u32]>,
        /// The body.
        body: G,
    },
    /// Any other formula: a boolean guard.
    Guard(P),
    /// A string label tested on a finite table entry of the source state.
    LabelGuard(P, LabelTest),
}

/// One item of a decomposed `UNCHANGED` (TLC's `processUnchanged`).
#[derive(Clone, Copy, Debug)]
pub enum Unch {
    /// A state variable: bound to its old value, or compared with it. `at`
    /// is the expression TLC's warning 2143 names.
    Var {
        /// The variable.
        var: u16,
        /// Where it is written: the `ExprId` index.
        at: u32,
    },
    /// Any other expression: `e = e'`, with `e` in `s0` and `e'` in `s1`
    /// (`verifyUnchanged`).
    Verify(P),
}

/// TLC's `Enumerable.elements()` multiplicity of a set bound by `x' \in S`.
#[derive(Clone, Debug)]
pub enum Raw {
    /// A set whose `elements()` lists every element once.
    Leaf(P),
    /// `SetCupValue`: the first set's elements, then the second's.
    Cup(Box<Raw>, Box<Raw>),
    /// `UnionValue` of an enumerated set of sets: each distinct member's
    /// elements in turn.
    Union(Box<[Raw]>),
    /// `UnionValue` of another set of sets: each member's elements in turn.
    UnionOf(P),
    /// `SetPredValue`: the bound set's elements, filtered.
    Filter {
        /// The bound variable (its domain is `inner`).
        bind: Bind,
        /// The predicate.
        pred: P,
        /// The bound set.
        inner: Box<Raw>,
    },
    /// `SetCapValue`: the enumerable operand's elements, filtered by
    /// membership in the other.
    Cap(Box<Raw>, Box<Raw>, P, P),
    /// `SetDiffValue`: the first operand's elements not in the second.
    Minus(Box<Raw>, P),
    /// An odometer over components (`[D -> R]`, records, products): an
    /// element repeats when a component's does.
    Odometer(Box<[Raw]>, P),
}

/// A recursive operator, compiled once with its own frame.
#[derive(Clone, Debug)]
pub struct Fun {
    /// The name.
    pub name: String,
    /// Number of parameters (slots `0..params`).
    pub params: u32,
    /// The frame size.
    pub frame: u32,
    /// The body.
    pub body: P,
    /// The body as an action, when a call can use it as one
    /// ([`GNode::Call`]).
    pub action: Option<G>,
    /// The slots of the values captured from enclosing definitions (a
    /// recursive `LET` operator's free locals, lambda-lifted): a call
    /// passes them after the parameters.
    pub caps: Box<[u32]>,
    /// Which of a call's arguments, captures included, read a successor
    /// that is not settled where the body reads them, because the body asks
    /// `ENABLED` or assigns variables: they are passed unevaluated
    /// ([`Node::Late`]). Empty when none is.
    pub late: Box<[bool]>,
}

/// A memoization site.
#[derive(Clone, Debug)]
pub struct MemoSite {
    /// A description for statistics.
    pub name: String,
    /// The site has one extra key for the input actor row.
    pub row_input: bool,
    /// The unprimed variables the body reads.
    pub vars: Box<[u16]>,
    /// The free slots the body reads.
    pub slots: Box<[u32]>,
    /// The primed variables the body reads: in a step predicate, whose
    /// pair is complete (`Compiler::step`), or in an action's primed
    /// definition, whose site is bypassed while one is unassigned
    /// (`Opts::primed_memo`).
    pub primed: Box<[u16]>,
    /// A step predicate's or primed definition's site (`Opts::step_memo`,
    /// `Opts::primed_memo`): on whatever `Opts::memo` says, and its results
    /// are interned to be kept.
    pub step: bool,
    /// A primed definition's site (`Opts::primed_memo`), evaluated once per
    /// enumeration candidate: its primed keys are candidate values, so the
    /// bytes its persistent keys and results add to the store are bounded
    /// (`Memo::charge_kept`).
    pub candidate: bool,
}

impl MemoSite {
    /// The length of the site's key, in handles.
    #[must_use]
    pub fn key_len(&self) -> usize {
        self.vars.len() + self.primed.len() + self.slots.len() + usize::from(self.row_input)
    }
}

/// What the value of a node is a function of.
#[derive(Clone, Debug)]
pub struct Reads {
    /// The unprimed variables.
    pub vars: Box<[u16]>,
    /// The primed variables.
    pub primed: Box<[u16]>,
    /// The slots bound outside the node.
    pub slots: Box<[u32]>,
}

/// The node arrays.
#[derive(Clone, Debug, Default)]
pub struct Code {
    /// Explicit compiled source maps; None allocates no tables.
    pub source_map: Option<crate::debug::SourceMap>,
    /// Producer observation capability, installed only in search machines.
    pub debugger: Option<std::sync::Arc<dyn crate::debug::Observer>>,
    /// Value nodes.
    pub nodes: Vec<Node>,
    /// Generator nodes.
    pub gnodes: Vec<GNode>,
    /// Recursive operators.
    pub funs: Vec<Fun>,
    /// Memo sites.
    pub sites: Vec<MemoSite>,
    /// The generators of the lazy operands a callee uses as actions
    /// ([`GNode::LateAction`]), by the operand's value node.
    pub late_actions: HashMap<P, G>,
    /// Under `--compat=tlc`, the operands of `\cup`, `\cap`, `\` and
    /// `\subseteq` that TLC keeps lazy: an element is tested against the parts
    /// they are written with, which an empty value no longer shows.
    pub kept: HashSet<P>,
    /// Among those, the constant filters that give an empty set. TLC keeps
    /// the value of a constant, and enumerating it once replaces its domain.
    pub kept_filters: HashSet<P>,
    /// Under `--compat=tlc`, every set node TLC keeps lazy, wherever it
    /// stands. TLC evaluates any other set in full.
    pub lazy_sets: HashSet<P>,
    /// The filters over a set that TLC never lists, such as `SUBSET S`, whose
    /// condition it evaluates only on the element asked about.
    pub lazy_filters: HashSet<P>,
    /// The nodes that may have an effect (`TLCSet`, `PrintT`), which must not
    /// be evaluated a second time.
    pub effects: HashSet<P>,
    /// Among those, the nodes that may do more than read a register: one that
    /// is open in an equality TLA+ leaves unspecified stops the evaluation
    /// around it, since its effect may have happened never or twice. By node,
    /// and empty in a plan without any ([`Code::acts`]).
    pub acts: Vec<bool>,
    /// What each filter, set image and set operation without an effect reads,
    /// by its node (`Machine::recent`).
    pub reads: HashMap<P, std::sync::Arc<Reads>>,
    /// The right operands of `\cap` that TLC holds as sets of listed elements.
    pub listed: HashSet<P>,
    /// The filters of large constant definitions left to their uses, by
    /// their nodes.
    pub left: HashMap<P, std::sync::Arc<crate::kept::Kept>>,
    /// Which nodes have a value under every reading of an open equality.
    /// Empty under `--compat=tlc`, which leaves no equality open.
    pub certain: crate::certain::Table,
}

impl Code {
    /// Whether evaluating the node `p` may do more than read a register.
    #[inline]
    #[must_use]
    pub fn acts(&self, p: P) -> bool {
        self.acts.get(p as usize).is_some_and(|acts| *acts)
    }

    /// How many of the definitions left to their uses have been built.
    #[must_use]
    pub fn kept_built(&self) -> usize {
        self.left
            .values()
            .filter(|kept| kept.built().is_some())
            .map(std::sync::Arc::as_ptr)
            .collect::<std::collections::HashSet<_>>()
            .len()
    }
}

/// An initial predicate or next-state action.
#[derive(Clone, Debug)]
pub struct Action {
    /// TLC's name of the action.
    pub name: String,
    /// The generator.
    pub g: G,
    /// The frame size.
    pub frame: u32,
    /// The frame slots preset by splitting (`\E` and parameter values).
    pub preset: Vec<(u32, Handle)>,
}

/// One conjunct of an invariant or constraint.
#[derive(Clone, Debug)]
pub struct Conjunct {
    /// The boolean body.
    pub p: P,
    /// The unprimed variables it reads, as a mask.
    pub reads: u64,
    /// Whether the parent-delta skip applies (pure, no free slots, read set
    /// known).
    pub skippable: bool,
    /// The memo site, if any.
    pub site: Option<u32>,
}

/// An invariant or state constraint.
#[derive(Clone, Debug)]
pub struct Check {
    /// The configured name.
    pub name: String,
    /// The conjuncts, in order.
    pub conjuncts: Vec<Conjunct>,
    /// The frame size.
    pub frame: u32,
}

/// The compiled specification.
#[derive(Clone, Debug)]
pub struct Plan {
    /// The node arrays.
    pub code: Code,
    /// State variable names, by index.
    pub vars: Vec<String>,
    /// The initial predicates.
    pub init: Vec<Action>,
    /// The next-state actions, in TLC's order.
    pub next: Vec<Action>,
    /// `INVARIANT`s.
    pub invariants: Vec<Check>,
    /// `CONSTRAINT`s.
    pub constraints: Vec<Check>,
    /// `ACTION_CONSTRAINT`s.
    pub action_constraints: Vec<Check>,
    /// Implied initial predicates (`PROPERTY` parts checked on the initial
    /// states).
    pub implied_inits: Vec<Check>,
    /// Implied actions (`[A]_v` of `[][A]_v` in `PROPERTY`s), step
    /// predicates.
    pub implied_actions: Vec<Check>,
    /// Whether deadlock is checked.
    pub check_deadlock: bool,
    /// `SYMMETRY`: states are keyed by their canonical image.
    pub symmetry: Option<crate::symmetry::Symmetry>,
    /// The plan's effects: the engine then runs one worker, in TLC's
    /// order.
    pub effects: Effects,
    /// `VIEW`: its value, the one conjunct, keys the state.
    pub view: Option<Check>,
    /// Compile statistics.
    pub stats: CompileStats,
    /// The frame slots a bound optional atom's role binds
    /// ([`crate::compile::compile_bound_test`]: `\E` variables and inlined
    /// parameters of its scope), with their values, which the caller
    /// installs after entering the check's frame; empty otherwise.
    pub bound_preset: Vec<(u32, Handle)>,
    /// The pure `ASSUME`s ([`crate::compile::Handoff::assumptions`]) the
    /// compiler evaluated to `TRUE`, in order.
    pub startup_assumptions: Vec<dive_ir::DefId>,
    /// The pure `ASSUME` after [`Self::startup_assumptions`] that the
    /// compiler evaluated to `FALSE`, where it stopped; `None` when it found
    /// them all `TRUE` or stopped at one it did not evaluate to a Boolean.
    pub startup_assumption_false: Option<dive_ir::DefId>,
    /// The pure `ASSUME` where the compiler stopped, with the set that it
    /// searched first in it, for an element that decides, when it found none
    /// within [`crate::Opts::search_limit`].
    pub startup_searched: Option<(dive_ir::DefId, dive_value::Value)>,
}

/// What effects a plan has (`Info::effect`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts about the plan"
)]
pub struct Effects {
    /// Any effect (`Print`, `PrintT`, a random draw, `TLCSet`, `TLCGet`).
    pub any: bool,
    /// `Print` or `PrintT`.
    pub prints: bool,
    /// `RandomElement`, `RandomSubset` or `RandomSetOfSubsets`: the engine
    /// starts each expansion's random stream (`crate::random`).
    pub draws: bool,
    /// `TLCSet` or `TLCGet` of a register (not of `"level"`).
    pub registers: bool,
    /// `TLCSet`, or `TLCGet` of a string key other than `"level"`: a
    /// register or checker value that can change while the search runs.
    /// Without it the plan only reads integer registers, which keep the
    /// values the start-up evaluation wrote.
    pub register_changes: bool,
    /// `TLCGet("level")`: the engine sets `Machine::level`.
    pub level: bool,
    /// `TLCGet("duration")` outside the comparison that is the condition of
    /// `TLCSet("exit", ...)`, where the elapsed time could change a result
    /// and not only when the run stops. Simulation refuses to read it then.
    pub duration_outside_exit: bool,
}

/// What the compiler did.
#[derive(Clone, Copy, Debug, Default)]
pub struct CompileStats {
    /// Value nodes.
    pub nodes: usize,
    /// Generator nodes.
    pub gnodes: usize,
    /// Operator applications inlined.
    pub inlined: usize,
    /// Arguments substituted directly.
    pub aliased: usize,
    /// Arguments bound to thunks.
    pub thunks: usize,
    /// Arguments re-evaluated by name.
    pub by_name: usize,
    /// Subexpressions folded to constants.
    pub folded: usize,
    /// State-level definitions cached once per frame activation.
    pub cached_defs: usize,
    /// Folds abandoned because they ran out of fuel.
    pub fold_abandoned: usize,
    /// Folds not attempted because the compile-time budget was spent.
    pub fold_skipped: usize,
    /// Loop iterations spent folding.
    pub fold_fuel: u64,
    /// Wall time spent folding, in nanoseconds.
    pub fold_nanos: u64,
    /// Filters, function constructors and set operations the core builds
    /// eagerly where TLC is lazy (`Node::Spec`).
    pub speculative: u64,
    /// `INSTANCE` substitutions bound.
    pub substituted: usize,
    /// Applications of lazy function constructors evaluated for their
    /// argument alone (`Node::Beta`).
    pub beta: u64,
    /// Constant definitions the binder left to the core, evaluated here
    /// ([`crate::compile::Handoff::deferred`]), and closed zero-arity
    /// definitions too large to fold, evaluated once at their first use
    /// ([`crate::compile::SETTLE_FUEL`]).
    pub startup_values: usize,
    /// Wall time spent evaluating them, in nanoseconds.
    pub startup_nanos: u64,
    /// Calls their evaluation answered from its call results.
    pub startup_call_hits: u64,
    /// Those the core did not evaluate whose value the binder's evaluation
    /// supplied ([`crate::compile::Handoff::startup_evaluator`]).
    pub startup_fallbacks: usize,
    /// Those left to their uses: filters of more than 2^24 elements
    /// ([`crate::kept`]).
    pub startup_left: usize,
}
