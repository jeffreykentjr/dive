# 0181: Interfaces of the symbolic engine

- **Status:** accepted
- **Date:** 2026-12-23
- **Extends:** ADR 0168, 0173. Sits under ADR 0177 (temporal), 0178 (data),
  0179 (SMT) and 0180 (constants), whose texts are still in design.

## Context

`dive-symbolic` holds several partial implementations of TLA+. Its transition
relation is built directly as decision diagrams (`Model::action_effects`,
`Value` over `Bdd`), strategies choose each other by refusal text, and partial
operators travel in side tables. SMT, temporal checking, learned relations and
new layouts are to be built at the same time, so the types they share are
fixed first.

## Decision

The pipeline is: bind, export (`SymbolicInput`), **lower** to a `System`,
**layout**, then a backend. Lowering is the only TLA+ walk for lowered
engines. No type named below mentions a BDD, except inside the BDD backend's
associated types.

Where the code lives:

| Code | Place |
|---|---|
| `datum`, `sort`, `term`, `system`, `lower`, `infer`, `layout`, `space`, `unroll`, `finding` | modules of `dive-symbolic` |
| BDD backend | `dive-symbolic`, module `bdd_backend` |
| SMT backend | new crate `dive-smt`, depending on `dive-symbolic` and `dive-ir` only; `dive-api` depends on it |
| Learned relations | `dive-api` implements the Core expansion trait declared in `dive-symbolic` |
| Router, engines, report rendering, trace validation, processes and files | `dive-api::symbolic` |

`dive-smt` is pure in the sense of ADR 0168: it returns script bytes and reads
answer bytes. It adds one crate to publication. This replaces the module
placement in the SMT design.

### 1. Values, sorts and universes

```rust
/// A TLA+ value, canonical: a function on 1..n is a Tuple, a function on
/// strings is a Record, set members and function keys are sorted and unique.
pub enum Datum {
    Bool(bool), Int(BigInt), Str(String), Model(String),
    Tuple(Vec<Datum>), Record(Vec<(String, Datum)>),
    Set(Vec<Datum>), Function(Vec<(Datum, Datum)>),
}

pub struct SortId(pub u32);
pub enum Sort {
    Bool, Int, Str, Model,
    Tuple(Vec<SortId>),
    Record(Vec<(String, SortId)>),
    Function { key: SortId, value: SortId },   // domain may vary
    Set(SortId),
    Seq(SortId),
    Union(Vec<SortId>),                        // one variable, several kinds
}
```

A sort says what shape a value has. A universe says which values are possible,
and belongs to the layout, not to the sort:

```rust
/// A position inside the state: a variable and a path into its value.
pub struct Place { pub var: VarId, pub path: Vec<PathStep> }
pub enum PathStep { Field(String), At(Datum), Element, Position(usize) }

pub enum Universe {
    Values(Vec<Datum>),                  // finite, in Datum order
    Interval { low: BigInt, high: BigInt },
    Length { max: usize },               // sequences
    Unbounded,                           // only the SMT backend accepts it
}

pub struct Layout { pub universes: OrderedMap<Place, Universe>, pub source: LayoutSource }
pub enum LayoutSource { TypeInvariant(String), Inferred, Grown { rounds: u32 } }
pub struct Escape { pub place: Place, pub values: Vec<Datum> }
```

There is one layout service, `layout(&System, &LayoutRequest)` and
`grow(Layout, &[Escape])`, used by every strategy. A backend that meets a value
outside a universe returns the `Escape`; only the service decides whether to
grow, and a layout that does not converge is a refusal naming the `Place`.
Every value has one encoding under a layout, so counts stay exact.

No universe comes from another backend's search. The service builds them from
the `System` alone: model values and strings are the closed set in the
constants and the module; set members and function keys come from the type
invariant's constant sets, and otherwise from a fixpoint over what `Init` and
the updates can construct, evaluated on values, with no diagram. A universe
that cannot be bounded is `Unbounded`: a finite backend refuses it, and SMT
encodes integers as `Int` and such a set as a membership predicate. A universe
is a claim to be checked: a result holds only if no reachable step (bounded) or
no step from the candidate (induction) leaves the layout, so SMT issues the
`LeavesLayout` query and feeds a `Sat` back as an `Escape`.

### 2. Transition form

Terms are a hash-consed arena. `TermId` equality is structural equality, and a
term carries no sort, so lowering needs none. A later analysis,
`infer_sorts(&System) -> Result<Sorting, Unsupported>` in module `infer`, gives each term, bind
and variable its `SortId` in a side table. SMT and the layout service read it;
evaluating a term over values does not need it.

```rust
pub enum Frame { Current, Next }
pub enum Term {
    Const(Datum),
    Read { var: VarId, frame: Frame },
    Bound(BindId),
    Not(TermId), And(Vec<TermId>), Or(Vec<TermId>), Ite(TermId, TermId, TermId),
    Eq(TermId, TermId), Arith(ArithOp, Vec<TermId>), Compare(CmpOp, TermId, TermId),
    Before(TermId, TermId),                      // TLC enumeration order
    Infinite(Infinite),                          // Nat, Int, STRING, Seq(S)
    Tuple(Vec<TermId>), Record(Vec<(String, TermId)>), Field(TermId, String),
    Lambda { bind: BindId, domain: TermId, body: TermId },
    Apply(TermId, TermId), Except(TermId, TermId, TermId), Domain(TermId),
    Enumerate(Vec<(TermId, TermId)>),            // (guard, element)
    Interval(TermId, TermId), PowerSet(TermId), FunctionSet(TermId, TermId),
    Filter { bind: BindId, domain: TermId, keep: TermId },
    Map { binds: Vec<(BindId, TermId)>, body: TermId },
    SetOp(SetOp, TermId, TermId), BigUnion(TermId),
    Member(TermId, TermId), Subset(TermId, TermId), Cardinality(TermId),
    Seq(SeqOp, Vec<TermId>),
    Quant { kind: QuantKind, bind: BindId, domain: TermId, body: TermId },
    Choose { bind: BindId, domain: TermId, body: TermId },
    Fold { over: TermId, start: TermId, acc: BindId, item: BindId, step: TermId },
}
```

Lowering inlines operators, `LET`, `INSTANCE` substitutions and overrides.
Quantifiers, `CHOOSE` and comprehensions stay as terms: the BDD backend expands
them over universes (with a shared helper), SMT expands or instantiates them.
Adding a `Term` variant is a hook-only change to `term.rs` that lands before
the feature.

`pub enum Infinite { Nat, Int, Str, Seq(TermId) }` is read by membership. A
finite backend refuses to enumerate one. Record sets and `S \X T` are lowered
as `Map` over binds; structural `RecordSet` and `Product` variants are added
when membership in them must not enumerate.

```rust
pub struct System {
    pub terms: Terms,
    pub vars: Vec<VarDecl>,              // id, name
    pub atom_order: Vec<Datum>,          // strings and model values, in value order
    pub init: Vec<Branch>,
    pub actions: Vec<Action>,            // in the order dive splits Next
    pub invariants: Vec<Predicate>,
    pub constraints: Vec<Predicate>,
    pub action_constraints: Vec<Predicate>,
    pub assumptions: Vec<Predicate>,
    pub check_deadlock: bool,
    pub symmetry: Option<Symmetry>,
}
pub struct Action { pub name: String, pub location: ExprId, pub branches: Vec<Branch> }
pub struct Branch {
    pub choices: Vec<Choice>,            // later domains may read earlier binds
    pub guard: TermId,
    pub updates: Vec<Update>,            // exactly one per variable, in var order
    pub faults: Vec<Fault>,
}
pub struct Choice { pub bind: BindId, pub domain: TermId }
pub enum Update { Unchanged, Assign(TermId) }
pub struct Predicate { pub name: String, pub holds: TermId, pub faults: Vec<Fault> }
pub struct Fault {
    pub after: u32,                      // choices bound where it is evaluated
    pub when: TermId,
    pub class: FaultClass,
    pub at: ExprId,
}
```

Rules every producer and consumer relies on:

- **Deterministic effects.** All nondeterminism is in `choices`. `guard` and
  `updates` read `Current` and binds only; lowering substitutes reads of
  already assigned primed variables. `Init` branches assign every variable and
  read no state. `Frame::Next` appears only in action predicates (action
  constraints, `[][A]_v`, fairness atoms).
- **Counts.** `generated` is the number of triples (source state, branch,
  choice tuple) whose guard is true; for `Init`, of pairs (branch, choice
  tuple). A choice ranges over distinct values: equal members of a domain are
  one choice. Branch splitting follows Core, including every `\/` and `\E` in
  action position. A backend may eliminate choices existentially only for
  images, never for counts.
- **Choices are variables.** Lowering never expands a choice domain: `\E r \in
  SUBSET S` is one `Choice` with domain `PowerSet(S)`, and `x' = r` or
  `x' = [x EXCEPT ![i] = r]` stays `Assign(Bound(r))` or
  `Assign(Except(..))`. A state-level `\A i \in S` in action position whose
  body has alternatives (`\/`, `\E`) may be lowered, instead of as a product of
  branches, as one choice `f` from `FunctionSet(S, J)`, `J` numbering the
  alternatives, with guard `\A i \in S` of alternative `f[i]`. The counts are
  the same, and `S` may depend on the state.
- **Encoding choices.** A backend may encode a choice as variables (membership
  bits for `PowerSet`, an index per key for `FunctionSet`) rather than one
  image per value. A bit outside a state-dependent `S` is forced false, so that
  `generated` counts models over state and choice variables. In the BDD backend,
  a choice that an update assigns directly, whole or through `EXCEPT`, uses the
  next-state bits of that place: separate choice bits ordered after the state
  make `rcvd' = r` exponential. Edges, `ENABLED` and action atoms quantify the
  choices; witnesses are states, so traces need no choice values.
- **Definedness.** A partial operator never changes a term's meaning through a
  side flag. Lowering emits a `Fault` whose `when` includes the path condition
  under which dive evaluates it, left to right. In a state where a fault holds,
  backends may give the faulting term any value, because the run ends there.
  `when` reads only the binds of the first `after` choices and is checked for
  every tuple of those, also when a later domain is empty. A predicate's faults
  have `after` 0.
- **Faults under a binder.** `\E`, `\A` and `CHOOSE` stop at the first element
  that decides them, in TLC's order, as `dive check` does. With body `P` and
  body fault `F`, `\E x \in S` faults when `F(x)` holds for some `x` with no
  `y` in `S` such that `Before(y, x) /\ ~F(y) /\ P(y)`; `\A` uses `~P(y)`.
  With several variables in one bound list the first varies fastest, so
  lowering nests the last one outermost. Set comprehensions evaluate every
  element, so any faulting element is a fault; a function constructor's body
  faults where `dive check` evaluates it. `Before` is the order in which `dive check`
  sorts a set (`dive-value`'s total order, not `Datum`'s `Ord`): model values,
  Booleans, integers, strings, finite sets (by size, then members), then
  functions, tuples and records (by domain size, domain, values). Names follow
  `atom_order`, which lowering builds from `SymbolicInput::atom_names` (TLC's
  order, exported in the TLC profile) and otherwise by byte order. Where
  `dive check` enumerates a domain in some other order, as it may for `SUBSET`,
  function, record and product sets, and a reached state has both a deciding
  and a faulting element, the backend refuses; with no deciding element the
  fault is certain.
- **Order at a reached state.** Invariant faults, invariants, action faults,
  deadlock.
- **`ENABLED`** needs no term: lowering writes it as a quantified formula over
  the action's branches (guard holds and the subscript changes), independent of
  the layout and of constraints.

`lower(&SymbolicInput) -> Result<System, Unsupported>`.

### 3. Findings, outcomes and errors

Engines return a `Finding`; `dive-api` turns it into an `Outcome` after trace
validation. `Finding`, in module `finding` of `dive-symbolic`, has the variants
and fields of `Outcome` below, with the unvalidated `witness::Trace` where
`Outcome` has `ValidatedTrace` (`Violation` is named `Candidate`). Architecture
step 1 defines it, in place of `session::Finding`. Only the validator constructs
`ValidatedTrace`. This section is
implemented by architecture step 1, and exit codes stay those of ADR 0173.

```rust
#[non_exhaustive]
pub enum FaultClass { Evaluation, Assumption, Configuration }
pub enum Claim { Exhaustive, Bounded { steps: u32 }, Inductive, Sampled { runs: u64, depth: u32 } }
pub enum Outcome {
    Holds { claim: Claim, counts: Option<Counts> },
    Violation { kind: ViolationKind, trace: ValidatedTrace },
    NotProved { obligation: String, cti: Option<ValidatedTrace>, reason: String },
    ModelError { class: FaultClass, at: Option<Origin>, message: String, trace: Option<ValidatedTrace> },
    Unsupported(Unsupported),
    Stopped { reason: StopReason, progress: Progress },
    Failed { message: String },
}
pub enum ViolationKind { Invariant(String), Deadlock, Properties(Vec<String>) }
pub struct Unsupported { pub feature: Feature, pub detail: String, pub at: Option<Origin> }
```

`ModelError` (an evaluation error, a failed `ASSUME`, a configuration error) is
not `Unsupported`. Nothing reads `detail` or any message to decide what to do
next. Exit codes and report rows are rendered from `Outcome` in one module.

### 4. Router and capabilities

```rust
pub enum Feature {
    Invariants, Deadlock, ActionProperty, Temporal, StrongFairness, TraceInvariant,
    Constraint, ActionConstraint, Symmetry, View,
    Induction, Bounded, Sample, OpenConstants, UnboundedValues,
    Construct(&'static str),             // a language form lowering or a backend lacks
}
pub struct Capabilities { pub features: FeatureSet, pub claims: &'static [ClaimKind] }

pub trait Engine {
    fn name(&self) -> &'static str;
    fn capabilities(&self) -> Capabilities;
    fn admit(&self, problem: &Problem) -> Result<Box<dyn Prepared>, Unsupported>;
}
```

`Problem` holds the `SymbolicInput`, the request and the lowering result, so an
engine that evaluates with Core does not need lowering to succeed. The features
a problem requires are computed once from the input and the request. The router
skips an engine that lacks one. For a named strategy that is the refusal; for
`auto` the next engine in preference order is tried, and after the last one the
result is the explicit fallback carrying every refusal. An `Unsupported` from a
run that had already been admitted also falls through in `auto`. A candidate the
validator rejects is `Failed` and never falls through. The fallback
is never reported as a symbolic answer. `encoding` in the report names the
backend used.

### 5. Backend traits

**Fixpoint** (reachability, action properties, fair cycles, bad prefixes,
bounded layers), implemented by the lowered BDD backend and by learned
relations:

```rust
pub trait StateSpace {
    type Set: Clone + PartialEq;         // states
    type Edges: Clone;                   // predicate over (current, next)
    type Atom;                           // lowered predicate, or Core expression and scope
    fn initial(&mut self) -> Result<Self::Set, Halt>;
    fn actions(&self) -> &[ActionLabel];
    fn steps(&mut self, action: usize) -> Result<Self::Edges, Halt>;  // constraints applied
    fn stutter(&mut self) -> Result<Self::Edges, Halt>;
    fn post(&mut self, from: &Self::Set, along: &Self::Edges) -> Result<Self::Set, Halt>;
    fn pre(&mut self, to: &Self::Set, along: &Self::Edges) -> Result<Self::Set, Halt>;
    fn state_atom(&mut self, atom: &Self::Atom) -> Result<Self::Set, Halt>;
    fn action_atom(&mut self, atom: &Self::Atom) -> Result<Self::Edges, Halt>;
    // Boolean operations and emptiness on Set and Edges; sources(Edges) -> Set
    fn pick(&mut self, set: &Self::Set) -> Result<Vec<Datum>, Halt>;  // one value per variable
    fn count(&mut self, set: &Self::Set) -> Result<Counts, Halt>;
}
pub enum Halt { Grow(Vec<Escape>), Fault(FaultHit), Unsupported(Unsupported), Stopped(StopReason), Bug(String) }
```

`pre` need only be exact for states already reached. Search, temporal and
witness code is written against this trait alone.

**Unrolling** (bounded checking, k-induction, induction, trace invariants),
implemented by BDD frames and by SMT. Queries are batches, so that a solver can
run in another process:

```rust
pub struct Query { pub id: String, pub frames: u32, pub clauses: Vec<Clause> }
pub enum Clause {
    Init { frame: u32 },
    Step { from: u32, action: Option<usize> },
    Holds { predicate: PredicateId, frame: u32 },
    Fails { predicate: PredicateId, frame: u32 },
    Faults { frame: u32 },               // some fault holds
    InLayout { frame: u32 },
    LeavesLayout { frame: u32 },
    Deadlocked { frame: u32 },
}
pub enum Answer { Sat(Vec<Vec<Datum>>), Unsat, Unknown(String) }   // one state per frame
pub trait Unrolling {
    fn discharge(&mut self, system: &System, layout: &Layout, queries: &[Query])
        -> Result<Vec<Answer>, Halt>;    // same length and order as queries
}
```

One driver builds the obligations for every backend. Only `Unsat` proves. A
`Sat` model is a candidate until replayed.

### 6. Trace and report format

The trace document is `dive-trace`; versions 1 to 10 exist. Lassos, stuttering,
bad prefixes, action labels and `shift` need nothing new. New numbers, each used
only by documents that need it:

| Version | Adds |
|---|---|
| 11 | `constants: {name: value}`, the assignment of open constants |
| 12 | ending `{"kind": "induction", "obligation": ..., "name": ...}`: the first state need not satisfy `Init` |
| 13 | ending `{"kind": "trace-invariant", "name": ...}` |

Every symbolic trace labels each step with the action's name and location. ITF
is an output rendering of a validated trace, not a second internal form.

The report row stays `dive-symbolic-report-v1` and only gains fields. It is
rendered from `Outcome` and holds: `format`, `strategy`, `encoding`, `module`,
`config`, `verdict`, `claim`, `distinct`, `generated`, `depth`, `bound`,
`property`, `failed_obligation`, `feature`, `reason`, `constants`,
`trace_validated`, `counterexample`, `seconds`. Fields that do not apply are
absent.

## Consequences

- Backends can be developed against hand-built `System`s before lowering
  covers the language.
- The existing engine keeps working while lowering grows: a strategy moves to
  `System` when lowering covers what it answers today, then the old walk is
  deleted. New language forms still go into `eval/` until then.
- `Datum` order replaces Python `repr` order once the frozen probe records are
  replaced; until then the current encoder keeps `pyrepr::Key`.
- A change to any signature here is a change to this ADR.
