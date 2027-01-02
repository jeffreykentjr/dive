# Symbolic checking

`dive check --strategy NAME` selects a search or proof method for the
same `.tla` and `.cfg` files as Core. The finite strategies run inside
`dive` and need no separate worker. The SMT strategy calls an external
solver. See [installation](install.md) and the
[Rust API](rust-api.md#run-a-symbolic-search).

The symbolic strategy represents sets of states with decision diagrams.
The compiled strategy visits individual packed states. Finite induction
enumerates concrete states when building a certificate and checks the
proof obligations when verifying one.

Try symbolic search when a model has many combinations of a few finite
fields. It can count reachable states far beyond what Core can store, and an
induction proof can establish safety for domains whose reachable set no
search could enumerate. Every counterexample is replayed by dive's
independent trace validator before it is reported.

| Strategy | Question it answers | Report format |
| --- | --- | --- |
| `--strategy auto` | Picks one of the finite strategies below, or runs Core | The selected strategy's, or Core's report |
| `--strategy symbolic` | Exhaustive search with exact counts; induction; edits; `--property-proof` | `dive-symbolic-report-v1`, `dive-property-proof-v1` |
| `--strategy compiled` | Exhaustive search over a packed state layout, with up to 8 workers | `dive-symbolic-report-v1` |
| `--strategy occupancy` | Exhaustive search over population counts of interchangeable processes | `dive-occupancy-report-v1` |
| `--strategy finite-induction` | A portable certificate that a finite predicate is inductive | `dive-finite-induction-report-v1` |
| `--strategy symbolic-path` | Exact-depth path queries and k-induction over one relation | `strategy: "symbolic-path"` rows |
| `--strategy smt` | Bounded paths, or induction, by an SMT solver, with unbounded integers | `strategy: "smt"` rows |

Named inductive predicates and source obligations are checked from Rust
([below](#named-induction-and-source-obligations)).

A symbolic strategy checks invariants, deadlock and, where noted below,
action and temporal properties. Expressions outside the
supported fragment are refused by name
([what is refused](#what-is-refused-by-name)). For those, run `dive check`
without `--strategy`. `--strategy symbolic` also applies `ACTION_CONSTRAINT`, as TLC does, when it
searches one revision exhaustively, and so do `--strategy compiled` and
`--strategy symbolic-path`; the other strategies refuse it, and `auto` runs
Core. A temporal property is then checked on the steps the constraint admits,
while `ENABLED` and fairness still see the others.

When using the `dive-symbolic` Rust API directly, a `Session` searches
a revision from `Init` if either that revision or its predecessor has
an action constraint. A rejected step can still violate an invariant.
Proofs and domain refinement refuse action constraints.

Action properties, `PROPERTY [][A]_v`, are checked by that exhaustive
`symbolic` search and by `compiled`, also under `SYMMETRY`, and by
`symbolic-path` within its bounds and in its induction step. As in TLC, every step is checked, also one to a
state already reached, one that leaves the `CONSTRAINT` and one an
`ACTION_CONSTRAINT` rejects. A violation is `verdict:
"action-property-violation"`, exit 13, with a validated trace that ends on the
violating step. `PROPERTY []P` for a state predicate `P` is checked as an
invariant. The other strategies refuse action properties, and `auto` runs Core.
A state predicate alone, `PROPERTY P`, is checked on the initial states only, as
in TLC, which the check says in a warning.

A specification used as a property, `PROPERTY Abs!Spec` of an `INSTANCE` or a
formula `Init /\ [][A]_v`, is checked the same way: its initial predicate on
every initial state (`verdict: "property-violation"` with a one-state trace)
and its steps as an action property. If the specification also requires
fairness or another temporal condition, the exhaustive `symbolic` search,
`compiled`, or `symbolic-path` within its bound, checks each of those conditions
after the initial states and steps pass.
It reports the configured property name once even when that property
has several temporal conjuncts.

An instance can bind a variable to an expression, as in
`R == INSTANCE Reachable WITH pc <- pcBar`. `WF`, `SF` and `ENABLED` of an
action of `R` then ask for a step of the instance's own state: `pc` starts at
the value of `pcBar` and can become anything the action allows, whether or not
a step of the specification leads there. Whether a step of the specification
is a step of the action is read from the values of `pcBar` before and after
it. The search refuses a violation whose trace replay cannot evaluate such an
`ENABLED`. It also refuses the question when something written outside `R`
reads the next state in it, as the argument of `R!Can(pc' = 1)` does: `pc'`
there and in `R` could be one variable or two. With `--compat=tlc` an action
of this kind is refused, except one that sets a Boolean state predicate or a
scalar and has a witness in the finite layout.

The property can lie under an instance of an instance, as `J!I!Spec` or a
definition of `J` built from `I!Init` and `I!Next`. A variable of the inner
module is then read through every instance around it.

The scalar form `WF_x(G /\ x' = 1)` can read other variables in the
source guard `G`. A step may change those variables too. A direct
assignment can witness enabledness even for a target outside the finite
layout. Where the action primes a state expression, as in `(x + y)' = 1`,
the search needs a witness for that expression. The same rules apply
to `SF`. Direct temporal claims use the definitions selected by the
configuration, including a replacement for a guard, target or action.

For example, take the EWD998 module and configuration from the
[pinned ring model](../../conformance/reports/perf/2026-11-21-ewd998-fair-ring.json).
Set `EWD998` to the `specifications/ewd998` directory and
`COMMUNITY_MODULES` to the directory containing its pinned `Functions.tla`.
For a small run, copy the configuration to `Two.cfg` and change only
`N = 4` to `N = 2`.

```sh
dive check "$EWD998/EWD998.tla" --config Two.cfg \
  --library-path "$COMMUNITY_MODULES" --strategy symbolic --output json
```

This checks the three invariants, `Liveness` and the entire `TDSpec`
refinement property. Expect 33,664 generated states, 6,876 distinct and
depth 28. From the repository root, export both variables and run
`python3 scripts/perf/scale/test_ewd998_cli.py` to check the two- and
three-node counts against the published record with `target/release/dive`
or a binary specified by `DIVE_BIN`.

Temporal properties, with `WF`, `SF`, `ENABLED` and any other temporal
conjunct of the specification, such as `<>[][A]_v`, are checked by the
exhaustive `symbolic` search of one revision and by `compiled`
([how it searches](#temporal-properties-in-the-compiled-search)), both without
symmetry, once the search has found no invariant, action-property or deadlock
violation. A violation is
`verdict: "liveness-violation"`, exit 13, with a validated trace that ends in
a lasso or in stuttering and names every property its word violates. When a
property is already violated by a finite prefix and the specification has no
fairness or other such conjunct, the trace is that prefix (`ending.kind: "bad-prefix"`), the exit
code is 12 as in TLC, and the counts are those of the search up to that depth.
A deadlock or invariant violation anywhere in the model is reported first,
unless no behavior satisfies one of the properties (`~<>TRUE`). A
successful row lists the checked names in `temporal_properties`.
`symbolic-path` checks the same properties within its path bound
([below](#temporal-properties-within-a-bound)). The other strategies refuse
temporal properties, and `auto` runs Core. The symbolic search keeps every layer and
repeats images until it reaches a fixed point, so it can take much longer than
the reachability search. As in plain `dive check`, a property that is a tautology, such as `([]<>P) => TRUE`,
ends the check before any `ASSUME` or initial state is evaluated (exit 77).
A state predicate of a property that is undefined on an initial state, as in
`<>(1 \div x = 1)` from `x = 0`, is an evaluation error that comes before a
deadlock and before any violation but that of an earlier initial state (exit
255, 75 when TLC meets such an error on two initial states, or 151 when an
`ENABLED` reads a primed variable that has no value yet). The check
reports the deadlock or violation instead when TLC's error depends on the order
in which it reads the property's predicates, as in `<>(x = 0) \/ 1 \div x = 1`,
where `x = 0` already decides the property. It does so too when it cannot
evaluate the predicate itself: with more than 65,536 initial states, or in a
model with effects such as `PrintT`. It also reports the violation of an
initial state when `Init` reads strings, model values or records, whose order
in TLC decides which initial state comes first. Without a deadlock or violation
the check reports the evaluation error in the same cases and refuses the
property in the others. When an initial state violates an invariant and the
error comes first, the row has verdict `evaluation-error` and, as in TLC, also
the violating state as a validated trace. It also refuses a property when one of its predicates is
undefined only in a later state, such as a sequence index out of range there,
where TLC stops with an error, and when the subscript of a fairness condition
reads a variable to which its action gives no primed value. `WF_x(x' = x + 1)`
beside a variable `y` is checked: a step that also changes `y` is a step of
that action.
A property can name a step, as in `[]<><<Tick>>_hr`, also where `Tick` and `hr`
are defined over the variables, as the steps of a refinement mapping are.
Another action in a temporal formula, such as `[]<>(x' = 1)`, is refused.

An operator argument or `LET` value that contains a prime refers, inside
`ENABLED`, to the successor `ENABLED` looks for. With
`Op(p) == ENABLED (x' = 1 /\ p = 5)`, `Op(x')` is false in every step, as in
TLC. A bound variable keeps its value: `\E i \in {x'} : Op(i)` is true when
the step assigns 5 to `x`.

In `Init`, the unprimed variables of an `ENABLED` are the ones the conjuncts to
its left have assigned: `Init == x \in 0..2 /\ ENABLED (x' = 1 /\ x = 1)` has
one initial state. An `ENABLED` that reads a variable `Init` assigns only later
is refused by name, where TLC stops with an error.

An `ENABLED` under a prime, as in `(ENABLED A)'`, is refused by name, also when
the prime stands on an operator, an argument or a `LET` value that contains it.

A recursive Boolean expression can stop at a short-circuiting operand.
For example, `R(k) == k = 0 \/ R(k - 1)` ends at zero when read as an
invariant. A disjunction used to generate successors still explores every
alternative, even after one has succeeded.

For a scalar lookup such as `Find(i) == IF leaf[i] THEN i ELSE Find(child[i])`,
the layout may admit a cycle that no reachable state contains. A recursive
call past the nesting limit records the states that require it. Reaching any
of those states still refuses the check and names the operator.

## A first check

Save this model, which delivers each receipt at most once:

```sh
cat > Receipts.tla <<'TLA'
---- MODULE Receipts ----
CONSTANT IDs
VARIABLE got
TypeInvariant == got \subseteq IDs
Init == got = {}
Next == \/ \E i \in IDs \ got : got' = got \cup {i}
        \/ UNCHANGED got
Empty == got = {}
====
TLA
cat > Receipts.cfg <<'CFG'
CONSTANT IDs = {a, b, c}
INIT Init
NEXT Next
INVARIANT TypeInvariant
CFG
dive check Receipts.tla --strategy symbolic --output json
```

The row reports `verdict: "success"` with 8 distinct states, 21 generated
states including the initial state, and depth 4: the same counts as
`dive check Receipts.tla --workers 1 --store exact --compat=tlc`.

A symbolic check runs in the profile of the invocation: the default profile,
or TLC's under `DIVE_COMPAT=tlc`. The profile decides how the cfg file is
read and how constants are evaluated, and every counterexample is replayed
in it. In the default profile the bit-level strategies hold every integer of
magnitude below 2^4096, exactly, and refuse a literal or result beyond that by
name ("integer outside the symbolic engine's range"), and, as Core does, an
interval end outside 61 bits. Under `DIVE_COMPAT=tlc` they refuse one outside
TLC's 32-bit integers, where TLC reports an overflow, and so does the
whole-values model for its numerals. Every projected integer counter of
`--property-proof` is refused there too, including one that never grows past 32 bits,
such as `n' = n + 1` taken once; run such a proof in the default profile
([compat gaps](../tlc-differences.md#compat-gaps)).
`DIVE_COMPAT` must be exactly `tlc` or `dive`; an empty one is unset, and any
other value is a usage error. Every row names its profile as
`"profile": "dive"` or `"profile": "tlc"`.

Module literals use the same integer range in binary (`\b11111`),
octal (`\o37`), hexadecimal (`\h1F`) and decimal (`31`). Prefix letters
can be uppercase or lowercase.

The configuration defaults to the module name with a `.cfg` extension.
Use `--config FILE` to name another. The named finite strategies print one
JSON object per check by default. Use `--output human` for a readable result
with the states and action labels of every inline counterexample. It also shows
the seed and states of a sampled path, and the states that fail an induction
check. Those may be unreachable, and the text says so.

```sh
dive check Receipts.tla --strategy symbolic --output human
```

Both formats use the same [exit codes](#exit-codes). With `--trace FILE`,
the report gives the path and the file holds the JSON trace. For a module that
does not parse, or an `INIT`, `INVARIANT`, `PROPERTY`, `CONSTRAINT` or `VIEW`
that is not defined, a named strategy prints the report of `dive check` in the
same format. It refuses `CONSTANT C <- Missing` and a constant without a value
with exit code 3. `auto` prints
text by default, as `dive check` does, and text selects Core.

## The finite layout

A symbolic strategy needs a finite bound for every state variable. It reads
the bound from a configured invariant: the one `--type-invariant NAME` names,
otherwise `TypeInvariant`, otherwise the first configured invariant that bounds
every variable finitely, such as `TypeOK`. Under `SYMMETRY` the bounds can also
stand beside other conjuncts, as in `Inv == TypeOK /\ Safe`. The checker verifies that every initial
state and every successor fits the layout. A bound never silently drops a
state: a reached step that leaves it is checked over a layout inferred from
Init, described below, or refused by name. A bounded path check also tries
this inference when the configured layout cannot bind every variable.
The check still tests that invariant. An unconfigured name passed to
`--type-invariant` is refused.

A tuple can initialize or update a function on its positions. For example,
`<<0, 1>>` fits `[1..2 -> 0..1]`. The checker uses the integer keys to place
the entries, so the domain `{2, 1}` works too. The same tuple cannot fill
a function on `{1, 3}`. A function on `1..n` with scalar entries can also
supply a component of a tuple. For example, `<<f[2], f[1]>>` swaps the
rows of a two-row matrix.

A bound such as `f \in [{} -> {0}]` admits only the empty function. The
empty tuple and the empty record both represent it. The checker also
verifies assignments to this field when it occupies no state bits. A
different domain can give the refusal `function domain mismatch`.

`--strategy symbolic` also accepts an action that leaves the layout only
from states the search never reaches, as CoffeeCan's
`[can EXCEPT !.black = @ + 1, !.white = @ - 2]` does from `black = 5,
white = 2` while every reachable can holds at most `MaxBeanCount` beans. It
records the states the step leaves from. When it reaches one that its
`CONSTRAINT` admits, it searches again over an inferred layout, so a state
that breaks the invariant is reported as its violation with a trace;
`symbolic-path` does the same without `SYMMETRY`. Where no inferred layout holds the values, as
when a value changes kind, it refuses with `reachable
source emits an assignment outside finite layout`, as it does with
`--order-by-path`, `--single-partition` or `--write-predicate`. With
`--refine-domains` the row of the inferred search has no refinement fields.
`--prove-inductive` and `--verify-predicate` refuse the same way when the
predicate holds such a state. The occupancy and property-proof routes, and a
check whose `SYMMETRY` only permutes the indices of functions and the members
of sets, still refuse such an action with `scalar assignment outside finite
layout`; the compiled strategy infers a layout instead. Where `SYMMETRY`
permutes stored values, the states the step leaves from must be symmetric too,
or the check is refused as `asymmetric assignment outside finite layout`.

When a field of the declared layout has more than 256 alternatives, as `log \in
[Server -> BoundedSeq(Term, 7)]` has for each server, `symbolic` and `compiled`
first search over the layout inferred from Init, described below: reached
states often take few of the values. The invariant that declares the layout is
checked there too. This attempt has a fixed amount of work, so a run repeats,
and half of `--max-memory`; where it does not answer, the declared layout is
used. It is not made with less than 32 MiB of `--max-memory`, for
`--prove-inductive`, which needs every value of the declared layout, or with
`--refine-domains`, `--verify-predicate`, `--write-predicate`,
`--order-by-path` or `--single-partition`.

When it chooses such an invariant, the row's `layout` is `invariant:NAME`; the
invariant is still checked, so a state outside it is its violation or a named
refusal, never a success that drops it. When no invariant gives a finite layout, as with `x \in Nat`, a
variable it does not declare, or no type invariant at all,
`--strategy symbolic`, `symbolic-path` and a property proof infer the layout
from Init and grow it by the values reached states assign (`layout:
"inferred"`). `symbolic` does not do this under `--prove-inductive` or a
predicate file, and `symbolic-path` not under `SYMMETRY`. `--strategy compiled`
infers the layout the same way. With `SYMMETRY`, `symbolic` and `compiled` keep
the inferred layout closed under the permutations and check on each layout that
they preserve the model. A model they do not preserve, such as one whose `Init`
picks a process with `CHOOSE`, is refused by name. `compiled` first grows the layout by the values that any state
the layout can encode assigns, which takes fewer searches. Where such a layout
is refused, as when it is wider than 63 bits, it starts again and grows by the
values reached states assign. The
occupancy strategy does not infer one. A symbolic path also checks again over
an inferred layout when a state leaves the chosen one.
When no invariant declares a finite layout and the inferred one fails too,
the refusal says what the inferred layout could not represent and where the
specification asks for it, for example `IR standard operator TlcToString at line
5, col 17 to line 5, col 27 of module M (no configured invariant declares a
finite layout, so one was inferred from Init)`. A type invariant helps only when
the reason is about the layout, such as a size limit. When a declared layout
fails for a reason of its own, that reason comes first and the one of the
inferred layout follows it: `IR standard operator NaturalsNat (the layout
inferred from Init was refused too: IR standard operator TlcToString at line 5,
col 18 to line 5, col 28 of module M)`. Then a finite declaration alone does
not make the model checkable.
If `Init` has no solution, a complete assignment that a later test rules
out can still supply the layout. The search admits no initial states.
If `Init` offers no complete assignment, give a finite type invariant.
In an ordinary symbolic search or bounded path check, each retry adds
the values emitted by the first layer that left the layout. For example,
if two counters always agree, an update enabled only when they differ
does not widen the layout. Every retry checks the model again from
`Init`. Induction and compiled checks can add values from other sources.

The default profile recognizes an empty Cartesian product or record
set in `Init` when its factors are set literals and one is empty.
For example, `x \in ({1, TRUE} \X {})` assigns no values to `x`, while
`SUBSET ({1, TRUE} \X {})` contains the empty set. Every member expression
must still evaluate.

An inferred slot can start with an integer such as `0` and later hold a
message record. Storing both does not make the values comparable. An
explicit comparison between the integer and a message can still give a
named refusal.

A bound may read variables bounded earlier in the invariant, as in
`n \in 0..N /\ m \in 0..n` or `rcvd \in [Proc -> 0..(sent + failed)]`.
The layout then holds every value the bound gives for any values of those
variables. The type invariant is still checked on every state, so a state
it excludes is reported as its violation. A bound that reads a variable
bounded later, or one not bounded by a constant set of scalars, is refused
by name.
Intervals whose ends depend on the state, such as `0..n`, may appear in
invariants, Init and actions.

By default, membership in a direct set literal can be proved by an exact
match for every possible value of the candidate. For example,
`TRUE \in {1, TRUE}` holds without deciding whether `1 = TRUE`.
The same rule covers tuples of integers, strings and Booleans. Every
element must still be defined. Without a matching element, a comparison
across kinds may be undecided. The nominal TLC profile can refuse these
literals ([D-062](../tlc-differences.md#d-062-values-tla-leaves-unspecified)).

In a default invariant, a local literal containing variables and scalar
constants can also supply a matching element or a factor of an empty
product. For example, with an integer variable `x`, `LET s == {x, TRUE} IN x \in s`
holds, and `{} \X s` is empty. Every factor must still have a value. A factor
after an empty one need not be a set, as in `{} \X x`.
Counting `s \X {0}` can require comparing the elements of `s` and may be refused.

For a local product built from such literals, you can also check
`IsFiniteSet(p)` without knowing the exact size of each factor.
For example, `LET s == {x, TRUE} p == [s -> {x}] \X {x} IN Cardinality(p) = 1`
holds because there is exactly one function from any set to a singleton.
The set of functions on an empty domain also has one member.
A nonempty domain has no function to an empty range.

A model value such as `A_1` has type `A`. It can be compared with `A_2` or
an untyped model value such as `none`. Comparing it with `B_1`, a string
or an integer is refused by name. Membership of a typed model value in a
literal set such as `{A_1, A_2}` checks the elements in order. For example,
`<<A_1>> \in {<<A_1>>, <<1>>}` matches the first tuple. All the elements
must still be defined. A constructed set can hide the kind
of its members, for example when a Cartesian product is empty. Such a test
can be refused even when the answer is false.

For a bounded sequence, `SortSeq(s, Less)` inserts each element into
the sorted prefix. The comparison can read the state or close over a
local value. For example, `SortSeq(<<x, 0, 2>>, LAMBDA a, b : a < b)`
equals `<<0, x, 2>>` for `x` in `0..2`. A strict comparison preserves
the input order of equal elements.

When a set is provably empty, the symbolic strategies can apply
`SetToSeqs` to get `{<<>>}`, the set containing the one ordering
of the empty set, and `BagUnion` to get the empty function `<<>>`. These
operations may be refused if the set can have a member.
The expression producing the set must still be defined.

`SetToBag(S)` is the function `[x \in S |-> 1]` for any finite set `S`, also
one that depends on the state, and `EmptyBag` is the empty function. A
variable can hold bags, as in `net = [n \in Node |-> EmptyBag]`, and a step
can add and remove elements. The other operators of `Bags` are refused by
name.

Supported state values are integers, strings, model values, records and
tuples over them, subsets and functions with a fixed finite domain. A record
can also hold functions and sets, as in `[slots : [0..3 -> V], readers :
[0..3 -> SUBSET R]]`; it is the function on its field names, so it equals
`[f \in {"readers", "slots"} |-> ...]` with the same values. A set filter such as
`{m \in [src : V, voters : SUBSET V] : votes \subseteq m.voters}` retains
the messages containing all votes observed so far. Quantifiers can range
over the same record set. A message set or a sequence can hold records such as
`[src |-> v, votes |-> q]`. When votes change between steps, a sent
message keeps the exact set at the time of sending. A step can store that set
again, as in `held' = [held EXCEPT ![m.from] = m.votes]`. For example,
`msgs \subseteq [src : Voters, votes : SUBSET Voters]` allows any subset
of voters. Each set field can have up to 4,096 choices and the full set
can have up to 16,384 candidate records, or more within the memory budget
([limits](#limits)). For a wide field, the checker can
exclude choices ruled out by the enclosing guard. For example, under
`Cardinality(votes) <= 2`, a group of 13 voters gives at most 92 sets
of votes instead of all 8,192 subsets.
A function over a finite set of
messages can be read as `weights[[src |-> v, votes |-> q]]` even when the
sender and votes depend on the state. An update such as
`[weights EXCEPT ![message] = @ + 1]` changes the entry with that exact
sender and set of votes. Messages in a set can also carry a table
on `1..n` with scalar values, as in `msgs \subseteq [table : [1..2 -> 0..2]]`.
A table on another domain can still give a named refusal.
A sequence is a tuple, and so is a function on `1..n` such as `[i \in 1..3 |->
v]` or a member of `[1..n -> S]`, with `[i \in 1..0 |-> v] = <<>>`; a function
on another domain compared with a tuple is refused as `mixed-type equality`,
unless that domain holds only integers, as `0..2` does: the two are then unequal.
A record and a tuple of different sizes are unequal; of one size, the
comparison is refused as `incomparable finite values` where a check reaches it.
In the default profile, `Append("", v)` is `<<v>>`, `DOMAIN ""` is empty,
and `<<>> \in STRING` is TRUE. In `s \o t` an empty tuple or string can
leave the other sequence unchanged, as in `<<>> \o "a" = "a"`. Reading
individual characters is outside this rule. A state-dependent string
that may be nonempty together with a nonempty tuple can still trigger a
symbolic refusal, even if Core reports a concatenation error. See
[TLC differences](../tlc-differences.md) for the compatibility profile.

A temporary tuple can carry finite sets. For example, `Append(<<x>>, S)[2]`
and `Head(<<S>>)` both select `S` with the current state's members.
When `S` is a Cartesian product, `--compat=tlc` keeps its tuple check
on membership, even for an empty product. Storing such a sequence in
a scalar layout or choosing between a set and a scalar at the same
position can still give a named refusal.

The `SequencesExt` operators `SelectInSeq(s, P)` and `SelectLastInSeq(s, P)`
return the first and last positions where `P` holds. Positions start at 1.
Both return 0 when no element matches. Each search stops on its first
match in the chosen direction, so a later predicate call need not be
defined. The predicate may depend on state or capture a local value.

A function on `1..n` is also a tuple when tested for membership in
a finite set of tuples. For example, `[i \in 1..2 |-> x] \in (S \X S)`
tests whether both components belong to `S`. If a factor is empty in the
current state, the product is empty there. With `--compat=tlc` the checker
can still encounter a comparison error in an earlier factor.
Such a function can also be an element of a set literal, as in
`{[i \in 1..n |-> x]} \subseteq {<<0, 0>>, <<1, 1>>}`, and its values can
themselves be functions on `1..m`, as in
`[i \in 1..2 |-> [j \in 1..2 |-> x]] = <<<<0, 0>>, <<0, 0>>>>`.
Under `SYMMETRY` these forms are still refused by name.
`Append`, `Len`, `Head`, `Tail`, `SubSeq`, `\o`, `SelectSeq` and
`SequencesExt`'s `IsPrefix` and `Contains` work on bounded sequences,
including sequences that change with the state.
`SelectSeq(q, LAMBDA n : n /= k)` reads `k` where the test is defined,
even through an operator parameter. A local `LET` operator can also serve
as the test. A test whose result depends on the state is refused by name.
`Contains(s, x)` checks for an element equal to `x`, stopping at the first
match. It still evaluates both arguments, so `Contains(<<1, 1 \div 0>>, 1)`
cannot pass. `DOMAIN s` of a sequence is `1..Len(s)` in each
state, `DOMAIN r` of a record is its field names, and `DOMAIN f` of a
function is its set of keys. A function such as `[i \in 1..n |-> e]` can
vary in length with the state when each entry is a scalar. The checker
evaluates `e` under the condition that position `i` exists. A changing
domain can have keys of any kind, and gaps. For example,
`[k \in DOMAIN f \ {id} |-> f[k]]` removes key `id` without renumbering
the remaining entries. You can repeat the operation in one step, even
when the counter selecting a key sometimes names an absent entry.
If the domain is `{1, 3}`, the function has no
value at 2 and cannot be used as a sequence. The expression `ToSet(s) == {s[i] : i \in DOMAIN s}` is
read; `DOMAIN` of a value that is not a function is refused by name. A binder
such as `{s[i] : i \in DOMAIN s}` reads its body only for the members its
domain holds. A set map whose elements are sequences, such as
`{Append(q, v) : v \in 1..2}`, holds each sequence once, so `Cardinality`
and `=` count equal sequences from different bindings as one member; an
element that is a Boolean, or a function that is not a sequence, is refused by
name. `IsFiniteSet` is
TRUE for every set the layout holds and for a function, tuple or record, FALSE
for `Nat`, `Int` and `STRING`, and refused by name for a number, string,
Boolean or model value, where TLC stops with an error. For a product, a
powerset, `Seq(S)`, or a set of records or functions it is decided from the
operands: `IsFiniteSet(Nat \X {})` is TRUE and `IsFiniteSet(Nat \X {x})` is
FALSE. `Cardinality` of a powerset, a set of functions, or a product or set of
records with such a part comes from their sizes, as in
`Cardinality(SUBSET (1..x)) = 2^x`. `FoldSet`,
`FoldFunction`, `FoldFunctionOnSet`, `FoldSeq`, `FoldLeft`, `FoldRight` and
`Quantify` are read, and so `SumSet` and `ProductSet`. A set or function is
folded in ascending order; where its members are not integers, only `+`, `*`,
`\cup` or `\cap` applied to the accumulator is folded, and another operator is
refused by name. `IsInjective` is read of a function and of a sequence.
Membership in `Seq(S)` is decided element by element.
The set can be named, also by a `LET` inside a definition.
Other uses of `Seq(S)` are refused by name.

The `TLC` operators `:>` and `@@` support keys that change
between states, such as integers, strings, model values, records or sets.
In `f @@ (i :> v)`, `f` keeps its result at `i` if the key already exists. In `(i :> v) @@ f`, the result at `i` is always `v`.
You can test `DOMAIN` and read results even when some keys are
absent. Equality checks both the keys and their results. To require
a natural number at every present index, use
`f \in [DOMAIN f -> Nat]`. To require specific keys as well, write
a domain such as `f \in [{0,2} -> Nat]`.

A temporary integer function can return a finite set. For example,
`x > 0 => x \in [i \in 1..x |-> {i}][x]` skips the lookup when `x = 0`.
An unguarded read of an absent key is still a partial operation. This
does not extend the scalar storage layout for maps.

For a stored log, an update such as
`f' = f @@ ((Len(f)+1) :> v)` keeps the positions contiguous.
With an inferred layout, the checker can also store a map with gaps or with
other keys, in a variable or in an entry of a function or a record field, as
in `inbox' = [inbox EXCEPT ![p] = (m :> 1) @@ @]`. The domain can first
change several steps after initialization, for example when a counter
enables a write.
Starting with `f = <<>>`, for example, a step
`f' = f @@ (4 :> <<>>)` leaves only key 4 present, and its result is the
empty tuple. A later assignment `f' = (2 :> 7)` removes key 4. A
conditional can replace the whole domain. For example,
`f' = IF reset THEN <<>> ELSE f @@ (i :> v)` removes every key on reset.
An `EXCEPT` clause such as `![i] = @ + 1` only updates an existing key.
If `i` is absent, the result keeps the same domain and the checker skips
that clause's replacement expression.
To save the current sequence `q`, use `f' = (i :> q) @@ f`. Later
changes to `q` leave the saved tuple unchanged. The layout holds at most 256
keys with up to 255 results per key, subject to the usual inference limits. A
result is a scalar, a set, a record or a tuple; a result that is itself a map
with changing keys is refused by name. Under `--compat=tlc`, so is an
equality between an empty function and one with entries whose keys are not
integers, because TLC stops on `<<>> = [a |-> 1]`.

`Print` and `PrintT` evaluate their arguments
silently ([D-066](../tlc-differences.md#d-066-symbolic-checks-print-nothing)).
When an action reaches a failing `Assert`, the checker can report
`assertion-failure` with exit 14 and the validated trace. An assertion
inside an invariant can instead give an invariant evaluation error.
Unconfirmed failures keep their named refusal.

A partial operator (`Head` or `Tail`
of the empty sequence, `SubSeq` outside it, `%` by zero, a missing record
field, a function applied outside its domain) is read where TLC reads it:
under the conjuncts to its left, the enclosing `IF` condition, the premise
of `=>`, the disjuncts to its left and the binding. A quantifier over integers
or Booleans stops at the binding that decides it, in TLC's order. Where its error is
possible there in a state the check reaches, it is refused by name:
`Head(s) = 1 /\ s # <<>>` is refused when an empty `s` is reached, and
`s # <<>> /\ Head(s) = 1` is not. A failure only in unreached states does
not refuse the model; see [reached states](#partial-operators-in-reached-states). A `LET`
value whose definition can fail is read where it is used, as TLC reads it,
so each use's guard counts: in `LET r == CHOOSE x \in S : P(x) IN \/ A
\/ (B /\ s' = r)`, a missing witness refuses only where `B` holds in a
reached state. A value read under more than 1,024 distinct contexts, as in
a chain of `LET` values that each read the one before under its own `IF`,
is refused as `a LET value read under too many contexts`. An operator argument that can fail is read where the body uses it. A disjunction in an action, including
one behind an operator, a `LET` or an argument, has every disjunct read, as
TLC explores each when it computes successors. An argument used as an action
keeps its branches even if a previous conjunct tested its value. This can
increase the generated count ([D-047](../tlc-differences.md#d-047-forced-boolean-formals)). A constant definition without
arguments, such as `C == TRUE \/ TRUE`, is read as one value, as TLC
evaluates it once before the search. A tuple
compared with a function or record that equals it in TLA+, such as
`<<1>> = [i \in {1} |-> 1]`, is refused by name. Tuples of different lengths are
unequal whatever they hold, and in the default profile `"" = <<>>` is TRUE.
A set such as `{<<1, TRUE>>, <<2, 3>>}` has two distinct pairs because
their first components differ. For sets of pairs with integer first
components, second components can be Booleans, strings or integers as long
as pairs sharing a first component agree on the kind of the second.
A membership test also checks the pair being sought. A record field may be a
Boolean, such as `[smoking |-> r \in dealer]`. A record can also hold
functions and sets, as in `[slots : [0..3 -> V], readers : [0..3 ->
SUBSET R]]`; it is the function on its field names, so it equals
`[f \in {"readers", "slots"} |-> ...]` with the same values. `r["name"]` reads a
record's field. Init may choose from
finite sets, from sets of functions, and from sets of records whose fields are
sets of functions, such as `c \in [alive : {TRUE}, req : [P -> {FALSE}]]`: every
record, the product of what each field offers, use bounded `\E` and have several branches; each branch
that a reached state takes must assign every variable. There can be far more initial states than could be
listed: past 100,000 the checker leaves each choice `x \in S` unexpanded.
Alternatives it has to list, such as those of `\E i, j \in S : x = f[i + j]`,
then share a [budget](#limits). `--strategy compiled` lists the initial states,
as many as `--max-memory` has room for. `Next` may use bounded choices, disjunction,
`UNCHANGED` of variables and of tuples and definitions of them at any depth,
such as `UNCHANGED <<x, vars>>`, `IF`, `CASE` around actions or as a value
(without `OTHER`, a reached state with no true guard is refused), labels,
`UNION`, tuple patterns such as `\E <<a, b>> \in S` in any binder,
`RECURSIVE`
operators, whose recursion must end in the states that reach it (compiled
deadlock replay through a recursive action requires Core to follow the
action, as it can for a fixed integer countdown that reaches its assignment
within 64 tests), recursive functions (below), conjuncts that
apply a standard operator the checker reads, such as
`IsPrefix(<<"SYN">>, network[p])`, `EXCEPT` through indices and record
fields with any number of clauses, also an index that depends on the state,
such as `![home].state` (an integer index or field name outside the domain
of a function, record, tuple or sequence leaves it unchanged), reads `f[i]`, `t[i]` and `s[i]` of a function, tuple or
sequence at such an index, and the usual Boolean, set and arithmetic
operators, including unary minus, `\div` and `^`, where a negative exponent and
`0^0` are partial. A Boolean field such as `Dir.Pending` can stand as a
conjunct of an action. A field of a literal record also counts as one test,
even when both arms of a disjunction in the field are true.
This includes a field whose initial values are limited to `{TRUE}` or `{FALSE}`.
An `IF` may choose between a Boolean expression and a Boolean read from
the state, such as `IF Dir.Dirty THEN [Dir EXCEPT !.Dirty = FALSE] ELSE Dir`;
alternatives of different scalar kinds make a value of either kind, but
comparing such a value with a scalar of another kind is refused by name, and
so is an `IF` between a set or function and a scalar.
`Graphs!IsStronglyConnected` checks a finite directed graph with a
`node` set and an `edge` set of ordered pairs. Nodes and edges can depend
on the current state. Each present node must be able to reach every other
present node. An empty graph satisfies this test.
`AreConnectedIn` of `Graphs` and `UndirectedGraphs`, and
`ConnectedComponents` of `UndirectedGraphs`, are read in the same way. The
two end points of a path may depend on the state. `IsStronglyConnected` of
`UndirectedGraphs` needs a node set that is the same in every state. An edge that
is not a pair, or in an undirected graph not a set of one or two nodes, is
refused by name.

A recursive function `f[x \in S] == e` is read where it is applied. `f[a]`
reads the body at `a` only, so a body that has no value at another argument does
no harm, and `a` may depend on the state. An argument outside `S` is an error, as
for any function. The recursion must end in every state that applies `f`;
otherwise the refusal names it: `recursive function f does not end within the
depth limit`. A function defined in a `LET` inside `e` is read at every member
of its own domain, so `f` is refused where that applies `f` without end. As a
conjunct of `Init` or `Next`, `f[a]` is walked like an
operator's body, so each disjunct that holds generates a state, as in TLC. `S`
may be infinite, such as `Nat`: the argument is tested, and `S` is not listed.
Comparing or assigning `f` itself reads the body at every member of `S`, which
is refused by name when `S` is infinite. So is a body that prints, draws at
random or reads `TLCGet` or `JavaTime`.

A finite set can be checked against a powerset without listing all
subsets. For example, `seen \in SUBSET [ext : Seq(Nat)]` checks each
member of `seen` as a record and each entry of its `ext` sequence as a
natural number. Even when `seen` is empty, an error evaluating a set
operand still stops the check.

A quantifier or set builder may range over `SUBSET S` for a finite set of
scalars `S`, even one that depends on the state, as in `\E S \in SUBSET
who_is_on_bank[b]`: it walks every subset of the members `S` can have, each
present where all its members are. The same enumeration supports
union, intersection and difference, for example `(SUBSET S) \ {{}}`
for the nonempty subsets of `S`. `S` can be a powerset itself. A set of more
than 12 possible members (4096 subsets), or of anything but scalars and sets
of them, is refused by name. A filter that tests each member separately, such
as `{E \in SUBSET (SUBSET Nodes) : \A e \in E : Cardinality(e) = 2}`, counts only
the members that pass.
`\div` floors as `dive check` does, for a divisor of either sign; under
`DIVE_COMPAT=tlc`, a module that extends `Naturals` but not `Integers`
divides as TLC's `Naturals` module does. A zero divisor is checked only when
[the operation is reached](#partial-operators-in-reached-states).
`x \in Nat`, `x \in Int`, `f \in [S -> Nat]` and `f \in [S -> Int]` are
decided for integers and untyped model values without enumerating `Nat` or
`Int` (`NULL \in Int` is FALSE, as in TLC), and so are `UNION {S}` of such a set,
nested function sets such as `[S -> [T -> Nat]]` and filters such as
`{n \in Nat : n > 0}`, whose predicate is read only for the values in its
source set. `\E f \in [S -> T]`, `\A`, `CHOOSE` and a set map over the functions
of `[S -> T]` list them one by one, for a `T` whose members are scalars or
sets; `S` and `T` can depend on the state. A filter such as
`{f \in [S -> T] : \A x \in S : Q(x, f[x])}` decides each `f[x]` first, so it
lists only the functions that are left.
The symbolic strategies can compare two function sets with `=` or `#` when
their domains and ranges are finite member sets that are always nonempty. They
compare the domains and ranges directly, without listing the functions.

In `Init`, an equality for an already assigned variable tests its current
value. For example, `r \in [a : 0..1] /\ r = [a |-> 0]` keeps just the
record with `a = 0`. A second
`x' = e` on a branch, or `UNCHANGED` of a variable already assigned, tests
the value assigned, as TLC reads it (`--property-proof` still refuses this for
a projected integer counter). A primed
variable must be assigned before it is read. A primed expression such as
`terminated'` reads every variable in it as primed, so each must be assigned
by a conjunct to its left. A prime over an operator argument or `LET` value
is a prime of the expression it was bound to: with `F(a) == a'`, `F(x + 1)`
is `(x + 1)'`. An operator can assign the variable it is given, as `Lose(q)
== q' = Tail(q)` does in `Lose(msgQ)`, and leave it `UNCHANGED q`. A
definition that names a variable, as `Field == x`, can stand for it: `Field' =
1` assigns `x`, as `Field = 1` does in `Init` and `Later = 1` in an action
with `Later == x'`. The prime of an `@` bound outside it, as in `[f EXCEPT ![1] = F(@)]`, is refused by
name.
A guard over the current state may combine tests, Boolean variables and reads
through fields and indices such as `coordinator.request[i]` with `~`,
`/\`, `=>`, `<=>` and bounded `\A`, also inside a disjunction of any number
of arms. An arm may be an integer comparison (`<`, `=<`, `>`, `>=`) from
`Naturals` or `Integers`, as in `\/ S \subseteq C \/ Cardinality(S) =< 2`.
In a guard `P => Q`, the checker follows each enabled path through `Q`
where `P` holds and a successor variable remains unassigned.
A `\A` or `\E` guard over a finite set, such as
`\A q \in Proc \ {p} : beats(p, q)`, is walked as TLC walks it while a
variable is still unassigned: `\E` gives one successor per element that
holds, and `\A` reads each element's body in turn, so the generated counts
match TLC's.
Both sides of `=` and `#` are values. For example, in an action guard
`LET ok == TRUE \/ (1 \div 0 = 1) IN ok = TRUE` gives one witness
and never evaluates the division. This also applies when an operator
argument supplies the disjunction. A direct use of the same argument
as an action guard still explores each alternative.
A guard defined without parameters counts once when the checker has already
computed its Boolean value at start-up. An unused `LET` definition that
names a variable can prevent that evaluation. For example, a guard
`G == LET d == x IN TRUE \/ TRUE` contributes two witnesses when an action
still has a variable to assign. A guard that passes an operator can still
count once if the operator returns before reading a variable.
An action guard can apply a function defined at the top level, such as
`CanServe[e, c]`. A lookup counts once if the checker computed the whole
function at start-up. Otherwise the checker follows the enabled paths
through the function body with the indices bound. The checker also follows
these paths for an inline function, including one selected from a record
such as `([test |-> [i \in P |-> i = x \/ x = 0]].test)[x]`. Only the
body for the selected index is used. A function stored in a record
can also be selected with `Pick.test[x]`, where `Pick` is defined in a
`LET` or at the top level. A top-level record computed at start-up
supplies one Boolean value for that index.
A configuration entry such as `K <- G` gives the action guard `K` the body
of `G`. While a successor variable remains unassigned, a guard such as
`G == \E i \in 1..2 : TRUE` contributes two witnesses through `K`, even
when a direct use of `G` reads a single Boolean. The same rule applies
when `K[x]` applies a function supplied by the configuration.
After all successor variables are assigned, the rest of the action is one
test, over the current state, the next one or both, such as
`\A q \in P \ {p} : log'[q] = log[q]`. `<<A>>_v`, and `[A]_v` inside another
test, are refused by name. For example, if `x` is the only variable,
`x' = ~x /\ (x \/ TRUE)` generates one successor even when both arms
hold. A test of the next state that can hold in several ways, such as
`x' > 0 \/ y > 0`, must stand after the last assignment; earlier it is refused
by name. Moving the disjunction `x \/ TRUE` before the assignment generates two
successors when `x` is true.
The transition form used for SMT keeps these alternatives separate.

An action can state its next function by a set and the keys that keep their
values, as `log' \in [Server -> BoundedSeq(Term, 7)] /\ IsPrefix(log[i], log'[i])
/\ \A j \in Server \ {i} : log'[j] = log[j]` does. The `\A` then gives the values
at its keys, and only those at the other keys are listed, with the counts of the
full list. The `\A` may also stand before the last assignment. Its keys and values
must not read the next state, and a conjunct before it may read `log'` only as
`log'[k]` at a key the `\A` leaves free. With another read of `log'`
there, such as `log' # log`, every function of the set is listed.

In `Init`, a direct replacement can supply several witnesses, but a
lookup such as `K[1]` tests the selected value once.
A function may be applied to an index that depends on the state, such as
`load[boat]` or `who_is_on_bank[bank_of_boat]`. An index value outside the
function's domain is a partial operator. It stops the check with `index outside
finite function domain` only where TLC would apply the function there, so
`IF x < 2 THEN f[x] = 0 ELSE TRUE` over `f \in [0..1 -> 0..1]` is read.
If a `CHOOSE` used as an `EXCEPT` index has no witness, the check stops
when it reaches a state that evaluates the update there. An update that is
never evaluated in such a state can still be checked.
An operator may be passed to an operator parameter, as in `Twice(P(_), v) ==
P(P(v))` called with `Inc` or `LAMBDA n : n + 1`, and passed on to another
operator. Each application calls the definition passed. A `LET` operator or
`LAMBDA` reads the names of the expression it is written in, its bound
variables, `LET` values and `@`, as they stand there, wherever it is
applied. Under `--compat=tlc`, a closure that reads `@` from another
update is refused as `@ in a LET operator or LAMBDA applied under another
EXCEPT update`. The integer comparisons `<`, `>`, `<=` and `>=` can also be
passed as arguments, for example in `Ordered(<, Keys)`. Other standard or built-in
operators passed to user definitions are refused as `operator argument`.

A constant set may have sets as members, such as `Edges == {{"a", "b"},
{"b", "c"}}` or `{S \ {i} : i \in S}`, from the model or a configured value.
A bound element `r` of such a set is a set (`i \in r`, `r \subseteq S`,
`r \cup T`, `Cardinality(r)`), and `{m, n} \in Edges` tests a set against the
family. A state variable declared with `x \in Edges` can be read the
same way. An assignment such as `x' = y \cup {i}` must give a member
of the declared family wherever it is enabled. A variable may hold a set of
strings in one state and a set of sets in another. When comparing it with
a fixed set, different cardinalities establish inequality. Comparing a
string with a set at equal cardinalities is refused as `incomparable finite
values`. A new family can have members that
depend on the state, as in `{{x}}` or `{<<s, s \ {x}>> : s \in board}`. Such a
member can be up to 4,096 different sets; one that can be more is refused as
`set-valued element exceeds 4096 alternatives`. A step can choose from a map
of such sets, as in `board' \in {(board \ {s}) \cup {Moved(s)} : s \in board}`,
whatever the number of sets. With `SYMMETRY` a member that depends on the
state is refused as `set-valued element with state-dependent members`.

An inferred field can start with an untyped model value and later hold
members of a finite family of sets. A binder such as `\E i \in temp[p]`
requires a set whenever that binder runs. The model value remains distinct
from the empty set.

`INIT` and `NEXT`, or a `SPECIFICATION` of the form `Init /\ [][Next]_vars`
covering every variable, are accepted. A Toolbox configuration can name this
formula through one or more definitions such as `ModelSpec == Spec`.
If the specification has several
initial predicates, an initial state must satisfy all of them. For example,
`x \in 0..3 /\ x > 1 /\ [][Next]_x` starts at 2 and 3.
The predicates can stand anywhere in the conjunction, as in
`PrintT(N) /\ Spec` with `Spec == Init /\ [][Next]_vars`.
A `CONSTRAINT` limits which states are
expanded; invariants are still checked on every emitted state, so an excluded
state can end a counterexample. The search can find tuple and record bounds
under `SYMMETRY` in a configured invariant such as `TypeOK` even when
`--type-invariant` is omitted. `SYMMETRY` with up to 720
permutations is supported: all orders of six model values, or of four and of
three others. The report counts symmetry classes. For this search,
`Init`, the constraint, the invariants, the action properties and the
actions must be symmetric on every state whose fields hold real values.
What an action assigns counts only in the states where it is enabled.
An asymmetric one is refused as
`asymmetric Init, constraint or invariant`, `asymmetric property` or
`asymmetric action witnesses`. With a temporal property the
checks ignore `SYMMETRY` and report the counts without it
([D-005](../tlc-differences.md#d-005-symmetry-with-liveness-uses-the-full-state-space)).
TLC's warning about a set too small to permute is printed, and the check goes on.

For a single safety search with four to six interchangeable indices and
one or two bits per index, `symbolic` can keep just one state per class.
It sorts the indexed fields after each step. A finding is checked again
with the original labels to reconstruct a shortest trace. The
`reachable_bdd_nodes` field measures the diagram actually searched.
Wider layouts, permutations of stored values, retained searches and
predicate output still use labeled states.

## Search the reachable states

```sh
dive check Receipts.tla --strategy symbolic --workers 4 --output json
```

`--workers N` uses up to N threads for each bit-level forward image.
Choose 1 through 8 (default 1). With several threads the computed cache
may grow to four times the size it has with one, so a large model holds
more memory. Whole-value searches, direct induction, predicate verification
and property proofs run on one worker. When you ask for several, those
checks report `"workers_used": 1`. A bit-level search can choose a different
width for each image and omits the field.

A completed search reports exact `distinct` and `generated` counts and the
breadth-first `depth`, as Core does. `generated` counts every initial state
and every enabled action witness, including duplicates and self-loops. Counts
above 2^53 are exact JSON integers. If `Init` has no solutions, the
search succeeds with zero generated states, distinct states and depth.
If `Init` has solutions but the constraint excludes all of them, the
search counts the generated initial states and reports depth one.

In `Init`, each true arm of a constant disjunction or witness of a bounded
constant existential contributes a choice while any variable remains
unassigned. For example, if `x` is the only variable, `(TRUE \/ TRUE) /\ x = 0`
generates the initial state twice. Moving the disjunction after `x = 0`
generates it once. This also applies when a configuration replacement
supplies the disjunction. An indexed replacement such as `K[0]` tests a
single function value in `Init`. An implication contributes one witness
without reading its conclusion when its premise is false. When its premise
holds, the conclusion can bind a variable or generate several witnesses.

A failing invariant or a deadlock gives a shortest counterexample, validated
by replay, with `verdict: "invariant-violation"` or `"deadlock"`, the `depth`
(the number of states in the counterexample) and the `ending`. The search checks every state of a breadth-first layer
before expanding it, so it reports the shortest depth at which any violation
exists; Core's depth at a stop is the deepest level admitted before it, which
can be larger. That can be a different genuine violation from the one Core finds
first: another state, another invariant, or a deadlock instead of an
invariant, possibly at a smaller depth. See
[symbolic evidence and TLC](../tlc-differences.md#d-030-finite-symbolic-safety-evidence). A violation row has no explicit-search
prefix counts. `--trace FILE` writes the validated trace to a file instead of
the row; `dive validate-trace` reads it.

A symbolic trace can name the action that takes one state to the next.
Look at `action` on the destination state. For a step of `Move(2)`,
`name` is `Move` and `location` gives the call with its arguments and
source location, as in Core. For split actions with encodable bindings,
the symbolic checker also lists them by name in `parameters`.

The checker tests the split actions on each concrete pair of states and
uses the first pure action it finds to be true. Several actions can
describe the same step. The initial state has no incoming action. A step
without an identifiable pure action can also lack a label, for example
when a temporal trace stutters. Independent validation checks the behavior
against the specification. The location and parameter display are
informational.

If a bit-level search stops or refuses after it starts expanding
layers, with or without `--refine-domains`, the terminal row includes
`progress`. A stopped compiled search includes it too, without `nodes`. The sample gives the
one-based `depth`, the number of `admitted_states` reached through
that layer and the number of decision `nodes` held. It counts state
assignments after the constraint. Under `SYMMETRY`, `unit` says what the
number counts: `classes`, as the final `distinct` does, for a reduced or
compiled search, and `states` otherwise, which can exceed the final
`distinct`. The first expansion supplies a sample. The supervisor requests another each second.
A refusal updates the sample through the last layer ready to expand.
A stop can leave an earlier sample. Retrying a layout or starting another
revision clears the sample. These numbers describe a partial search.
They do not establish a result.

During a long symbolic check the command prints elapsed time to standard
error every 30 seconds. It includes resident memory in bytes where the
system reports it. A bit-level forward search adds its latest sampled
depth, admitted states and decision nodes, and a compiled search its depth
and admitted states. A bounded path search shows
path depth and nodes. The progress lines leave standard output available
for results.

### Partial operators in reached states

In a Boolean expression such as `i=0 \/ log[i]`, the right operand
needs a Boolean result only in states where `i` differs from zero.
This also applies to conjunction and implication. The checker can
prove from the layout that no state needs that operand. A disjunction
of actions still counts the transitions of each enabled arm.

An expression can yield a model value such as `Nil` or an integer such
as `0` until a record is available. For example, if
`r == IF x=0 THEN Nil ELSE [id |-> x]`, the checker can verify
`x=0 \/ [r EXCEPT !.id = @ + 1].id = x+1`.
An update attempted on the initial placeholder instead gives
`EXCEPT through a nonfunction`.

Symbolic and bounded path searches record the states where a partial
operator would fail, such as a `CHOOSE` with no witness or `%` by zero.
The search checks these failures only where an execution reaches the
operator. It still reads the invariants of a successor excluded by a
`CONSTRAINT`. An unreachable failure leaves the answer unchanged.
The same holds for a branch of `Next` that leaves a variable without a value:
the check is refused with `incomplete state assignment` when a reached state
takes that branch, and no sooner.
`compiled` reads the conjuncts of an invariant from left to right on each
state, as TLC does. In `/\ s # <<>> /\ Head(s) = 1`, an empty `s` violates
the invariant; with the conjuncts the other way round it is an error.
For example, when a state constraint excludes `x = 2`, an assignment can
use `IF x # 2 THEN y ELSE y /\ ready` without reading the integer `y` as a
Boolean on that excluded row.

For equalities and membership tests between different scalar kinds
(integer, Boolean and string), a check stops only where the operands are
compared. For example, `x = 0 \/ x \in {"s"}` can reach an error when
an integer `x` changes from 0 to 1. An empty set has no elements to
compare. A set containing several kinds of elements can still be refused.

For an invariant that takes the cardinality of a set written with two terms,
the default profile can confirm an error such as
`Cardinality({TRUE, 1}) = 2`. This also works for pairs with integer
first fields. In `Cardinality({<<x, TRUE>>, <<1, 3>>}) = 2`, only `x = 1`
requires comparing the incompatible second fields. A record and a tuple
with different domain sizes are always distinct. For example,
`Cardinality({[a |-> 1, b |-> 2], <<1>>})` is two. Both terms still
have to be defined. Reversing their order does not change the count
([D-009](../tlc-differences.md#d-009-comparisons-that-tlc-refuses-although-tla-answers-them)). The TLC profile
can refuse these mixed sets.

For a pure search, Core checks the original model up to the
failing layer and its outgoing steps. A confirmed failure gives
`evaluation-error` with `error_class`, `tlc_code` and `tlc_exit_status`.
A failure in an initial invariant can have no trace. Every reported trace
is independently replayed, including a successor rejected by a failing
`ACTION_CONSTRAINT`. If Core finds another outcome first, the error class
is unconfirmed or replay fails, the check keeps the operator's named
refusal. `auto` hands such a model to Core.

The confirmation counts against `--time-limit` and `--max-memory` like the
rest of the run. If it reaches one of them, the run ends as `stopped` with
the limit as its reason, and reports no error. A row with a confirmed error
has `witness_strategy: "core"`.

An action constraint is read only on a step that `Next` emits, after the
successor passes the state constraints and the step passes every earlier
action constraint. A division by zero on a step skipped here does not
stop the search. TLC still checks the successor's invariants even when
a constraint excludes it.

An earlier successful step in the same disjunction can precede a failure.
For example, at `x = 3`, `x' = 0 \/ x' = CHOOSE v \in 1..3 : v > x`
emits a successor and then fails to find a witness. The validator can
[reconstruct the earlier checks](traces.md#error-endpoints) and confirm
the error even with a configured invariant.

When a search infers its finite layout from `Init`, it can confirm a
reached error on that layout too. For example, an out-of-bounds sequence
read on a successor can report exit 76 even without a `TypeInvariant`.

For an invariant over a graph written as `[node |-> {x}, edge |-> edges]`,
the default profile can check `AreConnectedIn(a, b, graph)` from the
endpoints alone. Both must belong to the singleton node set. With no
nodes, no endpoints are connected and `IsStronglyConnected` holds.
The edge set may be a literal or an empty product of literals. Its
elements and product factors must still evaluate successfully. These
checks also support undirected `AreConnectedIn`. Larger graphs and the
TLC profile can still return `unsupported`.

In an invariant, `ENABLED <<B>>_h` can hold even if `B` leaves `h'`
unassigned. The default profile lets that step change `h`, regardless of
the finite layout. This works for a variable or a tuple of variables.
A subscript computed from the free variable or a later conjunct that can
constrain it is still refused. Under `--compat=tlc`, a reached free read can
instead report TLC's confirmed evaluation error. If another alternative
may already have supplied a witness and the error cannot be confirmed,
the check refuses by name. See [D-060](../tlc-differences.md#d-060-enabled-of-a-subscripted-action-that-leaves-a-primed-variable-free).

The other exact routes check the states they reason about: a recheck its
reused layers too, `--prove-inductive` its candidate, named induction its
candidate's states and every legal state for the invariants, and
`--property-proof` its closure. `--strategy compiled` checks invariant and
constraint errors on every generated row, even a row a constraint excludes.
It checks action errors only on rows it expands. An error on these rows
undergoes the same layer check and replay. Compiled checks stage a trace
file until the supervisor accepts the result. An unconfirmed error retains
the operator's named refusal. Symmetry and replay fixtures still refuse a possible
failure anywhere in the layout. `auto` uses the diagram search when these
checks are needed.

### Records and sets as whole values

When a model updates whole records or sets at once, the search can give each
possible value of a variable a small code instead of encoding it bit by bit.
The report says `encoding: "whole-values"`. This applies to fresh searches of
`INIT`/`NEXT` safety checks without CFG constants, symmetry, constraints or
operator overrides; the type invariant must be configured and be a conjunct
of Init. If an equality in Init filters the records of this layout, the
checker keeps the whole-values predicate format when it can build that layout.
A plain search can use the bit layout if it holds every assignment and the
whole-values evaluator cannot read part of the model. Examples include
arithmetic on record fields, a tuple pattern in a quantifier and
`UNCHANGED x` for a single variable. A disjunction testing the completed
initial state counts once even if several arms are true.

Within a branch of `Next`, a guard, assignment or bounded quantifier can
read a primed variable after it has been assigned. For example,
`x' = 1 /\ x' # 0 /\ r' = [a |-> x']` writes 1 to both `x` and the field
`r.a`. An earlier `UNCHANGED <<x>>` supplies the current value of `x`.
A read before assignment on its own branch is refused.

### Wide set domains

```sh
dive check Spec.tla --strategy symbolic --type-invariant TypeOK --refine-domains
```

For a set variable whose declared element type has more than 256 members,
`--refine-domains` starts with no member bits and learns the members the
model reaches, restarting with more bits when a new member appears. The final
pass must cover every reachable state before it reports success. The row adds
`refinement_rounds` and `learned_members`.

## Choose the predicates

`--init NAME` and `--next NAME` check other predicates than the configuration
names, without editing it:

```sh
dive check Counter.tla --strategy symbolic-path --path-bound 1 --init IndInv --next Next
```

Each one replaces the configuration's `INIT` or `NEXT`, and the check answers as
it would for a configuration that names them. A `SPECIFICATION` is replaced as a
whole, fairness included, so it takes both options; where it assumes fairness
and there is a `PROPERTY`, the check is `unsupported`. `dive check` without a
strategy takes them too, and `dive validate-trace` needs the same ones to replay
a trace of such a check.

## Leave constants open

`--const-init NAME` checks every assignment that the operator `NAME` admits to
the constants the configuration does not assign, as Apalache's `--cinit` does.

```tla
CONSTANTS N, Values
ConstInit == /\ N \in 1..3
             /\ Values \in SUBSET {"a", "b"}
             /\ Values # {}
```

```sh
dive check Ring.tla --config Ring.cfg --strategy symbolic --const-init ConstInit
```

`NAME` is a conjunction. Each open constant needs a conjunct `C = e`,
`C \in S` or `C \subseteq S`, which may read constants bounded before it; the
other conjuncts filter. An `ASSUME` filters too, and `excluded_by_assume`
counts what it removed. An empty family is never a success.
A family of more than 10,000 assignments, or a `\subseteq` bound over more than
13 elements, is refused before any member is checked.

Each member is checked on its own. If several members fail, the checker
reports the shortest trace it found and the member's values in `constants`.
For a liveness violation, `depth` measures the state graph and the trace
can be shorter or longer. A liveness search can choose any violating fair
cycle, so `shortest` is false if any member has a liveness violation or could
not finish.

A family succeeds only if every member does. On success, `distinct` and
`generated` are sums over the members and `depth` is the largest.
`instances` is the number of members.

This works with `--strategy symbolic` and `auto`, with a search or
`--prove-inductive`. Bounds over `Nat` or `Int`, and values that a
configuration file cannot spell (functions, sequences, records), are refused.

## Counterexample files

`--run-dir DIR` writes each validated counterexample into an absent or empty
directory, under the names Apalache uses:

| File | Contents |
|---|---|
| `violation.tla` | A module that extends the checked one and defines `State0` onwards |
| `MCviolation.out` | TLC's `-tool` output |
| `violation.itf.json` | ITF. Model values are strings |
| `violation.json` | The trace `dive validate-trace --trace` reads |

A second counterexample, as from `--recheck` or `--max-error`, adds
`violation2.*`; the names without a number hold the latest one. Give `--trace` and other outputs
paths distinct from these files and the directory itself. With `--const-init`, only the
reported member writes files. Use the assignment in the row's `constants`
field when replaying its trace. The row lists what was written in
`counterexample_files`. `--strategy auto` does not take `--run-dir`.

## Test a single action

Run `dive test FILE.tla BEFORE ACTION ASSERTION` to check one step.
Each name refers to a zero-argument definition in the module. The command
infers a finite layout from `BEFORE`, tries `ACTION` from every prepared
state and checks `ASSERTION` on every successor, including a step that
leaves all variables unchanged. It never requires the assertion in the
starting state or a second step from a successor.

```sh
dive test docs/user/examples/Counter.tla Init Next StrictBound --output json
```

This test passes because `Next` takes the counter from 0 to 1. The full
invariant check in [the trace guide](traces.md) still reaches 4 and fails.
Use `--config FILE.cfg` for constant assignments and replacements. The
command uses no configuration file by default. In particular, a file
containing `INIT`, `NEXT` or `INVARIANT` is rejected. `--compat=tlc`
selects the TLC profile.

A passing test exits 0. A prepared state with no enabled step yields
`deadlock` (11). A false assertion yields `assertion-violation` (12).
An empty preparation or an unsupported symbolic operation yields
`unsupported` (3). The assertion can be a constant: `TRUE` only asks whether
every prepared state can take a step, and `FALSE` always yields a validated
step or a deadlock. A successful test makes no claim about later steps.

Use `--trace FILE.json` to save a counterexample to a new file.
A deadlock is independently validated at the prepared state. For a false
assertion, dive validates the two-state behavior and independently evaluates
the assertion in its last state. The trace records a behavior because the
assertion may already be false or undefined in the first state. To replay
the step, use `dive validate-trace` with the same `INIT` and `NEXT`
definitions and constant bindings. If the assertion is defined in both
states, `--eval ASSERTION` also shows its values.

## Prove safety by induction

```sh
dive check Model.tla --strategy symbolic --prove-inductive
```

`--prove-inductive` tries the conjunction of the configured invariants as an
inductive invariant: it holds in every initial state and every action
preserves it. On success the row reports `proof: "inductive-safety"` and no
state counts: the model is safe for its configured constants without
enumerating its reachable states. A failed obligation gives
`proof: "inconclusive"` and names it in `failed_obligation`. The row also has a
state or step that shows the failure in `states`, with `failed_predicate` for
the invariant it breaks:

| `obligation` | `states` |
|---|---|
| `initiation` | An initial state that breaks an invariant |
| `consecution` | A state that satisfies the invariants, and its successor that breaks one |
| `deadlock` | A state that satisfies the invariants and has no successor |

`witness_validated: true` says that independent replay confirmed them against
the specification. After `consecution` and `deadlock` the first state may be
unreachable, so it is not a counterexample. Use it to strengthen the
invariants, or run a search for a concrete counterexample. When replay cannot
confirm a state, the row gives the cause in `witness_reason` and no states.

Direct induction admits layouts up to 2,048 state bits, against 512 for a
search, so it can prove models far wider than any search can explore.

### Carry a proof to an edited model

```sh
dive check Model.tla --strategy symbolic --write-predicate reached.json
dive check Edited.tla --config Model.cfg --strategy symbolic --verify-predicate reached.json
```

A completed search can write its reachable set as a portable predicate. A
later check, in another process or another installation, verifies that the
predicate holds initially, is preserved by every action of the current model,
and implies every configured invariant and the deadlock check. A predicate
confers nothing until it is verified: a changed model either proves with it
(`inductive-safety`) or reports `inconclusive`.

## Recheck edits in one session

```sh
dive check Receipts.tla --strategy symbolic --config Receipts.cfg \
  --recheck Receipts.tla Empty.cfg --trace counterexample.json
```

Each `--recheck MODULE CONFIG` is checked after the first, in order, each
bound from its own files. When an edit leaves the layout, initial states,
constraint, symmetry and actions unchanged, the new invariants are checked on
the reachable set already computed and the row says `reused: true`. When only
actions change, unaffected breadth-first layers are reused and
`reused_layer_images` counts them; shortest counterexamples are preserved.
Any other change starts a fresh search. If an edit reaches a partial
operator, Core checks the failing layer against the edited files. A
confirmed error ends the session. The first counterexample keeps the
`--trace` file and later validated traces appear in their own rows.
A refusal or stop also ends the session.

With `Empty.cfg` adding `INVARIANT Empty` to `Receipts.cfg`, the second row
above reports `reused: true` and a two-state counterexample to `Empty`.

## Prove one invariant

```sh
dive check lockserv.tla --strategy symbolic --property-proof Mutex --type-invariant TypeOK
dive check lockserv.tla --strategy symbolic --property-proof Mutex --type-invariant TypeOK \
  --write-predicate mutex.json
dive check edited/lockserv.tla --config lockserv.cfg --strategy symbolic \
  --property-proof Mutex --type-invariant TypeOK --verify-predicate mutex.json
```

`--property-proof NAME` asks whether one configured invariant holds. The
checker first tries the invariant itself as an inductive invariant; if that
fails, it computes a closed predicate over the variables the property depends
on, or finds a concrete counterexample. The row has format
`dive-property-proof-v1` and names the `property`.

A property proof checks the full model even with `SYMMETRY`. The search
for an earlier failure also keeps the original states. If renaming processes
changes the invariant, the proof can expose a violation that TLC skips with
symmetry reduction. Compare with TLC after removing `SYMMETRY`
([D-075](../tlc-differences.md#d-075-property-proofs-check-unreduced-states)).

When a type invariant uses `Nat`, `Int` or `Seq(S)`, the proof can infer a
finite layout from the initial values and updates. A sequence may start at
`<<>>`. If assignments keep leaving the inferred bounds, the refusal names
the variables that still need a wider layout. This can also happen on a
finite model that needs more growth steps than the proof tries.

A counterexample from a property proof is validated against the proved
invariant alone. `dive validate-trace` on its `--trace` file with the full
config can fail, because another invariant breaks earlier in the trace.

Where another invariant or a deadlock could come first, the proof searches the
model as `dive check` does and reports the first failure. If a time or memory
budget stops that search, the row keeps the violation the proof found and
validated, and `core_search_stopped` names the stop; an earlier failure may
exist.

The proved set holds `Init` and every successor of its admitted states,
including successors a `CONSTRAINT` excludes, so it holds every state
`dive check` would check. Each other configured invariant is checked on it:
`implied_invariants` lists those it implies. One it does not imply, or whose
reading refuses (for example a partial operator such as `%` by zero that can
fail on the set), is listed in `unchecked_invariants` with its reason; the
proof is then `inconclusive` and the run ends `unsupported` (exit code 3),
naming the first. The check is conservative: an invariant that holds on every
reachable state but not on the whole proved set is unchecked. Run
`--property-proof` for it, or a search, to decide it.

With deadlock checking on (the default), deadlock is checked too. When every
state of the proved set that satisfies the `CONSTRAINT` enables an action,
`deadlock` is `proved`. Otherwise the proof searches the reachable states: a
reachable deadlock reports `deadlock: "reachable"` with `verdict: "deadlock"`
and a validated trace and exits 11, and a stuck state no behavior reaches
leaves `deadlock` `proved`. When a configured invariant is left unchecked, it
may fail or error before that deadlock, so Core's exact search decides: the row
reports the failure Core finds first, such as `verdict: "invariant-violation"`
or `"evaluation-error"` (with `tlc_exit_status`, TLC's exit status for it, and
exit 13 with `--exit-codes native`). With `CHECK_DEADLOCK FALSE` or `-deadlock`,
`deadlock` is `disabled`.

The same holds when `NAME` itself is violated while another invariant or
deadlock checking is configured: the row reports what Core finds first.

A named proof accepts finite relations such as
`sent \in SUBSET (Clients \X Requests)`, tuple patterns, and Init choices of
finite functions such as `table \in [Node -> SUBSET Key]`. Without
`--type-invariant` and without a `TypeInvariant` operator, or when the one
named gives no finite layout, the checker infers a layout from Init and the
actions and certifies it before use (`layout: "inferred"`).

Passing both `--verify-predicate OLD --write-predicate NEW` repairs a
candidate: if the old predicate still proves, it is reused
(`closure_sweeps: 0`); otherwise a new one is computed on the current model.
Only a successful proof of the property writes the file; it is written
even when another invariant is unchecked.

## Compiled search

```sh
dive check MCKVS.tla --config MCKVSSafetyMedium.cfg --strategy compiled \
  --workers 8 --max-memory 4g --time-limit 30s --output json
```

`--strategy compiled` lowers the finite layout to a packed program and
searches it breadth first over a membership bitset, with `--workers` from 1 to
8 (default 1). It accepts layouts up to 512 bits, in rows of 64, 128 or
512 bits. Up to 32 bits the bitset is
indexed by the state. From 33 to 63 bits, a model with proved index symmetry over two
to six interchangeable lanes indexes it by the orbit; any other keeps the
states it reaches in a hash set, which shares the bitset's half of
`--max-memory` and stops with `compiled state bitset exceeds available memory`
beyond it. A bitset larger than that half also gives way to the hash set,
except one indexed by the orbit. Under `SYMMETRY`, a model value can appear in a scalar field or
inside a set used as a function key. When swapping index lanes cannot
represent the symmetry, the checker verifies each generator and uses
the smallest packed state among all its images as the orbit key. A
counterexample keeps the actual states connected by each step. It needs
complete `Init` and `Next` and supports configured invariants, deadlock,
action and temporal properties, and `CONSTRAINT`, with TLC's meaning: a state that fails a constraint
is generated and has its invariants checked, and is neither counted as distinct
nor expanded. No compiler or toolchain is used.

If an assignment can leave a declared layout, the search first tries to
infer a layout that includes the destination. If this fails, it can still
use the declared layout when no expanded state emits such an assignment.
A reached escape stops the search before it uses the incomplete layer.

Without symmetry, a layout can use zero state bits. For example,
a variable bounded by `x \subseteq {}` can only be the empty set.
The compiled search still checks every assignment, counts repeated
witnesses and checks the initial state for violations and deadlock.

A packed program holds up to 16,384 guarded updates and 1,048,576 decision
nodes. When there are more than 512 action witnesses, the search checks each
distinct guard and update pair once per state and counts every enabled
witness. The 100,000-witness expansion limit still applies.

The row adds `state_bits`, `membership_bits` and `workers_requested`. Its
`compile_seconds` field is zero. A
counterexample is rebuilt by the compiled search when one invariant or
property fails first, or found by an exact Core search for a deadlock or
several failures on one layer; `witness_strategy` says which, and the trace is
validated either way. With a temporal property the compiled search rebuilds
every counterexample, except the initial state shown with an evaluation error.

For a compiled check with `--trace`, dive stages the validated trace beside
the requested file. If a deadline or interrupt stops the check during the
write or sync, dive removes the temporary file and leaves the destination
unchanged. Only an accepted result replaces the destination.

### Temporal properties in the compiled search

When the search has reached every state and found no other violation, the
compiled strategy checks each temporal property on the graph of those states:
the ones that satisfy the `CONSTRAINT`, with the steps between them and a
stuttering step at each. It looks for a cycle that violates the property and
satisfies the specification's `WF`, `SF` and other temporal conjuncts, in the
product of the graph with a tableau of the property. The reported trace takes a shortest
path to that cycle, or to a state no farther away where stuttering forever
violates the property. As in the `symbolic` search, a finite prefix that refutes
one of the properties is reported before any cycle, and a property that no
behavior satisfies is reported before the search.

No step is stored; the steps out of a state are computed again when they are
needed. The tables take 4 bytes for each pair of a state and a tableau node,
28 more for each pair on the current search path, and 1 bit for each pair when
a cycle must keep some condition on every step. Numbering the states takes a
sixteenth of the bitset, or 8 bytes a state above 32 state bits. These tables
share the bitset's half of `--max-memory`, and the check stops with `memory
exhausted` when they do not fit. It stops by name at 2^32 pairs. This part
uses one thread whatever `--workers` says, and `temporal_seconds` is its time.

A state predicate or action of a property is read on every state of the layout
that satisfies the constraint and the invariants. It is read on exactly the
reached states instead when there are at most 131,072 of them and either their
steps need smaller decision diagrams, or it is undefined in another state. A
property that is undefined in a reached state is refused.

## Population counts

```sh
dive check TCommit.tla --config TCommit.cfg --strategy occupancy \
  --type-invariant TCTypeOK --time-limit 30s --max-memory 512m --output json
```

`--strategy occupancy` fits models where a set of interchangeable processes
shares one table of string statuses. It searches population vectors (how many
processes hold each status), weights each by the number of labeled states it
stands for, and reports exact labeled counts. On the transaction commit model
of the TLA+ Examples with three resource managers it reports 34 distinct
states, 94 generated, depth 7 and 13 population vectors (`occupancies`).

Admission needs one total table typed `[Ids -> {"s1", ..., "sk"}]` over a
configured set of model values, at most eight statuses, Init assigning one
status to every process, and actions that update one existentially chosen
process to a literal status. Invariants may quantify over one or two
processes. Up to 8,192 processes are counted; counts also appear as exact
decimal strings (`distinct_decimal`, `generated_decimal`). `--max-orbits N`
bounds the population vectors kept (default 1,000,000).

`--write-predicate` saves a set of status combinations that over-approximates
the reachable ones, and only when that set is inductive; otherwise the row
names the failing obligation in `predicate_not_written` and no file is
written. `--verify-predicate` proves an edited model safe with the file, even
when process names, their number or the order of statuses change.
`--prove-inductive` proves the support directly. Both proof modes check
the quantified actions over statuses without expanding an action per process.
The 8,192-process limit applies to exact search. Core evaluates any `ASSUME`
first; a false one ends the check with `assumption-failure`.

## Finite-induction certificates

```sh
dive check Model.tla --strategy finite-induction --output json --write-predicate cert.json
dive check Model.tla --strategy finite-induction --output json --verify-predicate cert.json
```

`--strategy finite-induction` explores the model with exact values and writes
a certificate of its reachable predicate. A verifying check, in another
process or installation, rechecks Init, every bound action, closure and the
configured invariants against the certificate, including successors that
leave a state constraint. Passing `--verify-predicate IN --write-predicate OUT`
transfers a candidate from another proof and writes a certificate for the
current model.

The configuration names `INIT` and `NEXT`, or a `SPECIFICATION`, of which the
safety part is checked. A false `ASSUME` ends the check with
`assumption-failure`. `SYMMETRY`, `VIEW`, `ACTION_CONSTRAINT` and properties
are refused. A reachable deadlock or invariant violation is found by an exact
Core search and reported with its validated trace and
`witness_strategy: "core"`.

The row has format `dive-finite-induction-report-v1` and reports
`transition_obligations`, `reused_obligations`, `action_inventory` and
`freshly_checked`. A violation whose `--trace` file cannot be written keeps
its verdict, and the row names the error in `trace_error`. A certificate is UTF-8 JSON, optionally with a leading
byte order mark; `-0` reads as the integer 0. UTF-16 and UTF-32 text, `NaN`,
`Infinity` and lone surrogates are refused. Finite induction uses the default profile and refuses the
TLC profile, `--compat=tlc` or `DIVE_COMPAT=tlc`. It also refuses modules whose operators depend on how
values are represented.

## Bounded paths and k-induction

```sh
dive check MCKVS.tla --config MCKVSSafetySmall.cfg --strategy symbolic-path \
  --type-invariant TypeInvariant --path-bound 5 --path-bound 15 --k-induction 2 --output json
```

`--strategy symbolic-path` builds the transition relation once and answers
each `--path-bound N`: can an execution reach length N, and does any state on
a path of length at most N violate an invariant or, unless the configuration
says `CHECK_DEADLOCK FALSE`, deadlock. Each answer is an entry of
`completed_bounds`. The row's `verdict` is `bounded-safe`,
`executions-too-short` (no execution reaches the bound), or
`invariant-violation` or `deadlock` with a validated trace and its
`path_depth`. Only `Next` steps count toward length. When a `CONSTRAINT`
excludes every initial state there is no behavior: after their invariants are
checked, the row is `success` with `distinct: 0`, as TLC reports, and no
induction step is run.

If a timeout, interruption or refusal ends the check after it has
answered a bound, the terminal row keeps those answers in
`completed_bounds`. For example, a bad operation at step four can leave
completed answers for steps one and two. Retrying a larger layout
discards the previous attempt's answers. A partial run never proves
the model or issues a path receipt for the unfinished query.

### Temporal properties within a bound

`symbolic-path` also checks temporal properties, under every temporal conjunct
of the specification: `WF` and `SF`, and others such as `<>[][A]_v` or
`c => WF_v(A)`. At each `--path-bound N`, once no path of
length N or less has a safety violation, it looks for a violating behavior that
stays in the states at most N steps from an initial state.

```sh
dive check Queue.tla --strategy symbolic-path --path-bound 4 --path-bound 12
```

A violation is `verdict: "liveness-violation"`, exit 13, or 12 for a finite
prefix, with a validated trace, as in the exhaustive search. The trace can be
longer than N, since a behavior can visit the same states more than once.
If a step from a state at depth N back to one of these states breaks an action
property, the violation of that property is reported instead.

When a time or memory limit, a refusal or Ctrl-C ends the check while it looks for
that step or for a smaller bound, the violation already found is reported, and
`search_stopped` names what ended the check. A second Ctrl-C ends it at once without
a result.

The check ends at the smallest bound with a violation, so a small bound before a
large one finds a violation near the initial states early. It is reported even if
a deeper state violates an invariant or is a deadlock. The bounds share their
layers. A bound can wait until the layers hold four times its states, so that one
search answers several bounds.

If no bound has a violation, the verdict and exit code are those of the safety
check, and `temporal_bound` gives the depth N that was searched, the properties it
covers and the scope `states-within-bound`. N is the largest bound, or the
`--k-induction` length if that is larger. It means exactly this: no behavior
violates one of the properties if each of its states can be reached in at most
N steps. A behavior that visits any other state is not covered and can still
violate one.

The bound limits the states, not the length of the behavior. In Apalache,
`--length=N` limits the behavior itself, so its loop must close within N steps.
At the same N, `symbolic-path` covers each of those behaviors and also longer
ones over the same states.

Each `completed_bounds` entry has `temporal_violation`: `unsat` if the search
found none, `sat` if it found one, and `unchecked` if the check ended first.
With `--k-induction` larger than the largest bound, the layers up to that length
are searched too. A violation found only there is reported with every bound
`unsat`.
`--k-induction` proves safety only, so `model_proved` stays `false` when the
model has temporal properties. `--simulate`, `--max-error` and `VIEW` are
refused with temporal properties. `SYMMETRY` is not applied when the
configuration has a `PROPERTY`: the search keeps every state, so it finds
violations that TLC can miss
([D-005](../tlc-differences.md#d-005-symmetry-with-liveness-uses-the-full-state-space)).

### Several counterexamples and samples

To see several failures, give one bound and a positive `--max-error`.
For example, if `Owner` names a variable or a pure state operator, run

```sh
dive check Lock.tla --strategy symbolic-path --path-bound 8 --max-error 3 --view Owner
```

This returns up to three failing paths, shortest first. Each path ends
at its first failure. Two paths are distinct if their lengths differ or
if `Owner` differs at any step, even when the paths end in the same state.
Omit `--view` to compare complete states. The option affects only which
counterexamples are shown. It does not merge states during the search.

The JSON field `counterexamples` holds every independently validated trace,
including the first one in `trace`. The verdict and exit status describe
that first failure. The field `counterexample_count` is zero when the
bound has no failure. The search stops at the requested count, so reaching
the limit does not tell you how many other failures exist. An invalid
candidate rejects the entire list.

This mode checks invariants, initial properties and deadlocks. Action
constraints and step properties currently give a named refusal. Choose a
single check without simulation, induction, receipts or trace file options.

To sample one path, add `--simulate` to a single path bound.

```sh
dive check Counter.tla --strategy symbolic-path --path-bound 20 --simulate --seed 42
```

Omit `--seed` to draw one. Reuse the reported signed 64-bit `seed` with the
same build, inputs and options to replay the path. The sampler picks one
initial state and one successor at each step, including revisits. It
randomly prefers one value for each bit and takes the other when the
preferred choice has no solution. States can have unequal probabilities.

As in TLC, the sampler also checks a state that a `CONSTRAINT` or
`ACTION_CONSTRAINT` excludes. It never continues from that state. If
nothing fails there, it picks again from the admitted states. A path can
stop before the bound if no admitted step remains. As elsewhere in
`dive check`, a state whose every successor is excluded is not a deadlock.
If a constraint has no value at a state the path could enter, such as a
division by zero, the sampler refuses the request, even if it picked another
state. A violation it finds in the picked state is still reported.

A run without a violation reports `simulated` and includes its validated
`example_trace` unless you save it with `--example-trace FILE`. A violation
on the chosen path returns a validated counterexample. Both report
`path_depth` and `model_proved: false`. Sampling proves no bound and cannot
be combined with induction or path receipts. If no initial state is admitted
the sampler refuses the request.

To save an execution even when every checked state is safe, use
`--example-trace FILE` with a path bound. For example,

```sh
dive check Counter.tla --strategy symbolic-path --path-bound 5 --example-trace path.json
dive validate-trace Counter.tla --trace path.json
```

The checker follows one execution to the last nonempty layer, so it can
save a shorter path if no execution reaches the bound. If a check finds a
violation, the file contains that counterexample. The row gives the path in
`example_trace_file` for an ordinary execution or `trace_file` for a
counterexample. Each saved trace passes independent validation. If no initial state is admitted and there is no
violation, the row reports `example_available: false` and writes no trace.
Use a separate file for a path receipt. The example does not change the
receipt or the verdict. Choose either `--example-trace` or `--trace`.

A function on exactly `1..n` can grow or shrink like any other sequence.
For example, after `q = [i \in 1..2 |-> i]` in `Init`, a bounded log can use
`q' = Append(q, v)`. When inferring a layout from assignments, the checker
tries a fixed function first. If a step assigns a tuple that cannot fit,
the checker tries a sequence layout for that variable. A domain such as
`{1, 3}` has a gap and does not describe a sequence.

When the path checker infers a layout, it starts with the values `Init`
assigns and grows the layout, one trial at a time, by the values a reachable
step leaves it for. A variable or function cell that holds
sequences is laid out as a length and one field per position, so a sequence
of length L over E elements takes about L times the bits of one element
instead of one alternative per whole sequence. `SubSeq`, `SelectSeq`, `\o` and
`IsPrefix` read a long sequence by position too. A guarded update can copy a
sequence from a lookup that returns a marker such as `Nil` on other branches.
The guard must exclude every non-sequence result on all legal states of
the layout. Each trial can add one to the
longest length; past 32 positions, or when trials run out, the check is
refused by name. `Head`, `Tail`, `s[i]` and other partial operators are
refused only when a reached state takes the bad branch. In an action, the
state is checked first, so its own invariant violation is still reported.

`--k-induction K` adds a step check from any K consecutive states that satisfy
the invariants and, when deadlock is checked, are not deadlocked. When both
the base and the step hold, the verdict is `inductive-safety` with
`model_proved: true`; otherwise `induction-inconclusive`.

A partial operator in an exact path layer, including the final layer,
receives the same [error check as a search](#partial-operators-in-reached-states).
An induction chain can start at any legal state satisfying the invariants,
so a failure there does not establish a reachable error.
When this happens only during induction over an automatically selected
layout such as `TypeOK`, the checker retries all the invariants over a
layout inferred from `Init`. An induction failure keeps its named
refusal with `--type-invariant` or a
configured `TypeInvariant`.

`--write-path-receipt FILE` records the query and its answer.
`--verify-path-receipt FILE` repeats the query on the current files and fails
unless the answer is the same.

With `SYMMETRY` and no `PROPERTY`, declare a finite layout in a configured invariant. The checker
verifies the group on the initial states, predicates and actions before
building layers. Each bound counts labeled states, including each choice of
process name. A counterexample keeps those names for independent replay.
An asymmetric model or a layout that needs inference is refused.

## SMT solving

`--strategy smt` translates the model to SMT-LIB and has a solver decide it.
Integers are unbounded, so no finite layout is needed. dive ships no solver: it
runs `sail runtime execute` with the `sail` found on `PATH`, or the
Z3-compatible binary named by `--solver`.

```sh
dive check Spec.tla --strategy smt --path-bound 10
dive check Spec.tla --strategy smt --prove-inductive --solver /usr/bin/z3
```

An action can pass a local `LET` operator or a `LAMBDA` to another operator.
The passed operator keeps access to the variables where it was defined, even
if another operator forwards it. For example, in
`Step(k) == Apply(LAMBDA v : v + k, x)`, the lambda reads `k` from `Step`.

With `--path-bound N`, every behavior of at most `N` steps is checked against
the invariants, and for deadlock when the configuration asks. The verdict is
`bounded-safe`, `invariant-violation` or `deadlock`. A counterexample is
reported only after the independent trace validator has replayed it.

To look for a particular counterexample, select branches and checks by
step. This example keeps every initial branch, takes branch zero in the
first step and branch one in the second, and checks only the first
invariant at depth two.

```sh
dive check Spec.tla --strategy smt --path-bound 2 \
  --transition-filter '0->.*|1->0|2->1' --invariant-filter '2->state0'
```

Each expression uses `regex-lite` syntax and must match the entire label.
Omit a filter or supply an empty expression to select everything.

- `--transition-filter` matches `step->index`. Step zero selects from
  `Init`. Steps one through the bound select from `Next`. Indices start
  at zero in the lowered relation, counting branches across actions
  before expanding choices. The numbering can differ from Apalache's.
  Selecting no initial branch is a refusal. Excluding every next branch
  ends the search at the preceding depth. Deadlock checks still consider
  every outgoing branch, including its possible evaluation errors.
- `--invariant-filter` matches `step->stateINDEX`. Step zero checks initial
  states. At step `s`, the selected prefixes have taken `s` transitions.
  `INDEX` starts at zero in the reported `invariant_names` list.

A row with `filtered: true` repeats the supplied expressions. The encoded
query reports `initial_branches`, `next_branches` and `last_selected_step`.
`skipped_transitions` counts omitted step and branch pairs, including
initial branches. `skipped_invariants` counts omitted depth and invariant
pairs. These counts cover the constructed query up to the point where
selection ends. They count choices of questions, independently of how
many states are reachable. A filtered `bounded-safe` answer covers only
the selected checks on the selected prefixes. It carries
`model_proved: false` even if all questions were skipped. If replay finds
an earlier invariant failure, the answer is `inconclusive` and no trace
is written. Filters require a bounded SMT search.

The SMT strategy can quantify over the integers and natural numbers in a
predicate, for example `\A i \in Int : \E j \in Nat : j > i`. It can also
check actions such as `\E n \in Nat : n > x /\ x' = n`. Each step can
choose a different integer. Checking for deadlock considers every possible
choice, including values the trace has never visited. A list of bounds
over integers can be written together, as in `\E i, j \in Nat : i + j = x`.
This does not make an infinite set enumerable for other operations.

A quantified formula can exhaust the solver's resources. A solver witness
also needs [independent replay](traces.md#integer-quantifiers). When replay
cannot decide an infinite bound, the result is `inconclusive`. The same
holds for a deadlock of an action such as `x' \in Nat /\ x' < x`, which replay
could confirm only by enumerating `Nat`, and for a counterexample that ends in
a state where a `CONSTRAINT` cannot be evaluated or is not Boolean. TLC stops
with an error at these infinite sets
([D-077](../tlc-differences.md#d-077-smt-decides-formulas-over-infinite-sets)).

With `--prove-inductive`, dive checks that the initial states satisfy the
configured invariants and that no step leaves them. Each variable needs a type
conjunct in an invariant, `x \in S` or `x \subseteq S`, which gives the states
the step starts from. The verdict `inductive` means the invariants hold in every
reachable state. When the configuration checks deadlock, the step also asks
that every state satisfying the invariants has a successor; if one might not,
the verdict is `inconclusive`. `deadlock_checked` in the row says whether this
was asked. When a step fails, the row shows the state or step in `states`, as
for [symbolic induction](#prove-safety-by-induction). It may be unreachable.

The verdict is `inconclusive`, with a `reason` and exit status 3,
when the solver answers `unknown` (each question has a fixed resource limit,
reported as `resource_limit`), when a step from an arbitrary typed state breaks
an invariant, or when some operator could be applied outside its domain or
type or some values that do not compare could be compared. For example,
when `x` is an integer, `x \notin [a : {}]` tests a non-record for membership
in a record set. The check is inconclusive even though the set is empty.
A quantifier over a written set or an interval of integers stops, as in TLC,
at the smallest element that decides it, so `\E z \in {1, 2} : z = 1 \/
1 \div 0 = x` is answered. Over other sets, and over a written set of more than
16 elements when the operator is one such as `\div`, an error at any element
makes the check inconclusive.
A typed model value such as `A_1` compares only with model values of its type
and with untyped ones.
A counterexample
with an integer beyond 64 bits is also `inconclusive`. Constructs without an encoding are refused by name, among them recursive
operators, folds, `ACTION_CONSTRAINT`, `CHOOSE` with more than one witness
over non-integers, and `\o`, `SubSeq` and `SelectSeq`.

## Choose a strategy automatically

```sh
dive check Model.tla --strategy auto --workers 8 --output json
```

Pass `--output json` to let `auto` choose a finite strategy. Without it, or
with `--output human`, `auto` runs Core and prints the text report of
`dive check`.

`--strategy auto` binds the model and picks occupancy when the processes of a
status table are interchangeable, compiled for an eligible packed layout of
22 to 32 state bits, and otherwise the symbolic search. The search can use
whole values when the bit layout refuses the model. The row's `strategy`
field names the choice. `--workers` sets the worker count for compiled
search or Core. If `auto` picks symbolic or occupancy, the search uses one
worker and reports `"workers_used": 1` when you asked for several.

When no finite strategy admits the model, or the one it picked then refuses
it, outgrows its decision-diagram node budget or finds a counterexample that
independent replay cannot decide, `auto` prints
`dive: auto selected Core (REASON)` on standard error and runs ordinary
`dive check` with the same arguments, store and output format, so the result
is Core's report and exit code, the same as plain `dive check`. That includes
its counterexample and whether independent validation accepts it
([reports](reports-and-errors.md)).
Core gets what is left of `--time-limit` after the finite attempt, under the
same `--max-memory`. A time limit, a memory limit on the whole process or an
interrupt ends the check without running Core, and so does a counterexample
of the finite strategy that independent validation rejects. `auto`
checks one configuration exhaustively. `--type-invariant NAME` selects the
finite layout; Core checks every configured invariant and does not read it.
`auto` refuses, by name, the options only another strategy reads, such as
`--trace`, `--recheck`, predicates, `--refine-domains`, `--max-orbits` and
`--path-bound`. Options owned by Core, such as `--store`, `--seed`, text
output and the TLC profile (`--compat=tlc` or `DIVE_COMPAT=tlc`), route
directly to Core. That route prints `dive: auto selected Core` and uses the
ordinary Core report.

Every strategy takes `--library-path`, `--module-path` and `-deadlock` as
`dive check` does. Only property-proof rows say that deadlock was unchecked;
other proof rows do not record `-deadlock`. Other `dive check` options, such as `--seed`,
`--max-states` and `--store`, are rejected by the named strategies: they
search deterministically and have no state limit.

## Named induction and source obligations

A named induction check proves that a candidate inductive invariant, a source
operator, holds initially, is preserved by every action, and implies one
property, over a finite layout given as another source operator.

```sh
dive check ProofTrial.tla --strategy symbolic --prove-inductive \
    --type-invariant Layout --candidate IndAuto --property Safety
```

The [MongoDB proof recipe](../developer/symbolic-preview.md#check-the-mongodb-proof-with-dive)
prepares this example from the published I3DP model.

Name three state predicates without parameters. The checker uses the
configured initial states and actions. The selected property need not
appear in the configuration. A proof returns `inductive-safety` with
`property_proved: true` for that property alone.

When a proof fails, `induction-inconclusive` (exit 3) identifies the
failed predicate and the obligation. An initial state can fail the
candidate (`initiation`) or the property itself (`initial-safety`).
A candidate state that violates the property fails `implication`.
For `consecution` the row includes both states and the action that
leaves the candidate or breaks the property. The action index counts
from one in the top-level disjunction of `Next`.

The checker sets `witness_validated` after replaying the premise against
the concrete specification. A candidate state can be unreachable, so
these states describe a failed proof. Use a reachability check to look
for an execution from `Init`. Named induction refuses `--trace`.

For a reusable obligation cache, call
`dive_api::symbolic::source_obligations` from Rust:

```rust,ignore
use dive_api::symbolic::{self, ObligationRequest, Revision};

let mut request = ObligationRequest::new(Revision::new("ProofTrial.tla", "ProofTrial.cfg"));
request.layout = Some("Layout".to_owned());
request.candidate = Some("IndAuto".to_owned());
request.property = Some("Safety".to_owned());
request.obligation_cache = Some("obligations".into());
let report = symbolic::source_obligations(&request);
```

The report has format `dive-source-obligations-v1` and `result: "proved"` or
`"inconclusive"`. With an obligation cache and a [proof key](#proof-key), a
later check reuses the obligations of actions whose bound premises did not
change. Sail runs the same check as
`sail runtime symbolic-check --strategy source-obligations`.

## Proof key

Some checks can skip work they have already proved: property proofs reuse
action obligations (`reused_obligations`), finite induction reuses Init and
closure, whole-value predicates reuse closure (`authorized_closure`), and
source obligations reuse their cache. They do this only for artifacts signed
with a local key. Create one, outside the source tree and any directory you
share predicates through:

```sh
(umask 077 && set -C && head -c 32 /dev/urandom > "$HOME/.dive-proof-key")
export DIVE_SYMBOLIC_PROOF_KEY="$HOME/.dive-proof-key"
```

The key file must be a regular file, not a symbolic link, owned by you, with
mode 0600 or 0400, holding exactly 32 bytes. Anything else is ignored and the
check runs without a key, with the same result. Without a key nothing is
signed and every obligation is checked again. Anyone with the key can attest
an obligation, so give it only to trusted checking processes.

A signature binds the bound model, the finite encoding and the dive release
that made it. After an upgrade, older signatures no longer match and the next
check proves every obligation again. Predicates written by an earlier release
still verify; they are just not trusted to skip work.

## Reports

Every row is one JSON object. Strategy reports include the format and
module and configuration paths where defined by the strategy. A refusal, error or stop is a row with `verdict` and
`reason`.

| Field | Meaning |
| --- | --- |
| `verdict` | `success`, `invariant-violation`, `deadlock`, `liveness-violation`, `assumption-failure`, `evaluation-error`, `unsupported`, `error`, `stopped`; path rows also `bounded-safe`, `executions-too-short`, `inductive-safety`, `induction-inconclusive` |
| `proof` | `inductive-safety` or `inconclusive` on induction, predicate and property-proof rows |
| `failed_obligation` | The obligation an inconclusive proof could not discharge |
| `implied_invariants`, `unchecked_invariants` | On property-proof rows, the other configured invariants the proved set implies, and each it does not with its `reason` |
| `deadlock` | On property-proof rows: `proved` when no reachable state inside `CONSTRAINT` is stuck, `reachable` with the trace to one that is, `disabled` under `CHECK_DEADLOCK FALSE` or `-deadlock` |
| `distinct`, `generated` | Exact counts of a completed search |
| `depth` | Depth of a completed search or validated counterexample |
| `invariants` | The configured invariants a search checked |
| `not_applied` | Lists unused options. The checker ignores `ALIAS` to show the original states and `VIEW` to keep all states distinct ([D-067](../tlc-differences.md#d-067-symbolic-checks-do-not-apply-view)). Property proofs also list `SYMMETRY` when they keep every labeling ([D-075](../tlc-differences.md#d-075-property-proofs-check-unreduced-states)), and so do `symbolic-path` when it checks a `PROPERTY` and the other strategies when they check a temporal property ([D-005](../tlc-differences.md#d-005-symmetry-with-liveness-uses-the-full-state-space)). |
| `ending`, `trace` or `trace_file`, `trace_validated` | The counterexample, always validated |
| `witness_strategy` | `core` when Core or its evaluator found the answer or error in the row, and not the strategy that ran: an evaluation error it confirmed, the first of several failures, or an assumption or initial state without a value. `compiled` when the compiled search found the counterexample. Absent when any other strategy answered by itself. Text output prints it as `Found by` |
| `strategy` | The route that ran. `auto` reports its selected finite strategy |
| `reused`, `reused_layer_images` | Reuse across `--recheck` revisions |
| `reused_obligations`, `transition_obligations` | Obligations reused under the proof key, and checked in all |
| `model_proved` | `true` only when a path row proved safety by k-induction and the model has no temporal property |
| `temporal_bound` | On path rows: no behavior whose states are all reachable within `path_bound` steps violates the listed temporal `properties` |

`inductive-safety` means the requested safety obligations hold for the
configured constants, established without enumerating the reachable states.
See [how symbolic results differ from TLC](../tlc-differences.md#d-049-inductive-safety-proofs).

### Assumptions

In a model with a behavior, `symbolic`, `symbolic-path` and `compiled`
can confirm a failed `ASSUME` using Core before reporting a refusal. They
check the assumptions of the current revision in order. The first failure
ends that revision with `assumption-failure` and no state trace.
The `error_class` is `TLC_ASSUMPTION_FALSE` for a false premise or
`TLC_ASSUMPTION_EVALUATION_ERROR` if evaluation failed. A refused
operation, resource limit or model with side effects retains the refusal.
A false premise must be false in both evaluators. For example, a set with
mixed element types may fail a comparison in TLC, so a symbolic refusal
there is kept.

### Models without a behavior

A configuration that names no `INIT`, `NEXT`, `SPECIFICATION`, invariant or
property asks only for the `ASSUME`s. `symbolic`, `symbolic-path`, `compiled` and `auto`
evaluate them as `dive check` does and report `success` with zero states, or
`assumption-failure`, with `witness_strategy: "core"`. What the assumptions print is in the row's `output`.
To replay the evaluation in Core, pass the reported `seed` to `dive check` with
`--seed` and, if present, `java_time` with `--java-time`.

### Exit codes

The strategies exit with Core's code for the same outcome, under the same
`--exit-codes native|tlc` convention (default `tlc`); see
[exit codes](reports-and-errors.md#exit-codes). A validated invariant
violation exits 12 (10 with `--exit-codes native`) and a deadlock 11. A failed
assumption exits 10 (12 native). A path check
that ends `bounded-safe` or `executions-too-short` exits 0: the latter means
every execution ends before the bound, so every state was checked. A refusal
or an inconclusive proof, `induction-inconclusive` among them, exits 3, an
internal error 4, and a time or
memory budget that runs out, or an interrupt, 5. An invalid combination of
options exits 2. A module SANY rejects exits 150. An undefined name in the
first configuration, such as a missing `INVARIANT`, exits 151. Both print
Core's report and exit 1 under `--exit-codes native`. When
a `--recheck` session reports several counterexamples, the first decides the
code. A refused, inconclusive or stopped check proves nothing about the model.

## Budgets

`--time-limit DURATION` bounds the whole invocation, including binding,
every `--recheck` revision and counterexample validation. `--max-memory SIZE`
bounds the check's growth in resident memory and must be at least 1 MiB.
The decision diagrams or packed bitset get half of that budget. `none`
removes either limit. Without `--max-memory`, or with `auto`, every strategy
and library call takes half of physical memory, or of the control group's
limit where that is lower. A check that runs out ends with
`verdict: "stopped"` and exit 5, and carries no counts. A compiled check that
finds a violation whose counterexample is longer than its [limit](#limits) also
ends this way. Its `reason` and `unconfirmed_violation` name what is violated,
and `depth` is the number of states the counterexample has at least. No trace
is shown and nothing was replayed. `SIGINT`, `SIGTERM`
and `SIGHUP` stop a check the same way, with reason `interrupted`.

The memory check measures growth across the whole process. On Linux it
counts resident and swapped pages. On macOS it counts resident pages.
Other systems still apply the engine's allocation limits. If you run several
checks in one process, their memory use can count against each other.

When you interrupt a check or it reaches a limit, the supervisor signals
the worker and allows up to 50 ms for cleanup. A worker blocked in a system
call can outlive the check. Any later rows are discarded. A limit or an
interrupt that comes after the last row changes nothing: the check ends with
the exit code of that row.

For a single safety check, `--strategy symbolic` keeps the search layers
needed to reconstruct a counterexample while the decision diagrams fit a
threshold within this budget. A larger memory allowance can keep more
layers. If the check discards them and later finds a violation, it repeats
the search up to that depth to rebuild the trace.

## Limits

| Limit | Value |
| --- | --- |
| Search and predicate layouts | 512 state bits |
| Direct induction (`--prove-inductive`) | 2,048 state bits |
| Allocated layout | 16,384 fields |
| Explicit expansion of `Next` | 100,000 action witnesses |
| Explicit enumeration by a quantifier | 100,000 bindings; more share the budget below |
| Integer intervals enumerated as sets | 16,384 members |
| Enumerated record, tuple or sequence values | 16,384 alternatives each; larger ones share the budget below |
| Set-domain refinement | 512 learned members across all refined fields |
| Inferred layout growth | 256 alternatives per field; more share the budget below |
| Inferred sequence length | 32 elements for paths, 16 for searches and property proofs |
| Inferred layout trials | 8 for property proofs, 256 for inferred search (compiled can start a second series), and the longest path or induction bound plus 2 (minimum 8, maximum 16,384) for paths |
| Finite induction API | 100,000 distinct candidate states, 100,000 distinct boundary states and 5,000,000 generated states including initial states |
| Compiled layouts | 512 state bits, or 63 when `SYMMETRY` sorts the fields of its members |
| Compiled programs | 1,048,576 decision nodes, 16,384 guarded updates |
| Compiled temporal checks | 2^32 pairs of a state and a tableau node, 1,048,576 decision nodes per property |
| Counterexample of a compiled check | the states that fit in half of `--max-memory`, at about 2 KiB each and 1 KiB more per field of the layout; at most 1,000,000 for a temporal property |
| Symmetry | 720 permutations per group |
| Occupancy | 8 statuses, 8,192 processes, `--max-orbits` default 1,000,000 |
| Portable predicate files | 100,000 nodes and 16 MiB |
| `SUBSET` binders | 12 possible members |
| Property proofs | 12 members per `SUBSET` choice |
| `Init` functions in property proofs | 65,536 functions per choice, up to 16 domain elements or 1,024 for a codomain of size 0 or 1 |
| Initial states | no fixed number; more than 100,000 `Init` alternatives that have to be listed share the budget below, and `compiled` lists the states in an eighth of `--max-memory` |

Record, tuple and sequence values with more than 16,384 alternatives share a
budget of 33,554,432 units per check: one for each combination of components
the checker tries, one for each component it keeps, and one for each alternative
read when a value is compared, chosen or taken apart. Any one value may take
512 MiB, or half of `--max-memory` if that is less, estimated from the
components at every level of its alternatives. This applies whatever the number
of alternatives. An inferred field with more than 256 alternatives takes 32,768
units for each of them from the same budget, every time it grows. A quantifier
with more than 100,000 bindings takes 32 units for each of them, every time it is
evaluated, and so does each alternative of `Init` past the first 100,000 that
have to be listed. The budget counts work and
not time, so a slower machine refuses the same models. `--strategy auto` leaves
a model that needs the budget to Core.

Time and memory depend on the size of intermediate decision diagrams, not on
the number of states.

## What is refused by name

These end with `verdict: "unsupported"`, exit 3, and a reason naming the
feature:

- temporal properties outside an exhaustive `symbolic` check of one revision
  a `compiled` check or a `symbolic-path` check, all without `VIEW`, `VIEW` under `--compat=tlc`, in proofs and path
  queries a `VIEW` that is more than state variables and literals in tuples and
  records after applying configuration redirects and value assignments,
  `ACTION_CONSTRAINT` outside an exhaustive `symbolic` check of one
  revision, a `compiled` check or a `symbolic-path` check, all without symmetry, action properties
  outside those checks, a `PROPERTY` that is a state predicate without `[]`,
  and expressions outside the supported fragment;
- a behavior with no initial predicate. Configurations asking only for
  assumptions are covered under [Models without a behavior](#models-without-a-behavior);
- stateful operators that depend on the order in which individual states
  are checked. The refusal names the operation, such as `TLCSet` writing
  a register, `TLCGet` reading one or a live counter, or `RandomElement`
  drawing from a state's random stream. A computed `TLCGet` key also
  requires a stateful check. File and process operations, access to
  checker internals, and side effects in a lazy function, filter or
  binding are refused even if only a counterexample would reach them;
- configuration substitutions other than `CONSTANT C <- D` for a pure,
  constant-level, zero-arity definition `D` of a module that is not
  instantiated. `C` gets the value `dive check` gives it in the same
  profile, so a `CHOOSE` takes that profile's value order. A
  `D` with an intermediate result beyond 32 bits is refused under
  `DIVE_COMPAT=tlc`, where `dive check` reports TLC's overflow.
  With `C <- D` as the only binding, SMT can keep the computed value of
  closed integer powers, concatenated tuples and integer recursion such as
  `Sum(3)`. This requires that any comparisons in the expression are on
  integers. More general expressions still need direct SMT support.
  Operator substitutions (`Op <- Other`) and module-scoped bindings
  (`Op <- [M] Other`) are read as `dive check` reads them, including
  `H <- B` beside `B <- [M] E`. A constant operator can be replaced by one
  that reads or assigns variables, when each application already has an
  argument of that level, as `Op(d, x, x')` has for an action, and the
  run reads no `ENABLED`, `WF`, `SF` or `\cdot` and passes the operator to
  an instance only. A value assigned to a definition from an
  instance, such as `D = [M] 3`, replaces its body including its reads of
  substituted variables. A substitution whose target is otherwise
  configured, such as by `B = [M] 7`, and operator constants with parameters
  (`Op(a) = v`) are refused;
- any enumeration of `Int` or `Nat`;
- a state value outside the declared layout, an unbounded set in Init, and an
  Init choice whose duplicates TLC's enumeration would count differently, and
  a `CASE` action without `OTHER` whose conditions can all be false.
  `x \in [S -> T]` in Init is accepted for a constant `S`, one initial state
  per function. `T` can be a set of scalars, records, functions or subsets, as
  in `[S -> [a : A, f : [K -> V], s : SUBSET K]]`. The choice stays symbolic, so
  the set can have far more members than could be listed; `--strategy compiled`
  lists its initial states and stops when they do not fit its share of
  `--max-memory`. A `T` of
  another kind is refused (`Init choice over a function set with a non-atomic
  codomain`), as is, in an action,
  `x' \in [S -> T]` with a `T` that is not a set of scalars;
- a `CHOOSE x \in S : P` whose members are of more than one kind, such as
  `{1, "a"}` or `{<<1>>, <<"a">>}`, a choice that orders strings, model values
  or record field names under `DIVE_COMPAT=tlc`, where TLC's order is its
  intern order, and one
  that fails to find a witness where the error cannot be confirmed (see
  [reached states](#partial-operators-in-reached-states)). A guard on a
  sibling disjunct does not guard the choice. A partial `LET` value is
  checked where it is used. Otherwise the choice is the least member in
  `dive check`'s value order that satisfies `P`;
- a `CHOOSE`, `\A` or `\E` without a domain, such as `CHOOSE v : v \notin Nat`.
  `symbolic`, `symbolic-path` and `compiled` stop only where a search reads it,
  with Core's evaluation error when Core confirms it. `smt` always refuses it;
- a configuration the selected strategy does not admit, such as constraints
  for `compiled` or symmetry without a configured layout for `symbolic-path`;
- an `INSTANCE` substitution the strategies cannot write out. Each instance
  is read as if written out by hand, as `InChan` and `OutChan` in InnerFIFO
  are, whether it binds names to variables, constants, other expressions or
  operators, and also when its `Spec` is the `SPECIFICATION`. A named copy such as `I!F` also works when the module has
  nothing to substitute, including with `CONSTANT I!F <- G`.
  A binding that reads a parameter of the instance, as in
  `I(p) == INSTANCE M WITH x <- p`, a read of a variable's substitute under
  an `ENABLED` in an invariant or a constraint outside the isolated case below,
  recursive definitions under an instance, and more than 1,024
  written-out definitions are refused;
- the TLC profile with `--strategy finite-induction`;
- option combinations that ask for two different checks, such as
  `--prove-inductive` with `--write-predicate`. A worker count is accepted
  with `symbolic`, `compiled` and `auto`. Invalid combinations print the
  reason and exit 2 before any check.

In the default profile, an `ENABLED` inside an instance can read renamed
variables when the ones it reads map to different root variables. Each
`ENABLED` is decided on its own, so other instances, a second `ENABLED` and
fairness do not matter. Constants can have any constant value, as in
`INSTANCE Y WITH x <- n, L <- 2`. The action must be closed over its own
variables and constants and may
receive them directly as arguments. For example, in `ENABLED Step(a')`,
`Step` may assign `a'` before reading its argument. A read before assignment
still refuses. Each candidate supplies its own values, including inside a
`LET` or callback ([D-027](../tlc-differences.md#d-027-hidden-successors-in-enabled)).

An exporter refusal starts with `Dive frontend:`.

## Rust API

`dive_api::symbolic` runs the same checks in process:

```rust,ignore
use dive_api::symbolic::{self, CheckRequest, Outcome, Strategy};

let request = CheckRequest::new("Receipts.tla".into(), "Receipts.cfg".into(), Strategy::Symbolic);
let outcome = symbolic::check(&request, &mut |row| {
    if let Ok(line) = row.dumps() {
        println!("{line}");
    }
})?;
```

`CheckRequest` holds the revisions, the `Strategy`, the `Mode` (search,
`ProveInductive` or `PropertyProof`), predicate and trace paths, a `Budget`
with an optional cancel flag, and the `ProofKey`. Set
`request.budget.image_threads` to bound bit-level symbolic image threads.
`check` returns
`Outcome::Done(status)`, or, for
`Strategy::Auto`, `Outcome::UseCore` when Core should run. `ExitStatus` turns the status and
the reported rows into the process code above; `Status::exit_code()` is the
worker-protocol status. `check_input` checks
an exported `SymbolicInput` in memory for reachability counts or proofs. Use
`check` with the original module and configuration when an independent
counterexample replay is needed. `select` reports the strategy `auto` would
pick, and `capabilities()` lists the features this build supports. See the
[Rust API guide](rust-api.md).
