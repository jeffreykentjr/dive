# Temporal checking

`dive check` checks temporal properties, with fairness, on finite models
without effects. The default profile checks at completed BFS levels as the
search grows; the TLC profile checks once, after exhaustion. Every
counterexample is replayed independently before it is reported.

When the planner reaches a formula construction bound, the Core file checker reports
`DIVE-L0021`, the source predicate location and the exhausted bound. For example,
`predicate lowering steps` counts work expanding and checking scoped operands,
including fairness under finite quantifiers. The run returns `unsupported`
before a model verdict.

Under quantified fairness, Core reuses completed level and purity checks for
first-order helper calls with the same lexical binding structure when the check
is independent of concrete scalar values. A constant argument that can fail for
a particular value is still evaluated in that binding, even if the helper ignores
it. Each fairness atom keeps its original scope for evaluation on states and edges.

In an empty directory, write the counter from
[getting started](getting-started.md) and a configuration that checks one
temporal property:

```sh
cat > Counter.tla <<'TLA'
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x < 4 THEN x + 1 ELSE x
Bound == x <= 4
StrictBound == x < 4
EventuallyFour == <>(x = 4)
====
TLA
cat > CounterTemporal.cfg <<'CFG'
INIT Init
NEXT Next
PROPERTY EventuallyFour
CFG
dive check Counter.tla --config CounterTemporal.cfg --workers 1 --seed 7 --output json
```

This returns `liveness-violation` for `EventuallyFour`, exit 13, with 5
distinct states, 6 generated states and depth 5. `Next` always increments
before four, but a TLA+ behavior can stutter at zero and the model has no
fairness condition, so the one-state word that stutters at `x = 0` is a real
counterexample, with `counterexample.validation: "valid"`. Adding
`--compat=tlc` gives the same result through final-only analysis.

For temporal checks, compare one worker with the requested width. Core
expands and commits rows on one thread when Init produces at least 4,096
distinct roots and the compiled plan has one variable and at most eight
short, non-enumerating action branches that pass its structural check.
This avoids dispatching each small expansion to workers before its ordered
commit. The JSON report gives the requested and actual width and the reason
in `options.workers`. The `core.temporal_workers` section of multiworker reports explains the execution policy. `width_applies_to`
identifies source expansion. `serial_phases` lists the phases that use one
thread when reached, including ordered commit and temporal analysis, and
`reason` says why. The human report prints the same two facts under its header:

```text
dive check Counter.tla: profile dive, store fingerprint (fp 0), seed 7, 8 worker(s) requested, 8 used
Worker width applies to source expansion. Initial states, ordered commits, temporal analysis and trace validation each use one thread when run.
Reason: one thread evaluates Init and commits graph rows in discovery order, so every width gives the one-worker graph; temporal analysis and trace validation are single-threaded.
```

Neither appears for one requested worker or for a safety check. See [workers and stores](checking.md#workers-and-stores).

`--sequential` builds the behavior graph inline at any requested width, as it
does on a safety check. The report says `"used": 1` and `"sequential": true`
with the reason `--sequential requested inline checking`, and leaves out the
width note.

In an ordinary Core JSON report, `core.metrics.liveness.analysis_ms` measures
elapsed milliseconds per serial analysis phase. `atoms` covers labeling states
and edges, including fairness predicates. `product` covers product-graph
construction, accepting-cycle search and reconstruction of a candidate word.
`attribution` measures which properties fail on that word. The report includes
only phases entered and sums repeated calls across properties and periodic
checks. A periodic check runs during capture, so its time is already included
in `core.metrics.explore_ms`. Independent trace replay happens after analysis.

On the baseline Elevator Large run the product phase took 399.92 of 404.35 seconds. On Huang,
labeling took 10.94 of 19.37 seconds at eight workers. The
[phase measurements](../../conformance/reports/perf/2026-11-21-temporal-analysis-phases.json)
include the matching counts, host, and commands.

Fairness can make accepting-cycle search dominate the runtime. On Elevator Large, reusing shortest prefixes, reading single fairness literals directly and retaining small product rows brought wall time from **403.59 to 113.90 seconds**. Both runs exhausted 50,653 states at depth 39 and agreed on all 230,899 generated occurrences. The peak RSS moved from 121 to 129 MiB. Elevator Medium fell from 5.86–5.87 to 1.84–1.85 seconds. Large products continue to compute edges on demand. [Matched comparison, intermediate versions and controls](../../conformance/reports/perf/2026-11-21-fairness-product-search.json).

Under `--compat=tlc`, temporal capture can use every requested worker when the
model creates no names beyond its start-up name table. From a source checkout:

```sh
dive check crates/dive-api/tests/fixtures/core-liveness/FixedNames/TupleSubSeq.tla --compat=tlc --workers 8 --seed 0 --fp 0 --output json
```

This tuple `SubSeq` cycle succeeds with 3 distinct states, 4 generated states
and depth 3, as TLC does at one worker, and the default profile gives the same.
No list of models or operator names is involved: a name missing from the
start-up table, or one created inside a temporal atom, refuses before any
result is reported.

## Reading the result

A violation's `properties` lists every configured property that is false on
the reported counterexample; `property` and the human headline format the same
list. A different valid lasso can violate a different set, so dive does not
copy TLC's set onto a word on which one of those properties holds.

The text report prints the counterexample's states as an invariant violation's:
each with the action that led to it and its position, then the variables. The
last line says how the behavior goes on forever:

- `Back to state 2: <Next line 5, ...>`: that action leads back to state 2, and
  states 2 to the last repeat.
- `State 3: Stuttering`: nothing changes after the last state.
- `Then a state with the VIEW of state 1: <Next line 5, ...>`: the loop closes on
  a state that differs from state 1 only in what the `VIEW` leaves out. The state
  follows.

A `bad-prefix` counterexample has no such line: no continuation satisfies the
property.

The counterexample is a deterministic short lasso. dive replays it in memory
and as a lossless document against a freshly bound model, checking the
original `Next`, the complete property claims, full behavior fairness and the
closing edge. A replay that fails or is interrupted publishes no violation.
TLC's own lasso choice depends on hash-table and SCC visiting order, which
dive does not reproduce, so `--lasso tlc` is a usage error.

Exit statuses under TLC's convention: success 0, temporal violation 13, a
named refusal or resource limit 3, a budget stop 5, and evaluation errors
their TLC status. Read the verdict and `execution` stage as well as the exit.
All reports use schema 5. `check_kind: "temporal"` names the report family;
it is not evidence that capture completed. See
[reports and errors](reports-and-errors.md).

When the configuration has no `PROPERTY` entries, a temporal option changes
nothing: the run is an ordinary safety check with no temporal claim. A
`PROPERTY` that binds entirely to initial predicates, invariants and implied
actions is also checked as safety, in the same pass, with its scope, order and
name. A state-only `PROPERTY P` is checked in the initial state, and `[]P`
becomes an invariant. A formula such as `[]<>P` goes through temporal
checking. Fairness alone does not make a run temporal.

## Ordinary checking in the dive profile

With the profile's default evaluation, resident fingerprint storage and no
storage, deadlock, sequential or chaos overrides, `dive check` reports
`options.lncheck: deterministic`. After each fully committed BFS level whose
frontier is not exhausted, dive checks the graph so far when it has at least
65,536 (2^16) distinct states and at least twice as many as at the last check.
The doubling keeps the total cost of these checks to about one final check,
and the schedule depends only on the graph, so results are the same at every
worker count. A model with fewer than 65,536 states is checked once, at the
end, with the same verdict and counts as a final-only check.

A check of a prefix can only find a validated violation; it never shows that a
property holds. It searches only the first configured property, because a
violation of it on a prefix is also one on the complete graph, where the final
check would name it first. Later properties wait for the final check, so the
reported property is the one a final-only check reports. A violation found on a
prefix stops the run there, skips postconditions and reports the counts with `capture_completed: false` and `exhausted: false`.

Use `--lncheck periodic-all` (experimental) to search every configured property at each due
level. For example, if `Termination` holds on the prefix and `Live` already
has a fair counterexample, the run can report `Live` there. The checker
searches in configuration order, evaluates every configured property on the
selected word and independently replays it. A prefix without a witness
continues exploring. This mode can spend more time at a level when several
properties hold. It also selects the deterministic schedule under
`--compat=tlc`. The report includes `options.periodic_properties: "all"`.
Rust callers select `TemporalMode::PeriodicAll`.

Like TLC's own periodic checking, a violation found on a prefix can preempt an
invariant violation or evaluation error beyond that prefix, which a final-only
run would report instead, and it stops with fewer states than a final-only
run. This is a [registered difference](../tlc-differences.md#d-014-periodic-liveness-checking-has-a-replayable-schedule);
`--compat=tlc` gives TLC's final-only behavior.

The report's `periodic` object holds the schedule (`min_states`,
`growth_factor`), the number of prefix checks, the last checked level and size,
exhaustion and whether the final check ran. A run stopped by its budget keeps
these facts, including zero checks when no level was due. A final-only run
reports `lncheck: final` and has no `periodic`. Rust callers can choose another
schedule with `CheckRequest::periodic` (`dive_api::PeriodicSchedule`).
For a scheduled CLI check, `--periodic-min-states N` (experimental) sets the minimum number
of discovered states for the first check. The check runs when the current
breadth-first level finishes. Subsequent checks still require the graph to
double. The default is 65,536. Increasing the threshold can avoid an expensive
unsuccessful prefix check or postpone finding a violation. A holding result
still requires the final check on the exhausted graph.

On four-floor Elevator, `--periodic-min-states 100000` found a validated
102-state counterexample on the first check, at 104,122 discovered states.
The CLI median across three fresh processes was 6.40 s. The default crossed
65,536 too early to find a word, then found one on the second check at
150,372 states in 9.73 s. Manyan took 7.46 s. The threshold was selected
after a seven-setting sweep. For example, 81,920 delayed the second check
until 181,056 states and took 12.08 s. On the two- and three-floor holding
inputs, both the default and 100,000 selected final-only execution.
[Threshold sweep, repeated CLI runs and independent replays](../../conformance/reports/perf/2026-11-22-elevator-prefix-placement.json)

## Ordinary checking in the TLC profile

With the two files from the start of this page:

```sh
dive check Counter.tla --config CounterTemporal.cfg --compat=tlc --fp 0 --seed 7 --output json
```

Under `--compat=tlc`, dive finishes exploring the graph, then checks temporal
properties once with TLC's value semantics. No lasso flag is needed. The report
records `lncheck: final`, `lasso: short` and the temporal bounds, with profile
`tlc`. TLC's SCC, lasso, timing and queue order are not reproduced.

This requires the profile's default evaluation and no storage budget,
directory or chaos options. Any `--store`, `--fp` polynomial, `-deadlock` and
`--sequential` setting is accepted: capture keeps concrete states, so neither
the store nor the polynomial changes the result, and the report carries no
collision bound. An excluded option refuses with a message naming it. Seed and
worker requests are kept. Checkpoint and recovery use the safety path.

The explicit `--lncheck final --lasso short` mode, and `dive tlc -lncheck
final`, refuse by name (exit 3) when the model has temporal properties, in
both profiles.

The TLC profile checks temporal properties with action composition too,
under `--action-composition=tla` or `--action-composition=tlc`; both run the
TLA+ meaning. From a source checkout:

```sh
dive check crates/dive-api/tests/fixtures/ordinary-cdot/CompositionFinal.tla \
  --config crates/dive-api/tests/fixtures/ordinary-cdot/hold.cfg \
  --compat tlc --action-composition tlc --fp 0 --seed 0 --workers 1 --output json
```

This reports success with 2 distinct states and depth 2; TLC's 5 generated
states include its composition's intermediate states, which dive does not
count. The Rust form is `CheckRequest { compat_tlc: true, action_composition:
Some(ActionComposition::Tlc), fp: Some(0), ..request }`. With `fail.cfg` the
property is violated, with an independently validated counterexample.

## Final checking in the TLC profile

Errors that final checking reports:

- A malformed numeric temporal operand, such as `Bad == <>1`, reports
  `evaluation-error` before exploration, TLC code 2215 (`TLC_EXPECTED_VALUE`),
  exit 255 in both profiles (13 with `--exit-codes native`).
- A single direct `<>[]A` or `[]<>A` action operand keeps an evaluator
  `GENERAL` error as `evaluation-error`, TLC code 1000, exit 255 (13 native),
  with error site `temporal-action` and the completed capture counts.
- A missing `_PERIODIC` definition reports TLC code 2229 and a parameterized
  one 2228, both exit 151 (1 native). Binding and symmetry-preparation model
  errors report the `binding` stage, and engine model errors the `capture`
  stage. A valid `_PERIODIC` hook refuses by name.
- When the temporal roles with fairness reduce to literal `FALSE` under TLC's
  negation, simplification and DNF rules, dive reports TLC's zero-solution
  startup error (2253, exit 77) after binding and before `ASSUME`, Init or
  exploration, with no counts. `<>TRUE` and `<>[]TRUE` are checked normally.
  An empty bounded `\A` property, such as `\A i \in 1..0 : []<>(x = i)`, is
  the same startup error, reported as `evaluation-error`.
- When they reduce to literal `TRUE`, as for the constant-FALSE property
  `\E i \in {} : []TRUE`, every behavior violates the property. dive stops at
  the first expanded state, as TLC does, and reports it violated (2116) with a
  one-state `bad-prefix` counterexample, exit 12 (TLC's safety status, which
  TLC records for this ending) and TLC's counts at that state. The trace
  validator proves that no extension of the prefix satisfies the property.
  The same holds when folding `<>TRUE` to `TRUE` and `[]FALSE` to `FALSE`
  reduces the violation to `TRUE`, as for `~<>TRUE`. As in TLC, `[]TRUE`,
  `<>FALSE`, `[]<>FALSE` and `<>[]FALSE` end in the usual lasso. This applies
  in both profiles when there is no fairness, whatever other properties are
  configured; properties that are only initial predicates, invariants or
  actions are checked as usual. With fairness the run ends in the usual
  lasso, exit 13.
- A safety-only property such as `[](x = 1 => [](x = 1))`, when there is no
  fairness, stops the check, whatever other properties are configured, once
  the explored graph holds a prefix that no extension can satisfy (checked at
  every level up to 4096 distinct states, then each time the count doubles,
  and at the last) and every state at the depth of its last state has been
  expanded. A deadlock or other safety error found by then is reported as
  usual. Otherwise dive reports the shortest such prefix the same way
  (`bad-prefix`, 2116, exit 12) once the trace validator refutes it, with the
  counts at the stop, which can differ from TLC's. On a model larger than 4096
  states the stop can come at a later level than TLC's, so a safety error
  found in between is reported in place of the property, with its own verdict
  ([D-055](../divergences.md#d-055-early-stop-on-a-safety-only-property)).
  This applies in both profiles.

Synthetic nonboolean results refuse, and so do uncertain compound or
multiple-property action errors under `--compat=tlc`. Some residual-tableau constructor errors refuse during replay
instead of reproducing TLC's model error, with no counterexample. Action
predicates use the first generated successor for each destination at a source;
later constructor aliases and the implicit stutter do not replace it, which
matters when TLC tells a function constructor from a record.

### Errors while labeling states

If a part of a temporal property or of a fairness condition raises an
evaluation error in a state or on a step of the graph, dive reports
`evaluation-error` with a shortest behavior to that state or step, as for
`<>(r.typo = 1)`. `error_site` is `temporal-state` or `temporal-step`. The
trace claims that its steps are valid and that the part raises the error at its
end; see [error endpoints](traces.md#error-endpoints). `tlc.verified` is false,
because TLC may meet another error first. A constant part that fails ends the
check before the initial states, without a trace.

A part can fail in many states and matter in few. In
`(n = 1) ~> ([f |-> n].g = 1)` the right side fails everywhere, and no property
needs it before a state with `n = 1`. dive looks through the states and steps of
the graph, the closest to an initial state first, and reports the first one
where a property needs the part. After 1,000,000 steps of evaluation, which
count the parts it evaluates and the elements they go through, it stops and
looks for a violation as below, or refuses by name (exit 3).

A property can be violated whatever the value of the part, as
`~(<>(n = 0) \/ []<>(1 \div n = 0))` is where `n` starts at 0. When no property
needs the part, dive reports that violation with its trace (exit 12 or 13), and a
note gives the position of the part and its error.

dive returns `unsupported` (exit 3) with diagnostic `DIVE-L0033` instead when
no property needs the value of the part in any of these states and it finds no
such violation, as in `(n = 9) => <>P` where `n` starts at 0, when the
part is not a Boolean, and under `--compat=tlc`. A `VIEW` or `SYMMETRY` changes none of this: dive
checks such a property on the full state space.
The diagnostic names the temporal property and its predicate's source span.
The evaluator's message can identify a narrower failing expression.
`execution.stage` is `atoms`; `capture_completed` distinguishes an exhausted
graph from a prefix. Statistics describe the captured graph.

On the two-node CheckpointCoordination configuration, Core captured 32 states
and generated 337 occurrences through depth 5. While labeling
`TemporalInvariant`, it reached `CurrentLease[n].counter` at line 225 with
`CurrentLease[n] = NoCheckpointLease`. Pinned TLC instead stopped on the
initial state while comparing a record with a tuple. In isolation their
different domains make them unequal in the default profile.
[Original sources and configuration](../../conformance/reports/perf/2026-11-22-factored-streett.json)

### Errors on a source row

dive can report an evaluation error at the state where it happens. Thirteen
models of `conformance/corpus/fairness-primary/` agree with TLC at any worker
count, in both profiles:

- The error `Next` itself raises on the first Init state, when TLC reports it
  whatever the fairness condition would do: a division by zero (2179, exit
  255) or a failed `Assert` (2132, exit 14), for example. The trace ends at
  that state and `dive validate-trace` confirms it under the temporal
  configuration. dive refuses by name in the cases where TLC reports a
  temporal error first:
  - a state predicate of a property fails, or is not a Boolean, on any Init
    state (GENERAL 1000 or 2102). The predicate of a top-level `[]<>p` or
    `<>[]p` and the parts of a fairness condition do not count: TLC evaluates
    them after `Next`;
  - `Next` fails on a later Init state. TLC finishes the earlier ones first,
    and any temporal error on their rows is the one it reports;
  - a constant part of the property fails or is not a Boolean: TLC rejects
    the property at startup.
- TLC GENERAL (1000), exit 255, when the first source after exactly one Init
  state has only itself as successor. This covers a `Next` failure before any
  successor, a self successor followed by a fairness error, and a self
  successor before a later `Next` error. The report has no violated property
  or lasso, capture stays incomplete, and a version-5 trace carries the
  source-only endpoint.
- Division by zero (2179) or a string concatenation error (2182) in a state
  atom, at the real source row, with ending `temporal-state-row`. This needs
  the exact TLC evaluation order with no residual tableau, and dive must show
  that every predicate's inputs are stable before capture. The finite behavior
  and the error endpoint are each replayed on a fresh runtime. A row error
  claims no lasso or violated property.

When `Next` fails, on an initial state or later, dive reports that error once
`dive validate-trace` confirms the behavior and the error, with the temporal
properties as bystanders; otherwise it refuses by name
([D-053](../tlc-differences.md#d-053-a-later-next-error-under-a-temporal-property)).
TLC checks the tableau's state predicates, and the parts of fairness and
properties, before it expands a later state, so it may report another error
of the specification first, with another class, exit code, behavior and
counts. The `LaterTableauNextError` probe of
`conformance/corpus/next-error-temporal/` shows this: dive reports `Next`'s
division by zero at `x = 0` (2 generated and distinct, 0 left on the queue,
depth 2), and TLC reports the same class from `<>(1 \div x = 1)` on the
successor of `x = 3`, with 1 left on the queue. `dive validate-trace` also
confirms TLC's report through a `tableau-successor` ending (see
[tableau successor errors](traces.md#tableau-successor-errors)).

Under `--compat=tlc` a later `Next` error is reported only when no other error
can come first: the erroring state is the only state outside Init, and every
temporal formula, fairness included, evaluates to a Boolean there and on each
initial state. Otherwise the check reports a named refusal with the observed
search counts.

The same holds on an initial state. TLC evaluates the tableau's state
predicates on the initial states before it expands `Next`, so a predicate that
fails there is reported first. By default dive reports the `Next` error, or
the successor that leaves a variable unassigned (2109), with its confirmed
trace. Under `--compat=tlc` it does so only when the state is the first initial
state and every temporal state predicate evaluates to a Boolean on every
initial state; otherwise it refuses by name, unless the failing predicate is
the `S` of a property `<>S`, which is
[reported](#errors-on-an-initial-state).
An incomplete successor of a later state follows the rules for a later `Next`
error above: the default profile reports it once `dive validate-trace` confirms
the behavior and the partial successor, and `--compat=tlc` only when the
state it comes from is the only state outside Init. An error of a constraint
or of a step property on a step from a later state follows them too. The `PartialLaterLive`
probe reports by default and refuses under `--compat=tlc`.

A quiet earlier action may reach a later state error; an earlier failing action
takes priority. Unknown source order, targets other than the source itself,
effects, `VIEW` or symmetry, cached values and any other action error with pending temporal obligations refuse, with their counters,
output and context. `WF` and `SF` syntax alone gives no classification.

Of the four models in the `liveness-atom-error-timing` corpus, dive rejects the
bare action after `<>` as SANY does (3002, exit 150). It reports the division by
zero of `DelayedSiblingStateError` and `TableauInitAtomError` with a trace (exit
255, as TLC), and `--compat=tlc` refuses them. `CombinedUnusedAtom` refuses: TLC
evaluates the failing part (2179, exit 255), whose value the property does not
need. In the
`liveness-atom-action-error-order` corpus, `<<ActionBad>>_x` makes TLC report
the state concatenation error (2182, exit 255) with 2 states, 1 queued and
depth 2; that formula sets no general priority between action and state
errors.

### Errors on an initial state

TLC first enumerates Init, checking the invariants on each new state and
stopping at the first violation. It then evaluates the tableau's state
predicates on each queued initial state, in order, before it expands any
state. For a property `<>S`, that evaluates `S` on every initial state. If `S`
fails there, both profiles report the error as TLC does: `GENERAL`, or
`TLC_INITIAL_STATE` with the state in the message for an error such as a
function applied outside its domain. The exit status is 255 for both, with the Init counts, depth 1 and no behavior. It comes ahead of a
deadlock, a `Next` error, a later violation and a liveness verdict. The
report's `error_witness` (trace format version 9) names the initial state and
the error's source. Before reporting, `dive-trace` evaluates the properties on
a freshly bound model and must reach the same error on that state.

This holds when exactly one such `S` fails, on exactly one initial state. With
several, TLC reports the first it reaches while it enumerates Init. An initial state that a
`CONSTRAINT` excludes is neither counted nor checked, as in TLC.

An invariant violation on an earlier initial state still wins. When the error
falls on the violating state or an earlier one, TLC reports the error and also
prints the violating state, and so does dive: the verdict is the error, exit
255, and `counterexample` holds that state, validated, with the invariant's name
in `trace.ending`. When `Init` reads strings, model values or records, TLC's
order of the initial states is not known.

Other shapes are a predicate under another temporal operator, such as
`(x = 1) \/ <>Bad`, `P ~> Q` or `WF_x(Next) => <>Bad`, an operator with
arguments, an `INSTANCE`d property, and an `S` that is not a Boolean. For these,
and where TLC's order is not known, dive reports the invariant violation or the
`Next` error that the search finds, with its trace. When the search finds
neither, dive reports the property's error with a trace, as for
[any other state](#errors-while-labeling-states). `--compat=tlc` refuses these
cases by name, except that it reports an invariant violated on an initial state
where no such `S` fails.

When a property has no value on an initial state and dive reports something
else, such as a deadlock, a violation or an error in `Next`, a note says so in
the text and in `notes` of the JSON report. It names the property or the
fairness condition, the position of the part that fails, its error and the
state. The JSON report also has them in `initial_property_error`: `property`, or
`fairness` with the position of the condition, and `cause` as for an evaluation
error. There is no note where the property has its value without that part, as
in `(x = 1) \/ <>Bad` with `x = 1`, or where the report is about the same error,
as for `WF_x(Next)` when `Next` fails there. An invariant violated on an initial state ends
the search, so later initial states are not looked at.

When one temporal property is violated and another cannot be evaluated, dive
reports the error, as TLC does in nearly every case, with the trace to it. If dive found the violation
first, a note names the violated property; check it without the other one to see
its behavior. The violation is the result, with exit 13, when its behavior gives
the other property a value, when dive finds no behavior that shows the error
([D-053](../tlc-differences.md#d-053-a-later-next-error-under-a-temporal-property)),
or when a limit or Ctrl-C ends the evaluation of the other properties. A note
then names each property without an answer, and the JSON report lists them in
`unevaluated_properties` with `property` and `cause`; `cause` is `null` after a
limit or Ctrl-C.

## Language support

Temporal operators, finite quantification and `WF`/`SF` over pure state and
action predicates work in both profiles. Unknown `ENABLED` or fairness covers,
runtime effects, dynamic or exported scopes and other constructs dive cannot
prove pure refuse by name.

Two shapes that TLC rejects at start-up are checked with their TLA+ meaning:
an equivalence with a temporal side, such as `[]<>P <=> []<>Q`, and an
eventual action, `<><<A>>_v`. A violation is reported with a validated
counterexample like any other. Under `--compat=tlc` dive instead stops as TLC
does, before any ASSUME, with exit 255:

```sh
dive check conformance/corpus/temporal-startup-shapes/specifications/TemporalShapes/TemporalShapes.tla --config conformance/corpus/temporal-startup-shapes/specifications/TemporalShapes/IffTemporalFails.cfg --workers 1 --seed 0 --fp 0
dive check conformance/corpus/temporal-startup-shapes/specifications/TemporalShapes/TemporalShapes.tla --config conformance/corpus/temporal-startup-shapes/specifications/TemporalShapes/IffTemporalFails.cfg --workers 1 --seed 0 --fp 0 --compat=tlc
```

The first reports `Temporal property IffTemporalFails was violated.` and the
second `TLC cannot handle the temporal formula line 16, col 21 to line 16, col
31 of module TemporalShapes` (2213). For `<><<A>>_v` the compat message is
`Temporal formulas containing actions must be of forms <>[]A or []<>A.`
(2214). See [D-048](../tlc-differences.md#d-048-temporal-formulas-tlc-refuses-at-start-up).

Predicate domains are inspected without being enumerated, so there is no limit
on binding count: `[]<>(\A i \in 1..5000 : i >= 1 /\ x)` is accepted. Each
state still evaluates its domains and bodies. Temporal quantifiers such as
`\A i \in S : []P(i)` expand to concrete formulas within the formula and
storage limits. Finite filtered binders can read scalar constants supplied
with `=`, such as a bounded `LimitedSeq` helper reading `Max=1`; constants
supplied with `<-`, operator constants and non-scalar values cannot.

### Configured operators and instances

A configured operator constant can call a nonrecursive top-level operator with
ordinary value parameters inside a pure state or action predicate, including
primed arguments in fairness actions. From a source checkout:

```sh
dive check conformance/corpus/configured-temporal-operators/specifications/ConfiguredReplyHolds/ConfiguredReplyHolds.tla --compat=tlc --fp 0 --seed 0 --output json
```

This configures `Reply <- MCReply`, uses `Reply(0,1,x,x')` as its fair action
and checks that `x` eventually becomes 1. The paired `ConfiguredReplyFails`
checks `[]<>(x=0)` and reports a temporal violation. Configured native,
recursive, higher-order, value-overridden and temporal targets, captured
configured operators refuse, as do effects, temporal operands and `ENABLED`
inside a configured call, even in unused arguments.

An instance can receive an operator, as in `J == INSTANCE G WITH F <- Len`.
Predicates of the property, the initial predicate and the actions can then
read definitions of `G` that apply `F`. The operator can be a standard one,
`\cup` and the other set operators, a definition, a configured constant or a
recursive function of the state. An operator that is an action, has effects or
uses `ENABLED` refuses by name.

An `INSTANCE` substitution that is absent uses the original variable or
configured constant; one explicitly unset refuses. So an unused `INSTANCE`
import does not hide a configured constant:

```sh
dive check crates/dive-trace/tests/fixtures/instance-constants/constant_absent_violation/Constant.tla \
  --config crates/dive-trace/tests/fixtures/instance-constants/constant_absent_violation/Constant.cfg \
  --compat=tlc --fp 0 --seed 0 --workers 1 --output json
```

This reports `Bad` violated, code 2116, exit 13, with 3 generated states, 2
distinct states and depth 2. Opaque bindings, effectful, recursive or
nonconstant constant redirects and missing finite `ENABLED` covers refuse.

### SelectSeq and callbacks

State predicates can call `Sequences!SelectSeq` with a unary definition or
`LAMBDA`, including a forwarded operator and lexical captures:
`SelectSeq(<<0,1,0>>, LAMBDA y: y=x)` returns `<<0,0>>` when `x=0` and `<<1>>`
when `x=1`, keeping duplicate positions and order. Nested `SelectSeq` calls, bounded binders such as
`SelectSeq(<<0,1,0>>, LAMBDA y: \E z \in {y}: z=0)`, and captured function,
filter and map sources work too; the `selectseq-captures` corpus pairs
holding and violating models. Atoms are evaluated as TLC evaluates them:
the callback runs on each element and stops at the first error, an empty
sequence calls nothing, and only reached branches run.

A callback can read the next state in an action: inside `ENABLED`, and in a
step such as `[]<><<SelectSeq(q, LAMBDA y: y > x') = <<>>>>_x`.

A temporal callback and a callback with an effect refuse. Unused captured
bodies are checked too, so an empty domain cannot hide an effect.

### Folds and recursion in a LET

Temporal properties and fair actions can use the other operators of the
standard modules that take an operator, such as `SumSet`, `FoldSet`,
`FoldFunction`, `FoldSeq` or `SetToSortSeq`, and recursive operators defined in
a `LET`:

```tla
Total == SumSet({x, 5})
F(n) == LET RECURSIVE Fact(_)
            Fact(k) == IF k = 0 THEN 1 ELSE k * Fact(k - 1)
        IN Fact(n)
Prop == <>(Total = 7) /\ <>(F(x) = 2)
```

They can read the next state in an action, stand in an `INSTANCE` with
substitutions, and be passed to an operator, as in `Ap(F, x)` with
`Ap(op(_), v) == op(v)`. dive looks at everything such a call can reach before
it evaluates it. The call refuses by name when it can print, draw a random
value, do I/O, read `TLCGet` or use `ENABLED`. TLC stops at some
calls whose operator argument reads a variable; dive evaluates them
([D-048](../tlc-differences.md#d-048-temporal-formulas-tlc-refuses-at-start-up)).

## Actions as arguments

An operator can apply `WF`, `SF`, `[A]_v`, `<<A>>_v` or `ENABLED` to its
parameter. With `Weak(A) == WF_y(A)`, the property `Weak(Flip)` is checked as
`WF_y(Flip)`, in both profiles. An operator of an `INSTANCE` that renames
variables can take an action too. If its fairness condition also reads a
variable of the instance, dive refuses by name where TLC stops with an error
([D-081](../tlc-differences.md#d-081-primed-arguments-under-enabled-in-a-renamed-instance)).
dive also refuses an invariant such as `[](v = 0 => ENABLED A)` in such an
instance. The symbolic strategies refuse an operator like `Always` or `Guard`
with an action as its argument, where `Always(A) == [][A]_y` and
`Guard(A) == [](x = 0 => ENABLED A)`. The default profile of Core also accepts
an action held in a record or tuple
([D-088](../tlc-differences.md#d-088-actions-held-in-a-record-or-tuple)).

## Recursive operators

Temporal properties and fairness actions can call top-level `RECURSIVE`
operators, such as `Sum(s) == IF s = <<>> THEN 0 ELSE Head(s) + Sum(Tail(s))` in
`<>(Sum(s) = 0)` or in a fair action's finite binder domain. Quantifiers,
`CHOOSE`, constructors, recursive function values and `LET` inside them keep
their usual meaning, and arguments are checked in the caller's scope, including
primed reads in action arguments. Both profiles apply this rule, as TLC treats
these calls as evaluation leaves, and the validator evaluates the atoms too.
Acceptance does not prove termination; normal limits and errors apply.

```sh
dive check crates/dive-api/tests/fixtures/recursive-temporal/Rec.tla --config crates/dive-api/tests/fixtures/recursive-temporal/Rec.cfg --compat=tlc --fp 0 --seed 0 --workers 1 --output json
```

From a source checkout, this succeeds with 3 distinct and 7 generated states in
both profiles.

The body may also be an action, in the formula and in `Next`, and it may use
`ENABLED`, operator arguments and configured definitions. With
`A(k) == IF k = 0 THEN x' = 0 ELSE A(k - 1)`, `WF_x(A(x))`,
`[]<><<A(x)>>_x` and `<>[](~ENABLED <<A(x)>>_x)` are checked as for any other
action, and the validator evaluates the call on each step of a counterexample.

An operator is also recursive when the configuration replaces it with one that
calls it, as `CONSTANT Op <- B` does with
`B(n) == IF n = 0 THEN 1 ELSE Op(n - 1)`. The same rules apply to it.

Temporal bodies, runtime effects such as `PrintT` and action composition
(`\cdot`) refuse. The message names the operator and gives its position. An evaluation error inside an atom refuses
with the error and the position of the atom.

## Finite local recursive functions

State predicates and fairness actions can use a finite local recursive
function, such as an allocator-style `PermSeqs(S)`, with its domain, formals and
enclosing state and `LET` captures in scope.

```sh
dive check crates/dive-liveness/tests/fixtures/recursive-function/PermSeqsScope.tla --config crates/dive-liveness/tests/fixtures/recursive-function/PermSeqsScope-2-Good.cfg --compat=tlc --fp 0 --seed 0 --workers 1 --output json
```

This model needs a `Schedule` action under weak fairness and checks `<>done`.
With `PermSeqsScope-2-Bad.cfg` it checks `[]<>(~done)` and reports a temporal
violation with a validated word.

The body and domains must be pure state expressions. Primed, action or temporal
captures, configured recursive actuals, native effects, infinite or opaque domains and exhausted bounds refuse. A
configured target whose body builds a local recursive function also refuses.
A recursive result cannot supply a temporal quantifier domain, because dive
treats it as state-dependent. A recursive function gives no successor cover for
fairness enabledness, and a missing cover never becomes a `Disabled` result.

## Nested enabledness in Boolean guards

Pure `ENABLED` queries work inside `~`, `/\` and `\/` guards, definition
bodies, `LET` expressions and bounded Boolean quantifiers, in `Next`, temporal
action predicates and fair actions. Each query looks for a fresh successor of
its current state; its primed variables do not refer to the outer transition.
A reached query error is reported even when a later guard is false, and
unreached errors stay unreached.

`ENABLED A` is also a value there, in both profiles: `(ENABLED A) = (x < 1)`,
`IF ENABLED A THEN p ELSE q`, `{i \in S : ENABLED B(i)}`, or an argument of an
operator, as in `H(ENABLED A)`. It is asked of the state in which the
expression around it is evaluated. These refuse by name: an `ENABLED` under a
prime, also through a name, as in `P(ENABLED A)` with `P(b) == b'`; one in a
recursive function or in a recursive operator of a `LET`; one in an instance
that renames a variable; and one in or beside an operator argument, as in
`Ap(LAMBDA b : b, ENABLED A)`.

On a lasso, `WF_v(A)` holds when `<<A>>_v` occurs on the cycle or `A` is
disabled at some cycle state, and `SF_v(A)` when it occurs or `A` is disabled
at every cycle state. An action whose guard reads a primed variable, such as
`ack' = IF x' = 1 THEN ~ack ELSE ack`, is decided like any other (corpus
`fairness-replay`). Replay can also prove fairness from an action that recurs
on the cycle. The replayed `WF` and `SF` controls cover continuous and
intermittent starvation, a disabled stutter and an occurrence on the closing
edge.

```sh
dive check crates/dive-liveness/tests/fixtures/nested-enabled/NestedEnabled.tla --config crates/dive-liveness/tests/fixtures/nested-enabled/hold.cfg --compat=tlc --workers 1 --fp 0 --seed 0 --output json
```

The model alternates `x=0` and `x=1`. `hold.cfg` succeeds and `fail.cfg`
reports `Fail` violated; both explore 3 generated states, 2 distinct states and
depth 2. The failing word closes from `x=1` to `x=0` although a reached inner
query needs `x'=1`.

`Identity(p) == p; Identity([](ENABLED A))` forwards a temporal expression with
its caller scope, and a query behind a helper formal, as in
`Guard(p) == p /\ TRUE; Guard(ENABLED A)`, is evaluated on replay. Query-bearing
operator captures and native arguments refuse. Rust callers of trace validation
should use the `RECOMMENDED_STACK` thread size.

`ENABLED A` evaluates `A`'s conjuncts in order and stops at a false one. With
`A == FALSE /\ x' = 0 /\ D = D` and a startup filter
`D == {k \in SUBSET {0} : 1 \div 0 = 0}`, `[]<>ENABLED A` is violated (2116,
exit 13; 2 generated, 1 distinct, depth 1) with no division error. Without the
`FALSE` prefix, the TLC profile reaches the division by zero, which TLC
reports with exit 255. Two controls with a `TRUE` filter predicate hold, and
forged counterexamples for them are rejected (corpus `enabled-false-prefix`).

## INSTANCE query namespace controls

`ENABLED I!A` applies an instance inside the query, while an exported `I!Can`
defined as `Can == ENABLED A` enters the query after the instance bindings.
The two need not agree, and dive keeps them apart as TLC does. When one caller
variable instantiates both `y` and `z` and the action needs `y' = FALSE` and
`z' = TRUE`, the direct form is unsatisfiable, while the exported form violates
`P` in the initial state (TLC 2107, exit 12), even when the caller has no
variables named `y` or `z`. A nested instance that sends both through `q`
returns false. Fresh substitutions inside a query differ from bindings captured
before it. Both profiles use the same rules. The ten controls are in the
`instance-temporal` corpus.

Hidden query variables never enter graph states, fingerprints or trace
variable lists, which hold only the root variables. Composition with assigned
hidden query names refuses by name. Independent replay of instantiated query
words, general instantiated temporal actions and refinement, callable
substitution and instantiated fairness replay are not supported.

Lazy values inside queries follow TLC's caching:

- An exported query that assigns `a' = 1`, captures `LET Cut == a'` and
  filters `<<1, 2, 3>>` with `SelectSeq(..., LAMBDA e : e /= Cut)` sees `Cut`
  as the successor value. Requiring the filtered result to stay
  `<<1, 2, 3>>` makes the query false, which the invariant exposes as an
  initial violation of `Inv` (2107, exit 12); requiring `<<2, 3>>` makes it
  true, and the check succeeds with 1 distinct state, 2 generated and depth 1.
  Replay accepts the violation and rejects the same word where `Inv` holds
  (corpus `lazy-enabled-capture`).
- A lazy argument cached before a hidden choice `a' \in {1, 2}` stays cached
  across both candidates in TLC, because TLC compares only root variable names
  when it reuses a lazy value. With `--compat=tlc`, `dive check` refuses such a
  query and `dive validate-trace` follows TLC. The default profile reads the
  argument again for each candidate
  ([D-027](../tlc-differences.md#d-027-hidden-successors-in-enabled),
  [D-081](../tlc-differences.md#d-081-primed-arguments-under-enabled-in-a-renamed-instance)).
  With `b' = 42` assigned and `Step(a')` filtering `<<1, 2, 3>>` through the
  lazy `Cut`, requiring `<<1, 3>>` leaves the query disabled in TLC (2107, exit
  12) and enabled in the default profile,
  while requiring `<<2, 3>>`, using only one candidate, inlining `a'` or moving
  the query to the root module succeeds. TLC run with
  `-Dtlc2.value.impl.LazyValue.off=true` changes only the `<<1, 3>>` case
  (corpus `lazy-enabled-cache`).
- In TLC a `LET` reached before a hidden membership choice keeps one binding
  across the choices, and one reached after it gets a binding per choice. The
  default profile reads it again for each choice, in the check and in replay.
  The `lazy-query-lifetimes`
  corpus has 24 controls for this, with leading and delayed helper arguments,
  nested queries, sibling Boolean expressions and false leading guards.

Rust callers can build a partial query assignment with `Evaluator::named_state`
from IR variable declaration ids and values. `StateRef::Named` keeps it for
scoped reads, and `St::enabled_candidate`, `enabled_current` and
`primed_successor` keep the complete state. An absent name is unassigned; it
does not fall back to the current state. Assignments from another evaluator
are refused, and a root projection of a query candidate is not a `Next`
transition.

A finite state or action predicate can use `Quantify(S, LAMBDA e: P(e))`
with a pure, inspectable callback, or `FoldFunctionOnSet(+, base, f, S)`
with the built-in integer addition operator. For example, a temporal
property can count the voting members that satisfy a state predicate.
A nonrecursive quantifier, set filter, set map or function constructor inside
an action predicate can range over a finite next-state domain. Both graph
capture and counterexample validation read this domain on the actual edge.
Recursive binders and expansion of a temporal formula retain their existing
scope and level restrictions.

## Fairness

In the default profile, Core can evaluate a bound fairness action on several
original transitions from the same source together. It evaluates each source-only
guard or assigned value once, then compares it with each still-eligible
destination. Source-order short-circuiting includes the nonstuttering subscript.
A warning, type error, unproved input, or unsupported action shape sends the
row through ordinary evaluation. The native atom metrics report how many
plans and source rows used this path under `action_batches`.

For a deterministic action that writes every variable, the original successor
can also supply the values of those writes. Core checks the bound operator and
arguments, the original capture and the diagnostic history. It compares each
physical destination separately, including destinations generated by another
branch. The `producer_images` counter counts rows where an assigned value or
a proven guard was actually reused. On three-floor Elevator, median time for
a complete check fell from 1.66 s to 1.54 s. Four-floor time to a validated
counterexample fell from 5.80 s to 5.44 s. On Manyan’s published token ring,
Core used 38,880 images and exhausted 38,880 states in 0.42 s. Core without
images took 0.43 s and Manyan took 0.27 s. CoffeeCan100Beans exercised the
ordinary fallback. [Paired timings, counts and audit controls](../../conformance/reports/perf/2026-11-22-producer-action-images.json)

On merged Core, three fresh processes per checker put the three-floor proof
at 1.52 s versus Manyan’s 1.32 s. Four-floor time to an independently
validated word was 5.32 s versus 7.66 s. Both tools checked the full
configuration; they returned different valid words.

When a fairness action leaves a variable of its subscript without a primed
value, as `B == x = 1 /\ x' = 0 /\ h = 2` does under `WF_h(B)`, the default
profile treats that primed value as unconstrained: if the subscript is the
variable or a tuple containing it, directly or through a definition such as
`vars`, an operator applied to arguments, a `LET` or an `INSTANCE`, the
action can change it wherever it is enabled. Any other subscript that
reads it, such as `<<h % 1>>`, is refused by name, and `--compat=tlc` refuses
fairness of this kind; TLC stops with an error. A literal `ENABLED <<A>>_v`
in an invariant, a constraint or a property's state predicate follows the
same rule, and under `--compat=tlc` reports TLC's error
([D-060](../tlc-differences.md#d-060-enabled-of-a-subscripted-action-that-leaves-a-primed-variable-free)).

A fairness subscript can be a single state variable. For example, Core batches
`WF_hr(HCnxt)` in the published LiveHourClock and uses the ordinary equality
operator for `hr = hr′`. A comparison between incompatible classes still
reports its original diagnostic. The unmodified three-property configuration
has 12 states and 24 generated occurrences; reference audit checked all
36 uses of original successor values across its action columns. With a single-variable
subscript, a guard after a write or an incomplete set of writes keeps the
ordinary per-edge evaluator and its original expression demand.
[LiveHourClock source and audit](../../conformance/reports/perf/2026-11-22-producer-action-images.json)

Both profiles keep pure recurrence (`[]<>B`) and persistence (`<>[]B`)
obligations apart from the temporal memory a property needs, and several
strong-fairness alternatives share that memory. A finite prefix may violate a
persistence condition; the cycle must satisfy it. Recurrence may be met on the
closing transition, including a stuttering edge.

For checks with at least eight fairness alternatives, Core can rule out whole
groups of candidate cycles when there are at most 64 distinct cycle predicates.
It records which predicates hold on each original
edge, including parallel edges and stutters. Within each strongly connected
component it discards alternatives that require an absent predicate. If all
remaining alternatives require a predicate on every cycle edge, Core removes
edges that fail it and checks the smaller components. After at most eight
rounds of elimination, any surviving candidate
goes through the usual witness search and independent trace validation. The
optimization shares the optional product-row memory allowance and uses the
ordinary search when its tables would exceed that allowance.
On Elevator Medium the one-worker median fell from 1.50 s to 0.28 s. On
Large it fell from 92.33 s to 4.16 s for the same 50,653 distinct states.
Finding an accepting cycle or ruling one out took 0.89 s of those 4.16 s;
evaluation of temporal predicates on the graph took 2.57 s. Manyan ran the
same Large configuration in 1.31 s.
[Elevator comparisons and negative controls](../../conformance/reports/perf/2026-11-22-fairness-components.json)

Strong fairness permits either an action to become permanently disabled or the
action to occur infinitely often. When expanding independent choices exhausts
the formula work limit, Core can keep these pairs separate if they occur as
conjuncts. Core first considers the strongly connected components of each
reachable tableau product. If an action never occurs inside a component, it
must be disabled on every edge of an accepting cycle there. Core removes
edges that fail that condition, then checks the smaller components. In a
surviving component, the witness finder constructs a cycle that visits each
required event. Property attribution and independent replay use the original
states and edges, including the closing edge.

Up to 63 distinct Boolean conditions share one truth word per original edge.
The index, component filters and cached product rows share up to 1/16 of the
requested memory limit, capped at 512 MiB. Exact labels retained across
periodic checks have their own allowance of 1/64, capped at 128 MiB. Without
an explicit memory limit, both caps still apply. Core allocates buffers as the
graph grows. When these buffers do not fit, Core can check
candidate cycles individually and split a failed fairness pair into its two
alternatives. A nested disjunction can still reach the formula work limit.

On five-floor Elevator the shared allowance cut median wall time to a validated
counterexample to 36.83 s, down from a 149.59 s run with the smaller
allowance. Manyan took 39.13 s. On six floors Core found its word after
1,150,990 distinct states in 73.33 s at 541 MiB peak RSS. Manyan finished
the 3,065,338-state graph in 162.48 s at 3,600 MiB. Both words replayed
independently, and both failed replay after changing their closing edges.
[Measurements, inputs and memory-limit controls](../../conformance/reports/perf/2026-11-22-streett-workspace.json)

A dense product index records reachability as a bit for each pair of a
behavior state and a tableau node. Reading its set bits in order gives the
same vertex identifiers used to construct the witness. Sparse indices and
widely separated bits still use an interruptible sort. On the three-floor
proof this reduced median product time from 292 to 259 ms. On six floors
the two samples per build took 25.6–26.1 s of product time before the change
and 23.5–24.0 s after it.
[Product sizes, memory boundaries and original-edge controls](../../conformance/reports/perf/2026-11-22-elevator-seven.json)

At seven floors the default one-worker check found a 249-state counterexample
in 226.29 s at 1.49 GiB on the benchmark host. It reached 3,437,051 distinct
states and generated 25,765,017 at depth 21. Manyan stopped at 240 s and in a
separate trial at 480 s. Independent replay accepted the word and rejected
the changed closing edge. An eight-floor development run reached 7,109,953
distinct states in 360 s and stopped without a verdict.

### Recheck an Elevator counterexample after increasing the floor count

A car stops at the boundary, so an unchanged seven-floor trace fails on
eight floors. The source-checkout helper maps the original floor values and
inserts one concrete move for each added floor a car crosses. Dispatch and
fairness on the new configuration still need independent validation.
For example, save a four-floor report with JSON output and set FloorCount
to 121 in a copy of the same CFG. Keep both original invariants, temporal
assumptions and `TemporalInvariant`.

```sh
jq '.counterexample.trace' four-report.json > four-word.json
python3 scripts/perf/scale/elevator-lift-word.py four-word.json 1,41,81,121 candidate.json
dive validate-trace Elevator.tla --config floor121.cfg --trace candidate.json --output json
```

The 102-state four-floor donor produced an 882-state word. A fresh validator
accepted it on 121 floors in 2.52 s and rejected a damaged closing edge in
0.20 s. A fresh four-floor check on merged Core produced the same donor;
constructing the 121-floor word took 26 ms and independent replay took
2.57 s. These timings exclude the initial four-floor search. Two people each have an initial location and destination, and two
cars each have an initial floor, giving this configuration 121⁶ =
3,138,428,376,721 initial assignments. Replay verifies one concrete
counterexample.
[All floor maps, word hashes and independent controls](../../conformance/reports/perf/2026-11-22-elevator-seven.json)

### Repair a saved counterexample after an edit

`validate-trace --repair` is experimental: its flags and report may change in a
later release.

Use the original native word and the current module and configuration.

```sh
dive validate-trace Clock.tla --config Clock.cfg --trace saved.json --repair --output json
```

A still-valid named lasso or stuttering word returns `repair.status = unchanged` and the checked input in `repair.trace`.
For a broken Next transition, Dive can insert a short path of current-source successors.
`repaired` includes the complete replacement in `repair.trace`. Its exit status is
zero only after independent replay checked the whole replacement, including Init,
the loop closure, all configured fairness assumptions and the named false properties.
An unsuccessful attempt retains the supplied word's validation. A client can then
run its ordinary check on the current inputs. `candidate_validation` records a
rejected replacement. Rust callers can use `SpecModel::repair_word`.

Search accepts unlabeled native words with complete states and explicit property names.
It declines recorded draws, existential witnesses and sampled run settings. Each gap
can span four transitions. A search retains at most 4,096 frontier and predecessor
states per gap and allows at most 128 gaps and 32,768 generated successor occurrences
in total. The repair input and output have at most 4,096 states. The CLI also limits
the supplied JSON file to 8 MiB. Generation uses a 30 s watchdog and a sampled
512 MiB whole-process memory ceiling. Initial and final replay use the independent
validator's own limits. A worker requiring a hard whole-job deadline or memory limit
must supervise the entire process, including parsing and replay.

When a parameter edit changes coordinates, supply an explicit mapping before repair.
On MultiCarElevator the family-specific helper can map just the saved states.

```sh
python3 scripts/perf/scale/elevator-lift-word.py --anchors-only seven.json 1,3,4,5,6,7,8 anchors.json
dive validate-trace Elevator.tla --config eight.cfg --trace anchors.json --repair --output json
```

For the published seven-floor word, the mapping took 7.1 ms. On eight floors Dive
repaired 13 gaps after generating 189 successor occurrences in 16.2 ms.
The complete process took 118 ms and 35,028 KiB peak RSS. Standalone replay
accepted the 262-state word and rejected its damaged closing edge. The same
search repaired a changed transition in the published real-time clock and
independently rejected candidates after a fairness edit and a property fix.
[Source hashes, commands, timings and negative controls](../../conformance/reports/perf/2026-11-22-temporal-repair.json)

A default Core file check can also use component search when ordinary formula
decomposition succeeds. If one temporal core has at least eight alternatives
and the formula contains at least three independent positive fairness pairs,
Core keeps those pairs together during cycle search. This applies to complete
passing graphs as well as counterexamples. Checks with explicit finite
analysis ceilings retain their original formula and product admission.

On three-floor Elevator, both plans exhaust 50,653 states. In three alternating
runs per build on a dedicated host, median product search fell from 924 ms to
295 ms. Median wall time fell from 3.59 s to 2.94 s and peak RSS from 100 MiB to
74 MiB. Two-floor wall time fell from 0.26 s to 0.23 s. Manyan took 1.33 s and
0.11 s respectively on the same host. The four-floor run already used
component search in both builds.
[Plan-selection measurements](../../conformance/reports/perf/2026-11-22-fairness-plan-selection.json)

On Elevator with four floors, two people and two elevators, both the component
search and the individual-cycle search report a violation of
`TemporalInvariant` after 150,372 distinct states. The component search finds
a 102-state word and the individual search a 114-state word. In three
one-worker runs per Core build on the same machine, median product time fell
from 4.56 s to 1.58 s and median wall time from 18.53 s to 15.30 s. Manyan found a
202-state word in 7.30 s at 281,976 distinct states. Independent replay accepts
each original word and rejects each changed closing edge. The previously
measured TLC-profile run completed the depth-41 graph and reported the
violation in 100.63 s.
[Component-search measurements and holdout](../../conformance/reports/perf/2026-11-22-streett-component-search.json) · [Earlier comparison and reproduction instructions](../../conformance/reports/perf/2026-11-22-factored-streett.json)

dive can also reuse the evaluated truth of each `WF` and `SF` condition shared
by several properties, in at most the smaller of 16 MiB and 1/256 of the
memory limit. `fairness_reuse` metrics count reuse. There is no flag for this,
and it changes no result.

In the default profile, Core can label all outgoing edges of a state false
for a fairness action whose leading state conditions already rule it out.
For example, in `WF_vars(ready /\ Step)`, every nonstuttering occurrence of
`ready /\ Step` requires a source with `ready = TRUE`. Core checks the guard
once per source when the subscript is a tuple of state variables and every
retained row is materialized. A source probe that raises an error leaves the ordinary
edge evaluation in place. The JSON report counts attempts and proven false
rows under `core.metrics.liveness.atoms.action_source_guards`.

A leading condition can also read one destination variable. For example,
`x' = 1 - x` rules out a destination that keeps `x` when the source has
`x = 0`. Core tests the prefix once for that source and bound fairness action.
If it returns false without an error, warning or output, each admitted edge
with the same stored `x` value inherits that result. Other destinations take
the ordinary action check. The `unchanged_target_guards` counters report
compiled plans, source probes, successful source proofs and individual action
demands answered by those proofs.

During a native check, many different states can give a fairness predicate the
same inputs. In the default profile, Core can reuse a quiet result when the
bound predicate and every stored value it reads agree. For a straight-line
`ENABLED` query, variables merely copied by `UNCHANGED` can be omitted from
that key. Core can also establish that an action is disabled by evaluating its
original leading source conditions. This works even when a constraint removes
a successor, because Core evaluates the action on the source state. A direct
nonstuttering test is false on an admitted transition back to the very same
physical row. These paths share an 8 MiB allowance for projected truth keys.
The `projected_truth` counters distinguish state hits, enabledness hits,
false generator prefixes, action guard hits and stutters.

For an unrestricted check in the default profile, at any worker count, Core
can answer `ENABLED` from the original successors of a fully expanded source. It matches
the whole action definition and its bound argument values. For example, each
elevator car has its own copy of `OpenElevatorDoors(e)`. For a fairness
subscript, Core checks whether any original emission of that exact branch
changes a subscript variable. Several branches can reach the same state.

This applies to actions whose source conditions precede assignments to every
state variable. If an assignment uses `EXCEPT`, Core tracks missing update
keys across compilation and exploration so that memoization cannot hide a
warning. Startup diagnostics also select the ordinary evaluator. An unexpanded frontier state, a filtered graph, an uncertain binding
or a possible diagnostic uses the ordinary evaluator. The
`core.metrics.liveness.atoms.closed_enabled` counters report the number of
matched plans, queries answered from absent and present branches, and peak
bytes used for the source masks. Up to 1,048,576 fully expanded sources fit in
the 8 MiB index. Larger captures read consecutive windows of at most 16,384
sources (128 KiB) while evaluating a predicate column. A later predicate may
read the same window again. The peak counter spans every periodic check, so a
smaller prefix can account for its highest value.

When a periodic check returns without finding a violation, later checks on the
same growing native graph can reuse completed predicate columns. Core saves
state labels through the previous vertex count and action labels through the
last closed source row. Edges from a previously open frontier are evaluated
when the row closes. Each column belongs to one bound predicate and one graph.
The `periodic_prefix` counters report reused cells and retained bytes. A new
check after a source edit starts with fresh columns.

On the matched one-worker Elevator comparison, the combined label and
component-search changes reduced four-floor time to a validated violation
from 19.08 s to 9.62 s. Native atom evaluations fell from 14,337,308 to
3,674,172. The second periodic check reused 11,375,942 cells from the first.
Manyan took 7.46 s. On the complete three-floor graph the corresponding
medians were 4.21 s, 3.55 s and 1.33 s. The two-floor holding medians were
0.285 s, 0.26 s and 0.11 s. Four-floor median peak RSS was 172 MiB before
the changes, 192 MiB with both, and 264 MiB for Manyan.
[Matched runs, intermediate builds and witness checks](../../conformance/reports/perf/2026-11-22-projected-fairness.json)

From a source checkout, a strong-fairness model with three toggles
(`crates/dive-liveness/tests/fixtures/solutions/Solutions.tla`, 8 states, 25
generated) exercises holding and failing properties, including
multiple-property attribution, in both profiles:

```sh
cargo test -p dive-liveness --test solutions
```

## Symmetry with temporal properties

`--symmetry-liveness=unreduced` is the setting of both profiles
([symmetry with liveness](../tlc-differences.md#d-005-symmetry-with-liveness-uses-the-full-state-space)).
When the configuration has a temporal property and `SYMMETRY`, the whole check,
including initial and safety checks, uses full state identities and reports
unreduced counts. `SYMMETRY` stays in the configuration and report but is not
applied. Warning 2279 explains that symmetry reduction can hide liveness
violations and that the check uses the full state space.
A `SYMMETRY` that the specification does not define is an error with exit 151.
The warning follows any constant-invariant warnings, including when a false
or failing `ASSUME` prevents the search from starting.
A `PROPERTY` that binds to initial, invariant or implied-action roles
does not trigger this, nor does fairness alone; there `SYMMETRY` applies when
it preserves the model
([D-016](../tlc-differences.md#d-016-symmetry-applies-only-to-a-model-it-preserves)).

```sh
dive check conformance/corpus/probes/specifications/P4SymLive/P4SymLive.tla --workers 1 --seed 0 --fp 0 --output json
```

`--symmetry-liveness=refuse` refuses the combination. `--compat=tlc` checks
unreduced as well, where TLC checks the symmetry-reduced graph
([compat gaps](../tlc-differences.md#compat-gaps)); its counts are those of TLC
run without `SYMMETRY`:

```sh
dive check conformance/corpus/probes/specifications/P4SymLive/P4SymLive.tla --compat=tlc --workers 1 --seed 0 --fp 0 --output json
```

An explicit `--symmetry-liveness=tlc` asks for TLC's reduced liveness
checking, which dive does not implement, so it refuses by name.

The flag wins over the profile in any argument
order, `dive tlc` accepts it, and there is no `.cfg` keyword for it. A
malformed symmetry declaration is still reported when safety reduction
applies. `options.symmetry_liveness` and `options.symmetry_liveness_source`
(`explicit` or `profile-default`) record the setting. After binding, the
`symmetry_liveness` object records the `declared` name, `genuine_temporal`,
`effective: "unreduced"` and `scope: "whole-run"`.

Validate a saved counterexample with the same policy:

```text
dive validate-trace conformance/corpus/probes/specifications/P4SymLive/P4SymLive.tla --trace YOUR_NATIVE_TRACE.json --compat=tlc
```

Native `dive-trace` stays version 1, with no quotient closing annotation.

## Temporal properties with a VIEW

With a `VIEW`, the search keeps one state per value of the `VIEW`, the first
one it finds, as TLC does. A temporal property is checked on these classes
once Core has proved, after the search, that every state of each class behaves
like the one kept: the data the `VIEW` drops is treated as unknown, and

- no action, constraint or temporal formula decides anything on it (it may be
  copied, compared with itself and computed with);
- the `v` of a temporal `<<A>>_v` has a value in every state of the class, also
  where `A` is false;
- each step leads to the same class, and agrees with that class's kept state
  outside the dropped data;
- every initial state agrees with its class's kept state the same way.

Then the classes have exactly the behaviors of the full state space, as far as
the properties can tell, and the verdict and TLC's counts are reported. This
holds in both profiles. Two steps from one class into another may still differ
on a temporal action, for example on whether a fairness action `A` is taken:
each step keeps its own truth values, so the result does not depend on which
step the search generated first. `ewd998/EWD998ChanID` is an example: its `VIEW` drops
the vector clocks, which the actions only update and copy.

When the proof fails, the property is checked on the full state space
instead, as if there were no `VIEW`, and the report's `view_liveness` gives
`effective` as `concrete` and the reason the proof failed as `uncertified`,
for example:

```json
"view_liveness": {"effective": "concrete", "uncertified": "a predicate at line 12, col 9 to line 12, col 14 of module M reads data the VIEW drops"}
```

The counts are then the full state space's, and a violation has an ordinary
counterexample. TLC checks such a `VIEW`'s kept states and can miss or invent
a violation ([D-058](../tlc-differences.md#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)).
When the full state space does not finish within the run's budget or its
state bound (`--max-states`, or 1,000,000 distinct states), the check is
refused by name, with the reason the proof failed and the bound. When it is
refused there for another reason, such as a `v` without a value, the message
gives that reason after `without the VIEW:`.

A violation found on the classes is reported with a counterexample whose loop
closes on the `VIEW`: the last state steps to a state with the `VIEW` of the
state the loop goes back to, which the trace lists after the loop
(`"closure": "view"`). Core builds it from actual states, one step at a time,
and the trace validator proves independently that the loop repeats forever
([trace validation](traces.md#what-validation-checks)). Each of its steps agrees
on every temporal action with the step the check took between the two
classes. TLC instead labels two classes by the first step it generates
between them, so its answer can depend on generation order
([D-059](../tlc-differences.md#d-059-liveness-under-a-view-whose-steps-into-one-class-differ)).

A `VIEW` that drops the common prefix of the sequences of one function, such
as the Examples `MCDistributedReplicatedLog`'s `DropCommonPrefix`, merges
states whose logs differ in that prefix, and the proof above fails because
the actions read the lengths of the logs. Core then proves instead that each
class behaves the same whatever the dropped prefix is: every action,
invariant and temporal formula is evaluated with the prefix opaque and must
read only the rest of the sequences. The verdict and TLC's counts are then
reported. A violation's loop closes on the loop's first state with a sequence
inserted after its common prefix, which the trace validator checks for every
such prefix ([shifted lassos](traces.md#shifted-lassos)). A formula that reads
the prefix itself, such as `Len(cLogs[s]) < 7`, is not certified, and the
check runs on the full state space as above. `--compat=tlc` refuses a
property that reads the length of a dropped prefix, which TLC's 32-bit
integers bound.

Invariants (`INVARIANT`, and `PROPERTY` parts of the form `[]P`) and action
properties `[][A]_v` are checked during the search, on the kept states and
the steps out of them. A violation found there is reported with TLC's
counts. A success holds only once Core has proved, in the same way, that
they read no data the `VIEW` drops, also on a step to a state outside the
model (one a `CONSTRAINT` or `ACTION_CONSTRAINT` excludes), which the search
checks too; otherwise the check runs on the full state space as above, in
both profiles. The same holds for a `PROPERTY`'s initial predicate, which
the search checks only on the initial states it keeps, and for deadlock: a
merged state may have no successor where the kept one has. With a temporal
property as well, the one proof covers them all. With `--checkpoint` or
`--recover`, an unproved success is refused by name instead.

The certificate's evaluations follow `--time-limit` and cancellation. One
evaluation over dropped data that runs past a fixed work budget (a recursion
that never reaches its base case, for example) refuses with "could not certify
the VIEW".

## Storage and limits

Temporal checks accept `--store fp|exact` in both profiles. Unless two states'
fingerprints collide, both give the same verdict, counts and counterexample.
With `--store exact`, two states whose 64-bit keys collide stay distinct, so a
holding result does not rest on the fingerprint assumption. The human report
says "Exact full-state storage." or "Fingerprint storage (64-bit); collision
probability not computed." Frontier, candidate or predecessor spill, disk seen
sets and `--store-compact-bytes` refuse by name with temporal properties, and
there is no disk-backed temporal capture.

Before cycle search, Core groups the temporal formula into alternatives. Several
independent strong-fairness assumptions can multiply the number of alternatives.
If grouping reaches its work limit, both profiles return `unsupported` with
`temporal formula resource limit: solution decomposition work` (exit 3). This
can happen even when the state graph fits in memory. Top-level strong-fairness
conjuncts have the [factored search](#fairness) described above.

The behavior graph keeps every captured state in memory and stops on the run's
`--time-limit` and `--max-memory`, not on a fixed state, edge, product or
counterexample count. Parallel capture expands at most eight states per wave.
State and depth ceilings stop capture without a verdict; see
[state and depth budgets](checking.md#state-and-depth-budgets). A budget stop
keeps its stage, statistics and `capture_completed`, never retries and is
reported as a stop. These limits remain:

- 8,000,000 acceptance-buffer bytes and 32,000,000 acceptance work units per
  check, in both profiles, listed in `options.temporal_bounds`. They count
  packed words, column headers, edge offsets and Boolean scratch, not total
  memory or search work. Running out is a named resource refusal.
- `usize::MAX` reachable state and tableau-node pairs, recorded as
  `options.temporal_bounds.product_vertices`. This is the machine's index
  capacity, not a memory allowance.
- Attribution-row and word-truth cell limits, under
  `options.temporal_bounds.cell_limits`; graph labels have no cell limit.
- A value cache of the smaller of 128 MiB and 1/64 of the memory budget (128
  MiB when unlimited), and 1 MiB for reused atom checks.
- 32-bit row and vertex ids.

On large native graphs, each action predicate allocates a 4,096-edge block
on the first true result in that block. An entirely false column needs no
block directory. Predicate columns share the capture's checked row offsets. The product and witness analysis read each result at its original
source and edge position.

The time limit is not a hard deadline. Polls happen between bounded units of
work and inside quantifier, `CHOOSE` and filter loops; single value operations
can finish first, and binding, `ASSUME`, symmetry preparation and rebuilding an
already decided error are not interrupted. A stop during replay reports
`stopped` at `trace-validation` with the capture flag and optional
`resources.validation` progress, and publishes no counterexample. Memory
accounting is incomplete, and sampled process memory is not a true peak.

### Work limits for independent lasso replay

On the original Elevator configuration, standalone replay accepts a
1,748-position word at 251 floors and rejects a changed closing edge. The
source, both invariants, fairness and the temporal property are active. The
four-floor donor supplies the word. [Construction and replay](../../conformance/reports/perf/2026-11-22-sparse-word-membership.json)

For a quantified action whose first guard tests a bound value for membership
in a root state variable, the validator can index the positions containing
each value. It builds the index when a finite quantifier demands enough
distinct bindings to cover setup and membership work. Dense or solitary
queries keep ordinary evaluation. Fairness uses a completed subscript-equality
column for the same word, including its closing edge. An absent member makes the guarded action
impossible at that position for both occurrence and enabledness. Each
remaining position is evaluated in source order. A direct membership test
in a state predicate can use the same index. Admission requires explicit
normalized sets and compatible Boolean, integer or string keys, or flat
records of these scalars. Other values and source shapes use the ordinary
scoped evaluator.

Each temporal formula has a one-million-unit limit. The validator charges
source-expression visits, concrete predicate positions and 64-position
Boolean blocks. An admitted index also charges one unit per input position
and stored membership, plus one per participating binding. It charges that
setup when the quantifier finishes evaluating its bindings. The validator
retains at most one index per formula, with at most 65,536 memberships and 4,096 distinct keys. The separate
one-million-position word limit bounds the size of a truth column. The
retained subscript-equality column uses at most 125,000 bytes. Source
binding and storage of the supplied word add to process memory. A work-limit
refusal includes its charge and position count. [Earlier dense controls](../../conformance/reports/perf/2026-11-22-packed-word-replay.json)

## Metrics

`core.metrics.liveness.storage: "native-csr"` identifies the graph store.
`convert_ms`, `converted_nodes`, `memo_entries` and `graph_states` remain, with
`values` counters for admission (`"deferred"` or `"eager"`), on-demand reads,
cache hits and misses, entries, requested bytes, replacements and bypasses.
`retained_rows` is the stored row count, and `convert_ms_scope` says that
conversion timing leaves out one-variable cache hits. `memory` fields cover the
graph buffers and action labels; `accounting_complete` is false. Core packs repeated
action IDs and derives successor ordinals from their source positions when
possible. It stores destination IDs in 64-edge blocks when the IDs or their
repeated runs fit in fewer bytes. Temporal analysis can recover the original ordinal and any named
action for each generated graph edge.
`core.metrics.liveness.atoms` counts eligible atoms, direct evaluations by kind
and fallbacks, and `atoms.row_proofs` counts reused atom checks. These describe
work; they say nothing about throughput or completion.

## Measured capacity

Under explicit budgets and 8 GiB of memory, at one worker with seed and
fingerprint 0, these Examples models complete every configured property in
both profiles:

| Model | Time budget | Distinct | Generated (TLC / default) | Depth |
| --- | ---: | ---: | ---: | ---: |
| CoffeeCan1000Beans | 564,520 ms | 501,500 | 2,000,002 / 2,000,002 | 1 |
| MCCRDT | 165.8 s | 25,000 | 1,350,001 / 900,001 | 16 |
| Huang | 230.82 s | 81,256 | 1,165,101 / 1,165,101 | 21 |
| AllocatorImplementation | 361.62 s | 17,701 | 64,414 / 64,414 | 16 |

AllocatorImplementation also completes capture with a 4 GiB ceiling.
MCCRDT's default-profile count is the registered
[action composition](../tlc-differences.md#d-022-action-composition-works-by-default-with-its-tla-meaning)
difference. From the Examples CoffeeCan directory:

```sh
dive check CoffeeCan.tla --config CoffeeCan1000Beans.cfg --workers 1 --seed 0 --fp 0 --time-limit 564520ms --max-memory 8g --output json
dive check CoffeeCan.tla --config CoffeeCan1000Beans.cfg --workers 1 --seed 0 --fp 0 --time-limit 564520ms --max-memory 8g --output json --compat=tlc
```

## Rust APIs

`dive_api::temporal` is the Rust entry point; the
[temporal API contract](../temporal-api.md) has the `temporal::check` example,
supported forms, limits, source-qualified errors and indexing.

- `temporal::Outcome::NativeHolds`, `NativeViolation` and
  `NativePrefixViolation` report results. A violation exposes `word()` (states,
  edges, properties and loop position), `evidence()`, `document()` and
  `validation()`, and is built only after replay. Evidence from a prefix cannot
  prove that a property holds.
- `dive-liveness` exposes planning (`plan`), the tableau (`formula`), the
  product and lasso search (`product`, `search`), the coordinator (`analyze`),
  TLC's liveness formula classifier for `--compat=tlc` (`tlc_plan::classify`,
  TLC errors 2213 and 2214), and the periodic coordinator and schedule
  (`analyze::periodic`, `analyze::periodic::Schedule`).
- Final analysis checks every predicate, evaluator, IR and name it receives
  before evaluating constants or calling native hooks; malformed model metadata
  returns a planning refusal without capture.
- Rust callers keep their own ceilings: `product::Limits::default()` is
  1,000,000 vertices, and explicit zero is enforced. Pass `usize::MAX` for the
  file route's capacity.
- Existing analysis APIs keep `GraphLabelPolicy::Cells(limits.atom_cells)`.
  The `*_with_policies` variants choose graph admission separately from the
  acceptance policy passed to `GraphCheck::prepare`; `NoCellLimit` affects
  graph labels only.

The [Rust guide](rust-api.md) covers the low-level graph and read interfaces.
