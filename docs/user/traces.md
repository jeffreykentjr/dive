# Independent trace validation

`dive validate-trace` replays a trace against a specification and
configuration, independently of the checker that produced it, and answers
`valid`, `invalid` or `unsupported`. Use it on a saved counterexample, a
simulation sample, or a state sequence your implementation logged.

```sh
dive check docs/user/examples/Counter.tla --config docs/user/examples/CounterViolation.cfg --compat=tlc --seed 7 --fp 0 --output json > counter-result.json
# The invariant violation exits 12; keep the report.
python3 -c 'import json; r=json.load(open("counter-result.json")); json.dump(r["counterexample"]["trace"], open("counter-trace.json", "w"))'
dive validate-trace docs/user/examples/Counter.tla --config docs/user/examples/CounterViolation.cfg --trace counter-trace.json --compat=tlc --seed 7 --fp 0 --output json
```

Pass the seed and fingerprint settings of the original run, which binding may
depend on, and the same profile. A document of a specification that uses
`TLC!JavaTime` records the run's value as `java_time`, and validation
evaluates `JavaTime` as that value; `--java-time N` overrides it, and without
either `JavaTime` is refused by name. The JSON report has `schema_version: 5`,
`command: "validate-trace"` and `result`. The report version is separate from
the trace document's own version. TLC `dumpTrace` JSON is also accepted.

## Inspect values along a trace

Use `--eval NAME` once for each zero-argument definition to inspect. For
the counter above, `Bound` stays true while `StrictBound` becomes false
at state 5.

```sh
dive validate-trace docs/user/examples/Counter.tla --config docs/user/examples/CounterViolation.cfg --trace counter-trace.json --compat=tlc --seed 7 --fp 0 --eval Bound --eval StrictBound
```

With `--output json`, `evaluations` is an array in trace order. Its final
object here is `{"Bound":true,"StrictBound":false}`. Values use the same
JSON encoding as trace variables. Human output numbers states from 1.
A loop is shown once, with one row for each recorded state.

The expressions must be pure constant or state definitions in the root
module. Configuration assignments and replacements apply. Live checker
queries such as `TLCGet("level")` are unavailable. Evaluation
starts only after successful replay. An invalid trace keeps its validation
failure. An unsupported expression or evaluation error returns `unsupported`
with no partial rows. Use `--eval` separately from `--repair` and `--sample`.

## What validation checks

The validator rebuilds binding and startup from the original source and
configuration for every validation, with its own evaluator, interner,
registers and caches. It then checks:

- that the first state is one Init produces, and every later state
  follows from the previous one by the original next-state relation;
- under TLA+ comparisons, that each stored state's values have a determined
  identity. For example, a state holding `[a |-> {1, TRUE}]` is invalid with
  `unspecified-value`, even if the property only reads another variable;
- every configured safety obligation along the way, and the claimed ending;
- for a lasso, the closing edge, the complete property claims and fairness.

Several checks can have one name: `Inv` of two instances of a module, a root
`INVARIANT Inv` beside an instance's, or the copies of a quantified property.
An ending with such a name carries `occurrence`, the failing check's position
among the checks of that name in the order they are checked, from 1:
`{"kind": "invariant", "name": "Inv", "occurrence": 2}`. The validator checks
that one. Without the field, as in TLC's own traces, the claim is only that
the first check to fail at the end has this name.

A lasso found on a `VIEW`'s classes closes on the `VIEW`: the last state's
successor has the `VIEW` of the state the loop goes back to, but may differ
in the data the `VIEW` drops. Such a word carries `"closure": "view"`, and its
last state is that successor, outside the loop (`length` counts the states
before it). The validator checks the step to it like any other, checks its
`VIEW`, and then proves that the loop repeats forever from it: with the
dropped data hidden, each loop step must follow from Next and the
constraints without reading the hidden data, land back in the next state's
class, and give every temporal atom the validator reads the same truth. A word
it cannot prove so is `unsupported`, naming the construct that reads the
dropped data. TLC's own traces under a `VIEW` carry no such successor, and
their loop step stays unchecked.

Every state must assign every variable; missing values are never guessed.
Whether a state has a successor (inside a predicate, for a deadlock ending,
and for `WF` and `SF` on a lasso) is decided by the same `ENABLED` search the
checker and TLC use. For a deadlock ending, Next can use `Print`, `PrintT` and
`TLCSet` of an integer register: replay evaluates their arguments and discards
the effect. If it cannot decide the search, the deadlock claim is
`unsupported`.

Replay evaluates `TLCGet("level")` at each state's position: level 1 for an
initial state, level `n` for state `n`. TLC's level is the level at which
breadth-first search first reached the state, and a path given as data can be
longer than that. So when a check past the first state reads the level, for a
deadlock, invariant, action-property or error ending,
the validator runs its own breadth-first search through the trace's length,
with the `CONSTRAINT`s and `ACTION_CONSTRAINT`s, and checks that every state
it expanded was first reached at its position. Those are all states but the
last; the last too for a deadlock or `Next` error, which TLC finds while
expanding it. An action property reads the level of the step's source, and a
constraint is evaluated on every generated state, so the last state of an
action-property violation or a constraint's error may have been reached before. An invariant is checked only on a
state TLC has not recorded, so its last state must be first reached at its
position or excluded there by the constraints. For the same reason an
action-property trace may end in a state on which an invariant that reads the
level fails at its position (is false, errors or is not a Boolean): TLC never
checked it there. The validator then
accepts the trace only if its search recorded that state at an earlier level,
through a step the constraints admit, and every invariant holds on it at that
level. A state first reached at the step's own level is not accepted, since
whether TLC recorded it first depends on its queue order. A state reached at
another level makes the trace `invalid`.
The claim is `unsupported`, naming the reason, when the search exceeds 100,000
states, fails, or cannot be repeated from the states alone: under `VIEW` or
`SYMMETRY`, with a `<-` substitution, or when `Init`, `Next` or a constraint
draws or reads registers. `Init` may read registers that `ASSUME`s set
at start-up.
A word that simulation wrote carries `"search": "simulation"` and needs no
search: in TLC's simulator, `TLCGet("level")` is the state's position in the
behavior, so the validator reads each state's position as its level. A word
without the field, such as a model-checking counterexample, keeps the proof.
A simulation word of a spec that names `"diameter"` also carries
`trace_number`, the trace's 1-based number in the run, which the validator
reads as `TLCGet("diameter")` after the first state's checks, including in
`ENABLED` and the constraints of a deadlock's successor search; without it such
a read is refused by name. The word also records its run's trace count, and a
number beyond it is invalid. `TLCSet("exit", ...)` changes no state of the
word, and `TLCGet("duration")` is read only where it can only choose when to
stop ([D-057](../tlc-differences.md#d-057-stop-requests-in-simulation)).
A check report passed with `--inputs` records a model check, so its word may
not carry the field; `validate-trace` refuses it as a usage error.

When Next draws (`RandomElement`, `RandomSubset`), a `dive check` deadlock
lists what Next drew on the last state under `ending_draws`: one list per
action of Next, each in the order drawn. The validator generates the last
state's successors once with those results. Each place in the specification
that draws takes the next listed value of the action that reaches it first,
only when the validator's own evaluation shows the operator can return it, and
keeps that value on every branch and in every action, so a draw bound by `LET`
or read by two disjuncts has one result wherever it is used. The trace is
`valid` when every draw had such a value, no listed value is left over and no
successor exists; a note says the deadlock holds for the listed draws. A
successor found before any draw makes the claim `invalid`. Anything else is
`unsupported`: a missing, extra or impossible value, a successor under the
listed draws, or one place that draws two different results on the last
state, as when two disjuncts of Next call a helper such as
`Pick(T) == RandomElement(T)` and draw different results.

A place under `\E` or `\A` over a domain that reads no primed variable and
draws nothing, or in a `RECURSIVE` operator whose every application passes
such arguments, has one value per value of those bound variables instead.
So `\E i \in {1, 2} : RandomElement({i}) = 0` and a recursive sum of draws
validate with different results at each binding or depth, while a `LET`
evaluated on two branches still keeps one value per binding. A place keeps
one value when its draws are inside a set constructor or a function, under a
bound variable whose domain reads a primed variable, or in a model with a
configuration substitution or in an instantiated module.

A draw that reaches Init or Next only through the configuration, as with
`CONSTANT Pick <- Real` where `Real(T) == RandomElement(T)`, is checked the
same way as one written in the module. So is a replaced standard operator
(`Cardinality <- Rc`, `Cardinality <- [FiniteSets] Rc`, `+ <- Rp`).

`unsupported` names what could not be checked; it is never a decision. These
always give it: a random draw (`RandomElement`, `Randomization`) that the
document's recorded `draws` do not settle and that has too many results to
try each, a random draw under an `ENABLED` claim, a step of a drawing Next
that uses `CASE`, an `\E` below its top-level disjuncts or a membership test
that binds no variable (a one-state deadlock has no step and is still checked),
a register read after Init, missing finite deadlock or `ENABLED` covers,
effects, and unknown closing evidence. Decoding a document is separate from
validating it, and the trace format has known representation gaps: a checker
can emit a JSON set holding a sequence before a record that the decoder then
rejects, in either profile.

The lasso back edge in a trace document is zero-based; the checker summary's
`back_to` is one-based. Validate the trace document rather than rebuilding a
lasso from displayed states.

### Integer quantifiers

In the default profile, the validator can check a predicate of the form
`\E n \in Nat : P` or `\A n \in Int : P` with either domain. The body
can compare linear integer expressions using conjunctions, for example
`2*n > x /\ x' = n`. Each comparison changes truth only at the root
of the difference between its two sides. The validator checks the integer
points on either side and any exact equality, along with zero. It uses
the concrete trace values and does not call the solver.

To check a deadlock this way, the model must have one variable and an
existential action that assigns it the chosen integer. All other conditions
must use the current state and the bound integer alone. Nested quantifiers,
nonlinear expressions and arithmetic beyond the validator's checked range
can prevent replay.

### Deeply nested predicates on a periodic word

During one validation, Dive reuses completed source inspections when the expression, analysis mode and retained pure bindings match. This helps heavily nested predicates and action families with many parameters. It still evaluates each actual transition, enabledness condition and temporal property on the supplied word. On the KIP-996 election witness this lets the native validator check all 255 fairness instances and the complete false-property set within the existing work limit. [Reproduction and controls](../developer/large-models.md#a-fair-counterexample-in-the-released-kafka-model)

### Large unused symmetry declarations

A model may define `Sym == Permutations(Actors)` and leave it out of the active CFG. For finite witness validation, Dive can skip constructing that factorial-sized set when `Actors` is a directly configured, explicit set of untyped model values and nothing selected or observable can read the definition. It still evaluates a selected symmetry, assumptions and startup effects. Typed, mixed, nested and redirected operands keep their ordinary startup behavior.

On the labeled KVS protocol with 102 transactions, the previous validator aborted at 1,883,188 KiB under the test's address-space ceiling. The same two-state `SomeCommit` counterexample now validates on the original source in 0.01 s at 29,780 KiB. Replacing the final state or replaying the word against the unmodified transition relation fails the next-step check. The analogous 16-transaction word also validates in 0.01 s. [Exact sources, commands, address-space limit, timings and negative controls](../../conformance/reports/perf/2026-11-21-kvs-independent-replay.json).

## Match an etcd implementation log

The source-checkout tool `scripts/match-etcd-trace.py` reads the ordered NDJSON emitted by the etcd Raft trace logger. It searches for a single complete execution consistent with the selected events. The model supplies the unlogged state, including message bags, candidate votes and durable storage. An event can take several model steps. The event-specific comparisons, bootstrap policy and skip rules come from upstream `Traceetcdraft.tla`. For example, the bootstrap records determine each node's starting state, while an outgoing vote request constrains a newly added message and the sender's post-state. The result covers the fields observed by that projection. [Upstream trace specification and logger instructions](https://github.com/etcd-io/raft/tree/c51f010c851edd0dada5af41bafbf68e54617767/tla).

From the dive checkout, with the pinned `holdout-etcd-raft` corpus fetched and `dive` on the path:

```sh
raft="${DIVE_CACHE_DIR:-$HOME/.cache/dive}/git/holdout-etcd-raft/c51f010c851edd0dada5af41bafbf68e54617767/tla"
python3 scripts/match-etcd-trace.py "$raft" "$raft/example.ndjson" --prefix 81 --out witness
dive validate-trace witness/EventMatch.tla --config witness/EventMatch.cfg --trace witness/events.json --fp 0 --seed 0 --output json
dive validate-trace witness/RaftBehavior.tla --config witness/RaftBehavior.cfg --trace witness/behavior.json --fp 0 --seed 0 --output json
```

`--out` accepts a new directory and saves both complete words and their model inputs after both replays succeed. Omit it for just the JSON result. With `--prefix N` the tool consumes exactly N trace events and reports `scope: prefix`. Without the flag it reads the whole file. The current bounds are 512 trace events, 64 KiB per NDJSON line and 4 MiB of input. An oversized history or a request for more events than the file contains returns `unsupported`. Captures must start at bootstrap. A standalone suffix cannot supply the state inherited from omitted events.

| JSON result | Exit | Meaning |
|---|---:|---|
| `matched` | 0 | A complete word consumed the requested events. Independent replay checked the full event relation, then checked the Raft states under the upstream Init and stuttering NextDynamic relation. |
| `no-completion` | 1 | The exact search exhausted all legal completions of this event sequence under the pinned trace projection. |
| `unsupported` | 3 | A source digest, input feature, checker operation or replay failed admission. |
| `inconclusive` | 5 | A time, memory or state limit stopped search or a replay timed out. |

The tool checks the three upstream source digests before building either input. It embeds the selected log as a TLA+ literal, evaluates the pure server-set expression directly, removes progress printing and searches for the first cursor past the requested events. Core uses exact state identity over the full state and cursor. Independent replay first verifies that witness, then drops the two log cursors and validates every remaining Raft transition against the original `etcdraft.tla`, including permitted stutters. This answers finite history compatibility. The upstream Raft safety invariants, temporal properties and behaviors outside the log require their own checks.

The first 512 events of upstream's 4,888-line log matched with **532 full Raft states**. Changing the first outgoing vote from term two to term three, including its sender's reported term, exhausted all 77 reachable matching states. Inserting a second election immediately before that same vote made it match. A 20-state search limit returned `inconclusive`; changing the saved pending-message bag failed independent replay. Repeat the controls with `python3 scripts/test-match-etcd-trace.py --source "$raft" --dive /path/to/dive`. [Inputs, controls, elapsed time and peak memory](../../conformance/reports/perf/2026-11-22-etcd-event-histories.json).

## Match a Microsoft CCF consistency history

Use the [pinned CCF sources](https://github.com/microsoft/CCF/tree/4ef031c6fb844e58baa820937bc1b65b4533a062/tla/consistency)
with the source-checkout command below. It accepts the released
`TraceMultiNodeReads.tla`, its CFG and an ordered NDJSON history.

```sh
python3 scripts/match-ccf-trace.py CCF/tla/consistency \
  CCF/tla/consistency/traces/rollback_same_seqno.ndjson \
  --dive /path/to/dive --out ccf-replay
```

`matched` means one complete word consumes every observation and independently
replays against both the observation relation and the full CCF protocol. The
word includes unobserved fields and each ledger backfill and election step.
The original TLC CFG checks `TraceMatched`, `MNRSpec` and the
`TraceMatchedNonTrivially` postcondition using TLC's queue and exit behavior.
The [pinned measurements](../../conformance/reports/perf/2026-11-22-ccf-histories.json)
record those runs and the complete Dive witnesses.

`no-completion` reports the first incompatible observation after an exact
search exhausts every matching path. `--max-states` caps each exact search and
`--seconds` bounds the search and both replays. A cutoff returns `inconclusive`.
An unrecognized source or unsupported input returns `unsupported`.

The adapter reads the history supplied on the command line and binds its
records as values in the replay models. These models have no host file or
environment effects. The `--out` directory contains both words and their
replay inputs for standalone `dive validate-trace`.

### Check every CCF observation completion

Add `--refinement` to check the configured `MNRSpec` on the original
observation relation before intersecting it with the protocol. The existing
`result` still describes whether one complete matching execution exists.
`refinement.result` separately reports `refines`, `violation`, `inconclusive`,
or `unsupported`. A known incompatibility in either check exits with status 1
when both checks ran to a decision. A stop or refusal takes precedence.

The refinement graph includes every `TraceInit` state and all `TraceNext`
edges available before the observation cursor passes the end of the log.
Backfill steps can leave the cursor unchanged. Protocol comparisons retain
all source variables except the observation cursor. Implicit stuttering
projects to a valid protocol stutter, including at the terminal boundary.
The check does not run TLC's configured early exit, queue statistics or
postcondition. On a violation, the exact checker reports the first offending
step in its breadth-first traversal. Standalone replay must accept the
complete observation prefix and independently reject the projected protocol
prefix at that same transition or initial row. `--out` saves both prefixes.
[Four histories and independent controls](../../conformance/reports/perf/2026-11-22-ccf-observation-refinement.json).

## Simulation samples

For a finite simulation word, add `--sample`. This checks Init, Next and all
configured finite safety obligations on the rows (constraints, invariants and
implied initial and action properties), and the report says
`validation_goal: "sample"`. A plain Behavior validation checks only the
relation. A sample may also end in `deadlock`: every successor of the last
state must then fall outside the `CONSTRAINT`s and `ACTION_CONSTRAINT`s,
and must still satisfy the invariants and `[][A]_v` properties, which TLC's
simulator checks on a successor before the constraints exclude it.
A sample that ends in `terminal` stopped before its depth at such a state
while deadlock checking was off, where TLC's simulator also ends the trace;
it is checked the same way, and is invalid if the model checks for deadlock.
Outside sampling, a `terminal` word's last state must have no successor at
all. Other endings are rejected, and unproved projections refuse. A valid sample
claims only its finite obligations: configured temporal properties and fairness
constrain infinite behaviors, which a finite sample does not have, and
simulation refutes a temporal property only with a lasso or a `bad-prefix`
word. A valid sample proves neither exhaustive safety nor liveness. Rust callers use
`SpecModel::try_validate_sample`, or `Session::read_sampled` and
`Session::read_sampled_deadlock` (which also takes `terminal` words).

## Trace format versions

A counterexample is a JSON document with `"format": "dive-trace"` and a
`version` set by how the trace ends:

| Version | Ending | Section |
| ---: | --- | --- |
| 1 | Invariant, action-property and liveness violations, deadlock, and the error endpoints `next-before-successor`, `next-ordered-terminal`, `tableau-successor` and temporal state rows | [Error endpoints](#error-endpoints) |
| 2 | `invariant-error`: an error while evaluating a named invariant | [Named invariant errors](#named-invariant-errors) |
| 3 | A partial terminal candidate: a Next step that leaves variables unassigned, or an incomplete Init | [Partial candidates](#partial-candidates) |
| 4 | `candidate-ordered-terminal`: an error on a generated candidate | [Candidate errors](#candidate-errors) |
| 5 | `temporal-source-row`: an error in a temporal property's source row | [Temporal source-row errors](#temporal-source-row-errors) |
| 6 | `view-source-terminal`: an error while evaluating VIEW | [VIEW errors](reports-and-errors.md#view-errors) |
| 7 | `bad-prefix`: a finite refutation of a temporal property | [Bad prefixes](#bad-prefixes) |
| 8 | `terminal`: a sample that stopped at a state with no admitted successor, deadlock checking off | [Simulation samples](#simulation-samples) |
| 9 | `temporal-initial-state`: an error in a temporal property's state predicate on an initial state | [Error endpoints](#error-endpoints) |
| 10 | A `lasso` with a `shift`: a loop that grows every sequence of one variable on each pass | [Shifted lassos](#shifted-lassos) |
| 11 | `evaluation-error`: an error of a named place in the last state, whatever the order of the search | [Error endpoints](#error-endpoints) |

Each ending has exactly one version, and a document may not be relabeled with
another. Readers accept every version in the table and fail closed on an unknown version or
ending. Tags, endings and loop indexing follow the
[compatibility policy](reports-and-errors.md#report-compatibility).

An integer up to 2^53 in magnitude is a JSON number. A larger one is written
`{"int": "9007199254740993"}`, because many JSON readers hold numbers as
doubles and would round it. The digits are canonical (no leading zero, not
`-0`). Readers take either form, and take a bare
integer anywhere in the 64-bit range, as dive 0.2 wrote it.

Validation of an error ending re-runs the real evaluation on fresh runtimes:
the claimed source and codes are hints to confirm, never instructions about
what to evaluate. Use the fallible Rust entry points for these endings (see
[Rust APIs](#rust-apis)); the legacy infallible ones refuse them.

## Endings

### Bad prefixes

`{"kind": "bad-prefix", "name": P}` claims that every infinite behavior that
starts with the trace's states violates the configured property `P`, as
`(x = 0) => [](x < 3)` is violated by any behavior starting `x = 0, 1, 2, 3`.
Simulation reports these words (`dive simulate`). The validator checks every
state and step as for an invariant ending (Init, Next, constraints,
invariants, implied initial and action properties), then evaluates `P` on the
finite word in three-valued logic: state predicates are known at every
state, an action is unknown on the step out of the last state, and `[]`,
`<>`, `~>`, `WF` and `SF` see an unknown future after it. The word is valid
only if `P` is definitely false at its first state. A property such as
`<>Q` or `[]<>Q` can never be refuted this way.

### Properties without an answer

A `lasso` or `stuttering` word lists in `properties` every temporal property
that is false on it. When a part of another property has no value on the word,
dive refuses a part of it, or the run reached a limit before it was evaluated, `dive check` adds

```json
"unevaluated": ["Q"]
```

at version 12. The validator confirms the word and the properties it names. It
does not rely on the list: it evaluates `Q` on the word itself, and a note says
whether `Q` is false there too, holds, or has no value. That leaves the verdict
on the trace as it is. After a time limit this evaluation can take long, as
`dive validate-trace` has none. Each name must be a
temporal property of the configuration that is not in `properties`, and a false
property in neither list invalidates the trace.

A claim stands when a part of the property has no value on the word but does not
matter: `~([]<>(n = 0) \/ []<>(1 \div n = 0))` is false where `n` stays 0. A note
then gives the position of the part. Where the answer depends on the part, the
validator refuses the trace as `unsupported`.

The action of `WF_v(A)` or `SF_v(A)` can have no value too, in the property or in
the specification. The validator then takes each step of `A`, and whether `A` is
enabled in each state, as true and as false.

### Shifted lassos

Under a `VIEW` that drops the common prefix of a function of sequences (a
replicated log), a liveness counterexample can loop through states that
differ only in that prefix. Such a word adds

```json
"shift": {"variable": "cLogs", "prefix": {"seq": ["v"]}}
```

to a `lasso` ending, at version 10. Let `q` be the longest common prefix of
every sequence of `cLogs` in the loop's states. The last state's successor is
the `back_to` state with `prefix` inserted after `q` in each sequence, and the
behavior repeats the loop with one more copy of `prefix` on every pass.

The validator checks the closing step like any other step. It then proves,
for every prefix built from the word's letters, that each loop step is a Next
step and keeps every invariant, `CONSTRAINT`, `ACTION_CONSTRAINT` and action
property, and that every atom, action, `ENABLED` and subscript comparison of
the temporal properties has the same value on every pass as on the word.
Anything that reads the prefix itself, such as `Len(cLogs[s]) > 5` or
`TLCGet("level")`, refuses.

### Named invariant errors

An invariant evaluation error carries `kind: "invariant-error"`, the configured
`name` and the underlying error's `ec`, for example `TLC_VALUE_ASSERT_FAILED`.
The check report normally uses the deciding class
`TLC_INVARIANT_EVALUATION_FAILED` (2111) and TLC exit 76. The validator must
reproduce the cause at the named invariant after all earlier states and
earlier invariants pass. A wrong name or cause, an absent error or an earlier
failure makes the claim invalid; a false Boolean invariant is not an
evaluation error.

```json
{"format":"dive-trace","version":2,"variables":["x"],"states":[{"action":null,"values":{"x":0}},{"action":null,"values":{"x":1}},{"action":null,"values":{"x":2}}],"ending":{"kind":"invariant-error","name":"Inv","ec":"TLC_VALUE_ASSERT_FAILED"}}
```

This ending requires version 2. A later diagnostic replay can hit a different
error, so the report's deciding code (for example `TLC_NESTED_EXPRESSION`,
2103, after a first report of 2111, or the underlying cause's own code) can
differ from the trace. The trace keeps the original invariant and cause, and
validation proves that claim only, not the later class or counts.

When `dive check` cannot verify the later class (`tlc.verified: false`), it
still publishes the named word, which validates. A word the validator cannot
check is withheld, with the reason in the report's notes.

An initial receiver error keeps `counterexample` null and puts its one-state
word at `diagnostic_witness.trace`, still version 2 with the invariant name and
`GENERAL` cause. Validating it proves that cause, not the fingerprint wrapper
2147 or first report 2102. To confirm those, reconstruct the first Init
emission and invariant with `SpecModel::initial_invariant_class`.

### Constraints on the last state

For a named invariant violation or evaluation error, or a named initial or
action property violation, the last state may be outside `CONSTRAINT`, or its
step outside `ACTION_CONSTRAINT`. Every earlier state and step must satisfy
them. Constraints are evaluated in order and stop at the first false one; an
evaluation error or non-Boolean result invalidates a claim to a later failure.
An anonymous error ending cannot stand in for a named invariant error.

### Error endpoints

An evaluation error can end with `kind: "error"` and an `endpoint` naming its
stage and source:

- `next-before-successor`: an error in Next before the first candidate. Replay
  runs the configured actions in order and must hit the claimed code and source
  before any complete or partial successor. Emitting a candidate first refuses;
  finishing without an error invalidates the claim.
- `next-ordered-terminal`: also carries `reported` and `deciding` codes, which
  replay confirms by running the per-action diagnostic sequence. Exact
  assertion 2132 also needs this.
- `evaluation-error` (version 11): the plain claim, with a `place`. It holds
  when every step of the trace is valid and evaluating that place in the last
  state raises the claimed code at the claimed source. The places are `next` (a
  step of Next from that state), `constraint`, `action-constraint` and
  `action-property` (on the step into it), `view` (the
  `VIEW` of a state that Next generates from it and the constraints admit),
  `temporal-state` (a state predicate of a temporal property, or the `ENABLED`
  of a fairness condition) and `temporal-step` (an action of either on the step
  into it, which may leave the state unchanged). A
  constraint counts only if the ones before it are true. A temporal part counts
  only if a property needs its value on this behavior: the right side of
  `(n = 9) => <>P` does not count where `n` starts at 0. The claim says nothing about which error a
  search meets first, so it needs no replay of the search and has no limit on
  states, variables or values; `VIEW` and `SYMMETRY` take no part in it, and
  temporal properties only at the two temporal places. An error with another code or source invalidates it. An
  action with side effects refuses. `dive check` writes this form where the
  ordered forms refuse.
- A temporal state-row error reports its stage and source; see
  [errors on a source row](temporal.md#errors-on-a-source-row).
- `temporal-initial-state` (version 9): a one-state word whose state is an
  initial state on which the `S` of a property `<>S` fails. The validator
  checks that Init produces the state and that the first such property to
  fail there raises the claimed class at the claimed source. The state may
  violate an invariant, since TLC evaluates the property on it first; see
  [errors on an initial state](temporal.md#errors-on-an-initial-state).

```json
{"kind":"error","ec":"TLC_MODULE_DIVISION_BY_ZERO","endpoint":{"stage":"next-before-successor","source":{"module":"M","start":40,"end":49,"instance":null}}}
```

These words are version 1. An endpoint is not a lasso, violation, count or
completion proof, and a generic error without one is `unsupported`. Earlier
complete candidates get the usual completeness, constraint, fingerprint and
safety checks. These refuse by name: unknown newness or alias history, raw or
symbolic fingerprints, `VIEW`, symmetry, temporal obligations, random draws,
and nested, effectful or non-TLA composition. Pure bounded composition in
`tla` mode can reconstruct the source error.

Replay of an error evaluates the arguments of `Print`, `PrintT` and `TLCSet`
of an integer register, and writes nothing. For example, `Print(1 \div 0, TRUE)`
fails while evaluating its argument, and the validator confirms the division
error and its source. An action that calls such an operator through an operator
argument or an `INSTANCE` with substitutions refuses by name.

When a disjunct emits a successor before another disjunct fails, the checker
may need to know whether that successor is new to decide which invariants
to check. For a pure ordered Next error, the validator can reconstruct this
history from one initial state. It checks earlier successors, including
those outside the trace, and confirms the error at the claimed source during
both ordinary and diagnostic evaluation. This replay admits up to 64 state
keys and 256 emissions with bounded scalar, tuple, record or function fields.
Without a run fingerprint setting it requires the same admission decisions
for every supported fingerprint polynomial. A collision, an unknown setting
or a history beyond these bounds leaves the earlier refusal in place.

### Partial candidates

A Next action that leaves variables unassigned ends with a version-3 partial
descriptor. `states` holds only the complete prefix; the ending names the
assigned values, the unassigned variables (together they cover every variable)
and the generating source. Logical `length` counts the partial candidate:
`ErNextIncomplete` has three complete rows plus a partial `x = 3` with `y`
unassigned, so length four. Use `logical_length()` rather than counting rows.

```sh
dive check crates/dive-api/tests/fixtures/checker/errors/specs/ErNextIncomplete/ErNextIncomplete.tla --workers 1 --seed 0 --fp 0 --output json > partial-result.json
# The incomplete successor exits 75; keep the report.
python3 -c 'import json; r=json.load(open("partial-result.json")); json.dump(r["counterexample"]["trace"], open("partial-trace.json", "w"))'
dive validate-trace crates/dive-api/tests/fixtures/checker/errors/specs/ErNextIncomplete/ErNextIncomplete.tla --trace partial-trace.json --seed 0 --fp 0 --output json
```

From a source checkout, this replays the prefix with every constraint,
invariant and implied safety property, then the generator, which must produce
the same first incomplete candidate. Earlier complete candidates get the same
ordered checks; `RoActions` and `SplitThrows` are examples. A resource or
control failure returns no completed validation report.

Where the validator cannot replay the order of the search, the descriptor
validates when Next generates this incomplete candidate from the last complete
row at all, from the claimed source and with the claimed values. This has no
limit on states or values. Temporal properties take no part in it, as for a
`Next` error
([D-053](../tlc-differences.md#d-053-a-later-next-error-under-a-temporal-property)).

An incomplete Init keeps `counterexample` null and gives an `error_witness`
instead; extract that in the example above and use `ErInitIncomplete`. Its
error exits 255, and the version-3 word has no complete rows, logical length
one and `init-partial-state` with `TLC_INITIAL_STATE`. Later Init candidates
that need global newness refuse. `TLCGet("level")` is 1 in initial candidate
checks and 0 while Init generates; action checks use their predecessor's level.
A primed `TLCGet("level")` refuses the validation.

### Candidate errors

An error on a generated candidate ends with version 4 and a
`candidate-ordered-terminal` endpoint carrying `site`, `source`, `reported`
and `deciding` codes. The last complete row is the candidate itself, not the
state whose expansion failed. Sites are `constraint`, `action-constraint` and
`implied-action`. Replay must find the same first error on the same candidate
and run the diagnostic checks to confirm the deciding code. `VIEW`, unknown
newness or alias history, a named role that returns a non-Boolean, raw
fingerprints and executed effects refuse. An expression such as `[A]_e` whose
inner action is not Boolean raises a source error that replay can confirm
(the `ErPropNonBool` control). The witness proves no BFS counts.

### Temporal source-row errors

An error in a temporal property's source row after Next ends with version 5 and
a `temporal-source-row` endpoint (`module`, byte `start` and `end`, nullable
`instance`); `ec` names the underlying error. The last complete row is the
failing source. Replay enumerates Next and its candidate checks, confirms that
the source's only successor is itself, runs the temporal checks in order and
derives GENERAL (1000), exit 255. The word has one state and exactly one Init
emission; longer prefixes, several Init emissions, other targets and reached
tableau work refuse. No lasso or property violation is claimed.

### Tableau successor errors

When the only temporal property is `<>Q` with a state predicate `Q` and the
specification has no fairness, TLC checks `~Q` on every successor of a state
it expands, after Next has generated them all. dive reports the `Next` error
it reaches instead
([D-053](../tlc-differences.md#d-053-a-later-next-error-under-a-temporal-property)),
but validates TLC's report of such an error. An error there ends with
version 1 and a `tableau-successor` endpoint (`module`, byte `start` and
`end`, nullable `instance`); `ec` is `TLC_MODULE_DIVISION_BY_ZERO` or
`TLC_MODULE_EVALUATING`. The last state is the expanded state, not the
successor. Replay checks the word as a finite prefix and then, on a fresh
runtime:

- `Q` is false on every state of the word, so the last state carries the
  tableau node;
- Next generates the successors of every state without an error, and `Q`
  evaluates on every successor of the earlier states;
- every successor of the last state satisfies the invariants and implied
  actions;
- on those successors `Q` either evaluates or raises the claimed error at the
  claimed source, and at least one raises it.

TLC visits the successors in hash order, so a different error on another
successor refuses. `TLCGet` in `Q` or Next, random or other effects,
constants in `Q`, `VIEW`, `SYMMETRY`, `CONSTRAINT` and `ACTION_CONSTRAINT`
refuse. No lasso or property violation is claimed.

## TLC-profile names and randomness

Under `--compat=tlc`, strings and model values compare in the order TLC first
saw them. The validator knows that order for every name created while the
model binds. If reading or checking the trace creates another name (a string
the specification never mentions, or one that `ToString` or `Tail` builds),
the result is `unsupported: runtime string encounter order`. Replay in this
profile also accepts bounded tuple-valued variables, tuple sequence calls and
finite tuple stacks owned by a process; arbitrary states and general saved
stack histories refuse.

Randomness with `VIEW` or `SYMMETRY` refuses before binding, even in unused
definitions, untaken branches or configuration-selected operators. The one
random Init supported is a single variable with `x = RandomElement(S)`, where
`S` is a nonempty interval or a stored finite scalar set of at most 65,536
entries. This checks that the witness is in the domain, not that a seed
produced it: for `RandomElement(1..1000000)` with `Inv == x<0`, both 730968 and
777 are valid initial witnesses, 1000001 is outside Init, and an in-domain
value whose claimed ending is true is invalid.  Compound or lazy sets, empty, non-set or infinite domains, multiple
variables, conditional or wrapped draws, random Next, `VIEW` or properties,
and startup random definitions refuse. A function-valued non-set domain keeps
EC2176.

## Registers and startup

Integer and named registers work during constant binding and `ASSUME`s. If
Init reads registers, the validator builds a single candidate in source order
from conjunctions, definitions and `INSTANCE` expansion, variable equalities on
constants or already set variables, and Boolean filters, then compares it with
the first state. Disjunctions, quantified or membership assignments and
unresolved reads refuse. An Init that reads no register is checked on the first
state, whatever an `ASSUME` wrote. A register read after Init refuses, including in
initial invariants and constraints, because other states may have changed the
registers. `TLCSet` of an integer register is evaluated there and writes
nothing; a named register refuses. Validation never reads or writes the caller's registers.

```tla
ASSUME TLCSet(1,42)
Init == x=0 /\ TLCGet(1)=42
Next == x'=x+1
```

A behavior starting at `x=0` validates against this. `Print` and `PrintT` keep
their errors and return values during replay, but their output is discarded.
Wall-clock and host I/O, exit or pause, live counters and system properties
refuse when executed. `TLCGet("config")` reads the supplied seed and
fingerprint, and is available after constant binding and before `ASSUME`s.

## Language notes

- Init predicates are replayed as generators, so empty product and record
  branches produce no states. Replay stops at a matching emission; exhausting
  Init without one invalidates the trace.
- Lazy arguments and functions use the evaluator's caching, as TLC's
  `LazyValue` does. An `ENABLED` query can use `SelectSeq` callbacks that read
  primed data through an `INSTANCE`, keeping the hidden-variable cutoff when
  inner and outer variables share a name. Effectful callbacks refuse.
- Before entering an `INSTANCE ... WITH` substitution, the validator refuses a
  binding from another model or one not marked pure.
- Action composition (`A \cdot B`) validates in `tla` mode when neither
  operand, nor any lazy value or operator they capture, has an effect, an
  `ENABLED` or a temporal operator (a configured `<-` target with an effect
  refuses too), every first-stage state is complete and each intermediate has
  at most one complete tail successor. Operands may use `EXCEPT`, function
  constructors, `CHOOSE` and `LET`; a definition or argument that reads a
  variable is read in the intermediate state in the second operand, as
  substitution requires. `(x'=1) \cdot (x'=2)`
  accepts the edge from `x=0` to `x=2` and rejects `x=9`. Fairness compares
  the original and final states, so `(x'=1) \cdot (x'=0)` from `x=0` has a
  successor but no nonstuttering one, and weak and strong fairness hold on the
  `x=0` stuttering word. TLC's experimental implementation differs
  ([D-022](../tlc-differences.md#d-022-action-composition-works-by-default-with-its-tla-meaning)).
  Modes `off` and `tlc`, nested composition, partial rows, several tail
  successors, effects and preassigned variables refuse. The runnable sources
  and TLC facts are in `crates/dive-trace/tests/fixtures/composition/`; run
  `cargo test -p dive-trace --test composition --locked`.

## Rust APIs

Validate your own observed state sequence:

```rust
use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use serde_json::json;

let source = "---- MODULE Steps ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====\n";
let model = SpecModel::from_source("Steps.tla", source,
    "INIT Init\nNEXT Next\n", &TraceOptions::default())?;
let trace = TraceDoc::behavior(vec![json!({"x": 0}), json!({"x": 1})])?;
let result = model.validate(&trace);
assert_eq!(result.validation, Validation::Valid);
```

Call it from a function that returns `Result`, with `serde_json` as a
dependency. `Behavior` checks the supplied finite execution, not an invariant
counterexample or an exhaustive proof.

- For error endings, use `SpecModel::try_validate` or `try_read`, or the
  fallible or controlled `dive_trace::Session` entry points (`Session::try_read`,
  `read_controlled`). Resource, interruption and execution failures return no
  validation report. `dive validate-trace` uses the fallible path: an aborted
  run reports `validation_completed: false` and an `error` with phase and
  progress but no `result`, and exits 3, 5 or 4 for a resource, interruption or
  internal failure.
- `dive_trace::validate(&model, &trace)` and
  `validate_doc(&model, &document, &model_values)` take no random replay
  token, and raw bound-model validation refuses every executed draw and
  register read.
- `dive_trace::validate_controlled` takes a `dive_eval::HostControl` and returns
  `Result<Report, ValidationRunError>`. An interrupted check returns a typed
  interruption with its progress, never a result. The scope restores the
  caller's host on return or unwind and refuses a registration from another
  thread. It adds no resource policy to the legacy functions; binding,
  `ASSUME`, value operations and document encoding are not interruptible.
  Keep the `dive_eval::RECOMMENDED_STACK` thread size.

### Negative controls

`SpecModel::controls` and `SpecModel::mutants` build altered traces that must
be invalid, and require a known shortest BFS counterexample. For simulation,
DFID, multi-worker or liveness words, use `controls_with_mode` or
`mutants_with_mode` with `ControlMode::Counterexample`, which keeps
changed-value, truncated-claim, changed-claim and false-label controls and
drops the distance-based ones, since a shorter or reordered word may also be
valid. `ControlMode::ShortestBfs` adds drop-state, drop-first and swap
controls. Every mutant must be invalid both directly and after a document
round trip; a valid or unsupported mutant is a control failure, and an empty
suite counts for nothing. Random redraw mutations are not available.

In the `mode-controls` fixture, simulation visits `0, 1, 4, 2, 3` while BFS
visits `0, 2, 3`, so dropping `4` leaves another valid counterexample and is not
a negative control for that simulation. From a source checkout:

```sh
cargo test -p dive-api --test traces --locked trace_control_modes::
```

See the `dive_api::trace` API documentation and the
[temporal contract](../temporal-api.md).
