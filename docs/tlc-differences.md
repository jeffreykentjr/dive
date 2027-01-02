# Where dive differs from TLC, and why

dive is checked continuously against the pinned Java tools (SANY and TLC). Each
entry below is a place where dive's default gives a different answer from TLC,
or the same answer by a different path, with a minimal example, what TLC does,
what dive does and how to get TLC's behavior.

`--compat=tlc` (or `DIVE_COMPAT=tlc`) selects TLC's behavior where dive
implements it. The [compat gaps](#compat-gaps) list where it does not;
unsupported features refuse by name. Each default difference has a stable
`D-NNN` entry. The terse [registry](divergences.md) holds the evidence and
tests for every entry.

## Compat gaps

These are the known places where `dive check Spec.tla --compat=tlc` does not
reproduce TLC:

- TLC's construction and normalization history: construction errors,
  `RvMemNorm` replay and Next-side lazy-function fingerprint wrappers.
- Function-set diagnostics can name incomparable operands in a different order
  after canonical function construction, for example on an enumerated domain.
- Random operators need a supported draw placement and a replayable stream;
  dive does not match TLC's draw order in general, including with VIEW.
  Simulation draws `Init` per trace and never reports a deadlock on one draw
  ([D-044](#d-044-randomelement-in-simulation)).
- Simulation's `num` (`--traces`) is a total, not a per-worker count, so
  `TLCGet("config").traces` is that total, and -1 for an unbounded run, where
  TLC at `-workers W` reports `W` times `num` and `-W`
  ([D-045](#d-045-simulation-config-record)).
- Seeded simulation does not reproduce TLC's choice stream: for a given seed
  and aril, dive samples different traces and reports a different generated
  count than TLC (31 against 29 for `SimChoice` at seed 0, aril 0). Every
  sampled trace is still validated independently.
- A later `Next` error under a temporal property is reported only when the
  erroring state is the only state outside Init and every temporal formula
  evaluates there and on each initial state; otherwise it refuses by name,
  because TLC may report another error first
  ([D-053](#d-053-a-later-next-error-under-a-temporal-property)).
- A temporal property that reaches a primed variable through a recursive
  operator, where the configuration replaces an operator by an action, can end
  with another exit code: `[]P` and `<>P` with 255 where TLC never reads the
  prime and exits 0 or 13, and `[]<>P` with 0 or 13 where TLC reads it and
  exits 255.
- When two temporal properties have an evaluation error, dive can report the
  error of a `[]P` (exit 75 or 76) where TLC reports the other one (exit 255).
- An error in a step property `[][A]_v` beside a temporal property or fairness
  exits 255 or 75, the code of the error itself, in both profiles. TLC can
  exit 13 there and gives 255 or 75 once the temporal part is removed.
- A temporal property under a `VIEW` that dive cannot prove keeps the
  property's answer is checked on the full state space, with its counts, not
  on the states TLC's `VIEW` keeps
  ([D-058](#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)).
- Under a certified `VIEW`, each step between two classes keeps its own truth
  values, so a fairness action taken by only some of them is not decided by
  generation order
  ([D-059](#d-059-liveness-under-a-view-whose-steps-into-one-class-differ)).
- `WF_v(A)`, `SF_v(A)` and `ENABLED <<A>>_v` are decided, wherever
  `ENABLED` is evaluated, when `A` leaves a variable of `v` without a primed
  value and `v` is that variable or a tuple containing it; TLC stops with an
  error
  ([D-060](#d-060-enabled-of-a-subscripted-action-that-leaves-a-primed-variable-free)).
- Temporal checking uses dive's own schedule and validated counterexamples;
  TLC's `-lncheck off` and `-lncheck final` behavior is not reproduced.
- A property such as `~(\A i \in {} : []TRUE)` is checked, where TLC stops at
  start-up with error 2214 and exit 255
  ([D-048](#d-048-temporal-formulas-tlc-refuses-at-start-up)).
- A model with a temporal property or a fairness condition that has no value in
  some state, and also a deadlock, a violation or a failed `ASSUME`, can end
  with that other fault where TLC reports the evaluation error
  ([D-076](#d-076-two-faults-one-in-a-temporal-property)).
- A safety-only temporal property ends with a validated finite prefix, exit
  12, as in TLC, but at dive's own stop, so the trace length can differ. On a
  model larger than 4096 states the stop can come at a later level than
  TLC's, with larger counts, and a safety error found in between is reported
  in place of the property ([D-055](#d-055-early-stop-on-a-safety-only-property)).
- After an invariant fails to evaluate on an initial state, TLC can report
  every initial state as generated; dive reports the states generated up to
  the error ([D-056](#d-056-counts-at-an-initial-invariant-error)).
- When that error is raised inside a tuple, record or function value, TLC
  reports `TLC_FINGERPRINT_EXCEPTION` (2147); dive reports its general class,
  `TLC_NESTED_EXPRESSION` (2103), with TLC's message, state and exit
  ([D-061](#d-061-general-class-at-an-initial-invariant-error)).
- When an invariant fails to evaluate in a later state, dive reports the first
  error its search met. `tlc.verified` is false where dive has not proved that
  TLC prints the same class
  ([D-061](#d-061-general-class-at-an-initial-invariant-error)).
- `Cardinality` of a set that holds values of different shapes, such as
  `{<<1, TRUE>>, <<1, 3>>}`, refuses by name, where TLC's checked comparison
  may fail or answer by its asymmetric rules; TLC stops with an evaluation
  error. The controls are `LiteralNormalizationError` and
  `TupleLaterFieldError` in `literal-set-history-primary`.
- In simulation, `TLCGet("diameter")` numbers the traces of the whole run,
  where TLC numbers each worker's; `TLCSet("exit", TRUE)` is reported as a
  stop, where TLC reports success; and `TLCGet("duration")` is read only in
  the condition of `TLCSet("exit", ...)`
  ([D-057](#d-057-stop-requests-in-simulation)).
- Simulation checks a property's initial predicate on every initial state,
  where TLC's `-simulate` does not
  ([D-036](#d-036-simulation-checks-implied-initial-properties)).
- `--action-composition=tlc` (also `-Dtlc2.tool.impl.Tool.cdot=true`) runs
  `A \cdot B` with its TLA+ meaning, as the default profile does
  ([D-022](#d-022-action-composition-works-by-default-with-its-tla-meaning)),
  and reports `options.action_composition` as `tla` with
  `action_composition_requested: "tlc"`. TLC's intermediate states are not
  counted as generated, so `FiniteMonotonic/MCCRDT` generates 900,001 states
  where TLC generates 1,350,001, and `MCReplicatedLog` 11,617 where TLC
  generates 17,425, with the same verdict, distinct states and depth.
  Compositions TLC's algorithm distorts refuse by name.
- A temporal property with `SYMMETRY` is checked on the unreduced state
  space, as in the default profile
  ([D-005](#d-005-symmetry-with-liveness-uses-the-full-state-space)), where TLC
  checks the symmetry-reduced graph, which can miss or invent liveness
  violations. The verdict is exact; the counts are those of TLC run without
  `SYMMETRY`, so `KeyValueStore/MCKVsnap` reports 189,664 distinct and 365,596
  generated states where TLC reports 32,293 and 63,082, both at depth 13.
  `--symmetry-liveness=tlc` refuses by name.
- `JavaTime` is one value for the whole run, as in the default profile;
  TLC reads the clock at every evaluation
  ([D-054](#d-054-one-javatime-per-run)).
- Initial states with string values can be explored in a different order
  from TLC's, so the counts and depth at a stop can differ: with
  `Init == x \in {"b", "a"}` and `Next == x = "b" /\ x' = "c"`, TLC finds the
  deadlock at `"a"` after 2 distinct and 2 generated states at depth 1, and
  `--compat=tlc` after 3, 3 and depth 2 (the default profile agrees
  with TLC here).
- PlusCal rejects a call followed by a goto to an unknown label, which TLC's
  translator accepts (`CallGoto`).
- Multi-worker results equal the one-worker result; TLC's multi-worker queue
  order is not reproduced (Hanoi with `Bits` counts and depth).
- These refuse by name: bounded final temporal checking
  (`--lncheck final --lasso short`, and `dive tlc -lncheck final`);
  multi-worker liveness whose violated names are known only at run time;
  finite simulation and DFID that reach register effects, DFID that reaches a
  `Randomization` operator, `RandomSubsetSet`, and draws in simulation that one draw cannot
  decide ([D-044](#d-044-randomelement-in-simulation)); source and TLC logical coverage (`--source-coverage`,
  `--coverage 0`, `dive tlc -coverage 0`); external inputs (`--allow-io`); and
  recovery of a checkpoint archive in an older pre-release format.
- Boolean recursive predicate guards keep their
  [D-029](#d-029-predicate-witness-counts) successor counts under
  `--compat=tlc`. `byzpaxos/VoteProof` succeeds with TLC's 6962 distinct
  states and depth 14 but generates 27727 states instead of TLC's 318877.
- `x' \in S` over a lazily represented `S` enumerates the normalized set
  under `--compat=tlc` too, as the default profile does
  ([D-028](#d-028-canonical-finite-sets)), wherever TLC's enumeration could
  list an element twice or out of normalized order, or Core cannot follow the
  set through an operator application, `LET`, recursive definition or start-up
  value. Which enumeration TLC walks depends on whether it has already
  compared, sized or fingerprinted the same set object, so its states
  generated can be higher and its first successor another one: `NxInLazyCup`
  generates 7 states where TLC generates 10, for the same 3 distinct states
  (see [states generated](#under-consideration)). `SlidingPuzzles`,
  `SlidingPuzzles_anim`, `LeastCircularSubstring/MCLeastCircularSubstringSmall`
  and `Medium` and `LoopInvariance/MCBinarySearch` agree with TLC this way,
  counts included.

- A formal parameter forced by an earlier conjunct is still expanded when it
  is used as an action ([D-047](#d-047-forced-boolean-formals)).
  `ForcedFormal` generates 3 states instead of TLC's 2.
- A function inside an operator argument is enumerated as an action even after
  a comparison of the argument
  ([D-079](#d-079-a-function-built-inside-a-cached-argument)). `BuiltArgument`
  generates 5 states instead of TLC's 3.
- An action that applies `[f EXCEPT ![i] = v]` at `i` reads `v`
  ([D-080](#d-080-except-of-a-function-applied-as-an-action)). `ExceptApplied`
  generates 3 states instead of TLC's 5.
- `--strategy symbolic --property-proof` refuses every projected integer
  counter under `DIVE_COMPAT=tlc` ("projected integer counter n in the TLC
  profile"), including one whose values stay within TLC's 32 bits, such as
  `n' = n + 1` taken once. TLC checks such a model. The default profile proves
  it.
- Temporal `CASE` and an action-guarded temporal `IF`, which TLC rejects with
  2213 and 2214, refuse by name instead of reporting TLC's error. The `<=>`
  and `<><<A>>_v` shapes of
  [D-048](#d-048-temporal-formulas-tlc-refuses-at-start-up) do report it.

None of these gaps can produce a false verdict or weaken counterexample
validation. Where an entry below says dive matches TLC exactly, this list
still applies.

**Slower in the TLC profile.** Three Examples models take noticeably longer
with `--compat=tlc` than in the default profile:

- `EWD998ChanID_export` and `EWD998ChanID_shiviz` take about 21 s against
  1 s, and about 3x TLC's time. As TLC does, the profile evaluates every
  constant definition at start-up, including `RingOfNodes`, a `CHOOSE` over
  all 823,543 functions on seven nodes, and dive's evaluator is slower than
  TLC's on that search. The default profile evaluates it only when it is
  used, and these models never use it.
- `AllocatorImplementation` takes about 32 s against 3.6 s, and about 3x
  TLC's time, with the same counts. Under TLC's comparison rules,
  each unequal comparison of two compound values first checks that TLC could
  not fail on it, and that check accounts for about half of the work of
  labeling the liveness graph.

**Status values:**
- **not implemented:** decided, not built; the option is refused.
- **implemented:** built and tested in both profiles.
- **default:** built, and on by default.

**Kinds:**
- **Same answer, better path:** dive reaches TLC's answer in a better way, for example faster, in parallel, or deterministically.
- **Different answer:** dive's default answer can differ from TLC's, for reasons given in the entry.

---

## D-001: Parallel checking gives the same answer at any worker count

| | |
|---|---|
| **Kind** | Same answer, better path |
| **Default** | Deterministic parallel search; workers on by default |
| **TLC behavior** | `--workers 1` reproduces TLC's exact breadth-first results |
| **Status** | implemented (`dive check --workers N`). Every result is identical at every worker count and under randomized scheduling, and equals TLC's `-workers 1` result under `--compat=tlc`. Specs that depend on TLC's sequential side effects run in sequential mode and say so. |

[Distributed safety workers](user/distributed-safety.md) extend the same
ordered commit to trusted worker processes. Distribution is off by default and
in the TLC profile. It keeps results through complete-source retry; recovery
of a distributed run, temporal, storage and effect combinations are not
supported.

**What TLC does.** With more than one worker, TLC's breadth-first search is only approximately breadth-first (`tlc2/tool/TLCTrace.java`; tlaplus#883). Three things change from run to run and with the worker count:

- the number of states found before a violation;
- the reported search depth;
- the counterexample, which may not be the shortest.

Measured on the pinned TLC, on one spec with a safety violation:

| Workers | States explored when the violation was found | Counterexample length |
|---|---|---|
| 1 | 63,251 | 46 |
| 8 (three runs) | 64,416; 67,497; 65,409 | 46 |

On Examples `DieHard` with 4 workers, TLC reports depth 9 for a 7-state counterexample. The pinned TLC also has an upstream multi-worker race (tlaplus#1445) that can produce bogus states. So the only TLC results you can fully trust are single-worker ones, which are slow.

**What dive does.** Any worker count gives the same verdict, the same state counts, the same depth and the same shortest counterexample as TLC's single-worker run, at the speed of parallel checking.

dive explores one breadth-first level at a time. Workers expand states in parallel, but every successor carries its position in TLC's single-worker order, and when two workers find the same new state the one with the earlier position wins. The first violation, deadlock or error in that order stops the search, and the counts are computed for that point. `Print` output is buffered and released in TLC's order too.

**Sequential mode.** A few specs observe TLC's evaluation order directly, so no parallel search can reproduce them: they write TLC registers (`TLCSet`), read live counters (`TLCGet("distinct")` and friends), draw random values (TLC draws from one stream per expanded state), perform I/O, or have side effects inside lazily evaluated sets or functions. dive detects these from the source and checks them with one worker, in TLC's order. The header reads `4 worker(s) requested, 1 used` followed by the reason, and the JSON `options.workers` block has `"sequential": true` and the reason. `--sequential` forces this mode for any spec; results never change.

**Measured.** On the Examples small tier at 1, 3, 4 and 8 workers:
- **Default profile.** Every checked model gives the same results at every worker count.
- **Byte-identical JSON.** For the 60 agreeing models that run in under a minute, the JSON report (timing and thread fields aside) is byte-identical at 1, 3, 4 and 8 workers and under chaos scheduling, in both profiles.
- **`--compat=tlc`.** 70 models agree with TLC's single-worker result at every worker count. The one exception is by design: `DieHard/MCDieHardest` asserts `TLCGet("config").worker = 1`. Under `--compat=tlc` dive reports the physical worker count as TLC does ([D-011](#d-011-tlcgetconfigworker-reports-the-logical-worker-count)), so at `--workers 4` the assumption fails exactly as it does in TLC at `-workers 4`. In the default profile it reports 1 and the model agrees at every worker count.

---

## D-002: Randomness is always replayable

| | |
|---|---|
| **Kind** | Same answer, better path (reporting); different answer only when you fix a seed |
| **Default** | Fresh seed per run, as in TLC, but **the seed is always reported**; `--seed S` alone replays a run exactly, at any worker count |
| **TLC behavior** | TLC's seeding and TLC's draws, bit for bit, under `--compat=tlc` (given TLC's `-seed S` and `-fp N`) |
| **Status** | implemented in both profiles. `dive check` accepts `--seed`, always reports the seed and the fingerprint polynomial, and draws `RandomElement`, `RandomSubset` and `RandomSetOfSubsets` from the run's streams: a start-up stream for constant definitions, `ASSUME`s and `Init`, and a stream per expanded state. `RandomSubsetSet` refuses by name. The trace validator accepts a check's random step only when it can decide the draw without the search's stream position; any other random step refuses by name. |

**What TLC does.** `RandomElement`, `RandomSubset` and `RandomSetOfSubsets` draw from an unseeded random source during model checking unless you pass `-seed`. A spec that uses them can produce a different state space on every run.

| Spec | Measured on the pinned TLC |
|---|---|
| Examples `SpanningTree/SpanTreeRandom` | 1,878 / 40,460 / 65,396 / 106,664 / 240,806 distinct states across runs with identical flags |
| `RandomElement(1..1000000)` in `Init` | 599,378, then 344,064, then 43,074. With `-seed 7`: 730,700 three times |

The seed is not shown in the normal results, so a surprising run cannot easily be reproduced. Even `-seed` is not always enough:

- **`-seed` alone does not replay draws made in `Next`.** TLC draws in `Next` from a generator seeded with *the state's fingerprint* XOR the seed, and TLC picks the fingerprint polynomial at random unless you also pass `-fp`. With an action that draws `RandomElement(1..1000000)` from the state `x = 0`, three runs with `-seed 7` drew 560,481 (polynomial 71), 618,858 (55) and 37,068 (1). With `-seed 7 -fp 0` the draw is always 772,259.
- **A draw before `Init` can lose the counterexample.** TLC draws constant definitions, `ASSUME`s and `Init` from one generator. To print a counterexample it evaluates `Init` again with a reset generator, so an `ASSUME` that drew first shifts every draw of `Init`. When the violation comes from an initial state that the second evaluation no longer produces, TLC reports the violation and exits with code 12, but prints no trace at all:

  ```tla
  ASSUME PrintT(RandomElement(1..1000000))
  VARIABLES x, y
  Init == x \in {RandomElement(1..1000000), RandomElement(1..1000000)} /\ y = 0
  Next == y' = y + 1 /\ x' = x
  Inv == y < 3
  ```

  With `-seed 7` the trace is missing; with `-seed 0` it is printed. It depends on which initial state reaches the violation first.
- **A `LET` does not fix a random value.** In `Init` and in actions, TLC draws a `LET`-bound `RandomElement` again at every use, within one conjunct as well as across conjuncts, so the value printed is not the value assigned. With `Twice(y) == <<y, y>>`, this `Init`:

  ```tla
  Init == LET d == RandomElement(1..1000000) IN
          /\ PrintT(<<"init", d, Twice(d)>>)
          /\ x = d
          /\ PrintT(<<"init-x", x, d>>)
  ```

  printed `<<"init", 749170, <<348310, 348310>>>>` and then `<<"init-x", 897278, 708178>>` (with `-seed 7`, after an `ASSUME` had drawn once). A `LET` inside one expression, such as an `ASSUME`, is drawn once. An operator argument such as `y` keeps its value within one conjunct, but TLC draws it again under a bound variable and after a conjunct with several successors.

**What dive does.** dive also draws a fresh seed by default, and always reports it in both human and JSON output. `--seed S` reproduces the run exactly, at any worker count:
- each random stream depends only on the seed, a key, and how many values have been drawn from it. The key is the expanded state's fingerprint for draws in `Next`, a fixed key for constants, `ASSUME`s and `Init`, and the trace number in simulation;
- dive's state fingerprint is fixed, so the seed alone is enough;
- counterexamples are rebuilt by ordered replay from a fresh start-up stream. When draws before `Init` make that impossible, dive reports the violation without a trace, as TLC does, says why, and never invents a replacement.

The operators choose with TLC's algorithms (which element, which subset); only the source of randomness differs. A dive run that cannot be reproduced from its reported inputs is a bug.

Under `--compat=tlc`, ordinary checking reproduces TLC's choices for a fixed `-seed` and `-fp`: Java's `java.util.Random`, TLC's per-state seeding and each operator's algorithm. Next-state draws follow TLC's variable order. A `LET`-bound draw that TLC would evaluate more than once per binding refuses by name, and one it evaluates once runs ([D-050](#d-050-one-value-per-let-bound-draw)). This covers the draws, not TLC's trace printing at every random stopping point. Randomness during checking runs inline, and the report gives the worker count used.

`RandomSubset` and `RandomSetOfSubsets` in `Init` and `Next` use the same streams as `RandomElement`. Under `--compat=tlc` the thirteen models of `conformance/corpus/random-subset` give TLC's verdicts, counts and depth at `-seed 0 -fp 0`. They draw from intervals, powersets, filtered and mapped sets, unions, and function, record and product sets, in one action, in two, and under `\E`. In the default profile the counts of the eight successful draw-dependent models differ, a registered difference. A counterexample lists what each step drew under `draws`, as a simulation trace does. `dive validate-trace` evaluates each operator's arguments itself and uses a recorded value only when the operator can return it, so a draw bound by `LET` or passed to another operator validates, and a changed state fails whatever the record says. Without a usable record it tries every result of a `RandomSubset` with at most 4,096 of them and otherwise answers `unsupported`. A deadlock also lists what `Next` drew on its last state, under `ending_draws`, one list per action, and `dive validate-trace` confirms it by generating that state's successors once with those results, each place that draws keeping one result on every branch and in every action; see [counterexample traces](user/traces.md). The deadlock stays `unsupported` when one place draws two different results on the last state, as under `\E`, in a recursive definition, or when two disjuncts of `Next` draw different results through one helper operator. A draw that reaches `Init` or `Next` only through a configuration substitution (`CONSTANT Pick <- Real`, or a replaced standard operator such as `Cardinality <- Rc`) is validated as one written in the module. When `Next` calls `RandomSubset` with a negative count or `RandomElement` on an empty set, TLC exits with 75 and dive with 255; the message is TLC's. A draw in an invariant, a constraint or an implied action refuses by name, as does a draw while a temporal property's graph is captured.

**Randomness with VIEW or SYMMETRY** refuses before binding, output or search, including unused source calls and configured native aliases. Pure VIEW without randomness and per-state randomness without VIEW work. Randomness during graph capture, temporal checking and checkpoint recovery also refuses.

**Start-up-fixed randomness with temporal properties.** A zero-arity
constant-level definition such as SpanTreeRandom's
`Edges == UNION {{{n, m} : m \in RandomElement(SUBSET (Nodes \ {n}))} : n \in Nodes}`
is evaluated once at start-up, from the reported seed, and its value is kept for
the whole run, as TLC keeps it, so dive checks temporal properties on that
fixed graph. A draw while checking, including through an operator with
parameters, refuses. So does a draw in a definition that a configured
`Op <- D` or `C <- D` targets, because TLC evaluates `D`'s body at every use of
`Op` or `C`; and so does a definition whose start-up value keeps a lazy set,
such as `S == {n \in Nat : n = RandomElement(0..1)}`, because each membership
test draws again. Under `--compat=tlc` the draws are TLC's:
`SpanningTree/SpanTreeRandom` at `-seed 0` gives TLC's 79,550 distinct and
1,357,252 generated states. The default profile draws from dive's own streams,
so its counts differ (22,040 distinct and 293,361 generated at seed 0, a
registered difference). A temporal violation of such a model refuses, because
the validator does not replay start-up draws.

**Configured random calls.** This model selects a native operator through its
configuration rather than a source call:

```tla
CONSTANT C(_)
VARIABLES n, x
Init == n=0 /\ x=0
Next == n<3 /\ n'=n+1 /\ x'=C(1..100)
Inv == x # 80
```

With `CONSTANT C <- RandomElement`, TLC at `-seed 7 -fp 0 -workers 1` reports an
invariant violation after two states, and so does dive: a configured
`RandomElement` uses the same start-up and per-state streams as a direct call
and reports an inline worker count. Configured `Randomization` targets without
VIEW work the same way. Transformed, graph and recovery random paths refuse.

TLC also shows a replay limitation on this `x # 80` model: exit 12, 2 generated
and distinct states and depth 2, but it prints only the initial `x=0` state,
because its initial-predecessor fast path reuses a state object whose random
stream was already consumed. With `Inv == n<3`, TLC prints all four states
`x=0,80,94,100`. Both dive profiles refuse a random violation on the first
successor of an initial state, keeping the prefix statistics and no
counterexample, instead of claiming that a truncated trace is valid.

**Reproduce.** `crates/dive-stdlib/tests/fixtures/random/` holds TLC runs at
seeds 0, 7, −3, 1234567890123, 2^63−1 and −2^63; dive reproduces all 728 values
TLC printed and the text of all 10 error cases. `RndTraceAssume` and
`RndLetRedraw` are the two examples above. `java.util.Random` and TLC's
`RandomGenerator` match bit for bit, the first six draws of `-seed 0` reproduce
the Examples result for `SpanTreeRandom`, and dive's streams replay identically
at 1 to 8 threads and in any processing order. The tests are `tlc_random.rs`,
`java_random.rs`, `examples_random.rs` and `dive_mode.rs` in
`crates/dive-stdlib/tests/`. `TmRandom` and `TmRandomStartup` in
`crates/dive-api/tests/fixtures/checker/tlc-module/` check that checking draws
match TLC's under `--compat=tlc`, for the per-state and start-up streams.

---

## D-003: Simulation is reproducible

| | |
|---|---|
| **Kind** | Different answer only when you fix a seed |
| **Default** | Seed reported; `--seed S` replays a sample at any worker count; `--traces N` is the total |
| **TLC behavior** | Under `--compat=tlc` |
| **Status** | implemented for safety simulation without effects, at any worker count, with dive's per-trace streams in both profiles; `--compat=tlc` does not reproduce TLC's worker selection stream, and its `num` stays a total rather than per worker. `RandomElement` in Init and Next samples per trace ([D-044](#d-044-randomelement-in-simulation)); the other random operators and register effects refuse by name. |

**What TLC does.** Even with `-seed 0` and one worker, the number of states TLC generates in simulation varies between runs. On Examples `EWD840_anim` it ranged from about 267k to 271k.

TLC's simulation uses two kinds of generator, and neither is tied to the trace being generated:
- each worker chooses initial states, actions and successors with its own generator. That generator's seed is the next value of a generator seeded with `-seed` and advanced by `-aril`;
- each worker evaluates `RandomElement` and the `Randomization` operators with a generator seeded with `-seed` itself, and never reseeded, so every worker draws the same sequence of values. What a trace draws depends on which worker generated it and on what that worker generated before.

**What dive does.** The same seed gives the same simulation at any worker
count. Each trace has one stream keyed by seed and trace number, driving state
and action selection, so adding more traces leaves the earlier ones unchanged.
Workers hand finished traces over in trace order: the lowest-numbered trace
with a violation or an error decides the run, the statistics and `Print`
output are those of the traces up to it, and the kept traces are the lowest
numbers. `--workers 8` therefore reports exactly what `--workers 1` reports,
only sooner. `--traces N` counts traces in total; TLC's `num` counts them per
worker, so `-workers 4 -simulate num=10` runs 40 traces in TLC and 10 in dive,
also under `--compat=tlc`. Random operators in the spec refuse by name, as do temporal
properties and runtime effects; `crates/dive-sim/CONTRACT.md` lists every
limit. That makes simulation usable in tests and CI.

TLC's `SimulationWorker.getTrace` removes finite stuttering: at seed 0 and
aril 0, its third trace has five states although six were chosen. dive keeps
the uncompressed trace for validation and gives `tlc_states` separately for
TLC's display. A finite sample always reports `exhaustive: false` and
`model_proved: false`; a zero exit never claims the model was proved.

**Measured.** `crates/dive-sim/tests/fixtures/choice-oracle.json` holds the
pinned TLC's traces and generated counts for five seeds and two arils. dive
does not reproduce them in either profile, because it samples with its own
per-trace stream; every trace it samples for those rows validates
independently. Thirteen more probes compare error classes, exits and counts,
including TLC's 2112 for an action property checked before a constraint. The
receipts W1 and W4 (`crates/dive-sim/tests/fixtures/temporal/oracle.json`)
show TLC's counts changing with the worker count;
`crates/dive-api/tests/simulate_workers.rs` checks that dive's report is the
same at 1, 2, 4 and 8 workers. The validator accepts the
real violations, rejects a corrupted sampled edge and refuses a deadlock whose
absence of successors it cannot decide.

---

## D-004: Integers are unbounded

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | Arbitrary-precision integers |
| **TLC behavior** | `--compat=tlc`: 32-bit integers with TLC's overflow error. The JSON report's `options.int` reads `"tlc"`, and `"big"` by default |
| **Status** | default, in both profiles |

**What TLC does.** TLA+ defines integers as the mathematical integers, but TLC stores them in 32 bits. Anything outside −2,147,483,648 … 2,147,483,647 stops the run:

```tla
VARIABLE x
Init == x = 2147483646
Next == x' = x + 1
```

Measured on the pinned TLC:

| Expression | TLC's report |
|---|---|
| `2147483647 + 1` | `Overflow when computing 2147483647+1` (`EC.TLC_MODULE_OVERFLOW`; exit 255 during model checking) |
| `65536 * 32768`, `2 ^ 31`, `-(-2147483647 - 1)` | `Overflow when computing 65536*32768`, `… 2^31`, `… --2147483648` |
| `(-2147483647 - 1) \div (-1)` | `Overflow when computing -2147483648 \div -1` |
| `2147483648` | `TLC can't handle a number this big.` (`EC.TLC_INTEGER_TOO_BIG`, exit 255) |
| `-2147483648` | also rejected, although the value fits, because the literal under the minus does not |
| `Cardinality(SUBSET (1..31))` | `Overflow when computing the number of elements in: SUBSET (1..31)` |
| `Cardinality(-2147483647..2147483647)` | `Size of interval value exceeds the maximum representable size (32bits)` |

`Cardinality(SUBSET (SUBSET (1..5)))` (the `ExplicitOuterPowersetCardinality`
model in `conformance/corpus/nested-powerset-primary/`) makes TLC fail during
Init with GENERAL (1000) and exit 75, wrapping the size overflow. The default profile computes
4,294,967,296 and completes with one distinct state, two generated states and
depth one. The TLC profile keeps the overflow and exit.

The same holds for a state predicate of a temporal property. With
`Live == <>(2147483647 + 1 + x > 0)` and a `Next` that divides by zero on the
initial state, TLC stops on the initial state with GENERAL (1000), wrapping
the overflow, before it evaluates `Next`. The default profile evaluates the
predicate and reports the `Next` error (2179). The TLC profile refuses by
name.

**What dive does.** dive computes with unbounded integers, as the language intends; small numbers use an inline 64-bit fast path. Under `--compat=tlc` every report above is reproduced word for word. When a run would have stopped with TLC's overflow error, dive's output says so, so the difference is never silent. An interval `a..b` may have ends of any size: membership, `Cardinality`, equality and subset with another interval, `Nat` or `Int` are decided from its ends without enumerating it, Over an interval of more than 2^31 - 1 elements a filter refuses by name, and `CHOOSE` refuses after 2^31 - 1 candidates without a witness. Under `--compat=tlc` an interval of 32-bit ends keeps TLC's enumerated path.

**Why it matters.** Four of the five other Rust or Go TLA+ checkers we measured widen integers silently, with no TLC mode and no sign of it in their output.

**Reproduce.** The fixtures `Ov*`, `Ar*` and `ErrCardSubset`/`ErrIntvSize` in `crates/dive-value/tests/fixtures/` hold TLC's transcripts, and dive's messages match them byte for byte. The `Overflow` model in `crates/dive-conformance/tests/fixtures/specs/` runs the first example end to end.

---

## D-005: Symmetry with liveness uses the full state space

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | `--symmetry-liveness=unreduced`, in both profiles: disable symmetry for the whole temporal run and report it |
| **TLC behavior** | `--symmetry-liveness=tlc` asks for TLC's reduced liveness checking, which dive refuses by name |
| **Status** | default (`unreduced`); `refuse` implemented; `tlc` refuses |

**What TLC does.** Symmetry reduction lets TLC explore only one representative of each group of states that differ only by a permutation of interchangeable values, such as process ids. Combined with liveness checking ("something good eventually happens"), symmetry can make TLC miss real violations. TLC knows this. It prints a warning ("Declaring symmetry during liveness checking is dangerous. It might cause TLC to miss violations…", `EC.TLC_FEATURE_UNSUPPORTED_LIVENESS_SYMMETRY`), but then carries on and can report success.

Measured on the pinned TLC, it goes wrong in both directions:

- **A missed violation.** `x` moves between three interchangeable model values `a`, `b`, `c` at every step, under weak fairness. `PROPERTY []<>(x = a)` is false: `a, b, c, b, c, …` never returns to `a`. Without `SYMMETRY`, TLC finds that counterexample. With `SYMMETRY Permutations({a, b, c})`, TLC prints the warning and reports **no error**, after exploring 1 state.

  ```tla
  Next == x' \in S \ {x}
  Spec == Init /\ [][Next]_x /\ WF_x(Next)
  InfOftenA == []<>(x = a)
  ```

- **A false violation.** A token alternates between two interchangeable processes under weak fairness, and the property "every process holds the token infinitely often", `\A p \in S : []<>(tok = p)`, is true. The spec and the property are both symmetric. With `SYMMETRY`, TLC reports `Temporal property Fair was violated`, with a counterexample of one state followed by "Stuttering". The fairness condition forbids that behavior.

**What dive does.** When a run has temporal properties and `SYMMETRY`, dive
ignores `SYMMETRY` for the entire run, including its safety checks, reports the
unreduced counts, and says that reduction was disabled. Safety-only runs keep
symmetry reduction where it is sound ([D-016](#d-016-symmetry-applies-only-to-a-model-it-preserves)). `--symmetry-liveness=refuse` refuses the combination
instead. `--compat=tlc` checks unreduced too, a [compat gap](#compat-gaps),
and reports `options.symmetry_liveness` as `unreduced`; compare its counts
with TLC run without symmetry. An explicit `--symmetry-liveness=tlc` refuses
instead of reproducing TLC's missed and false violations. The declared symmetry and the whole-run choice
are reported separately. Reduced checking with `VIEW` is not supported. See
[symmetry with temporal properties](user/temporal.md#symmetry-with-temporal-properties).

`--strategy symbolic-path` does the same for every `PROPERTY`, temporal or not,
in both profiles, and lists `SYMMETRY` in `not_applied`. It has no
`--symmetry-liveness` option. Without a `PROPERTY` it still checks that the
symmetry preserves the model. Under `SYMMETRY`, `symbolic` and
`compiled` check the action properties and initial predicates that the symmetry
preserves, with TLC's counts. They refuse one that it does not preserve, where
TLC can miss a violation. With a temporal property they check the whole model
without `SYMMETRY`, as Core does, and list it in `not_applied`.

**Reproduce.** `SymLiveMissed`, `SymLiveMissedNone`, `SymLiveSymProp` and
`SymLiveWarn` in `crates/dive-liveness/tests/fixtures/tlc-probes/`.

---

## D-006: `CHOOSE` does not depend on unrelated text in the module

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | A canonical order, independent of the module text |
| **TLC behavior** | `--compat=tlc`: TLC's order, including string interning order. The JSON report's `options.choose_order` reads `"tlc"`, and `"canonical"` by default |
| **Status** | default. Under `--compat=tlc`, names are recorded in TLC's encounter order; on 556 corpus models, no name is out of TLC's order. |

**What TLC does.** `CHOOSE x \in S : P` picks the first element of `S` that satisfies `P`, in TLC's internal value order. For strings, that order is the order in which each string *first appears in the module text*, not alphabetical order. So adding an unused definition can change what `CHOOSE` returns, and can flip a verdict:

```tla
EXTENDS Integers
Unused == "alpha"   \* add or remove this line
VARIABLES s
Init == s = CHOOSE e \in {"zeta", "alpha", "mid"} : TRUE
Next == UNCHANGED s
SLex == s = "alpha"   \* checked as an invariant
```

| | TLC picks | Invariant `SLex` |
|---|---|---|
| Without `Unused` | `"zeta"` | **fails** |
| With `Unused` | `"alpha"` | holds |

The same order decides how TLC *prints* values, in `Print`, error messages and counterexamples. Measured on the pinned TLC:

- **Names** (strings, model values and record field names) are ordered by when TLC first stored the name.
  - A few names are stored before parsing starts, such as `TRUE`, `x`, `S`, `a`, `b`, `c`, `y` and `z`.
  - The parser then stores identifiers in source order.
  - String contents are stored after that.
  - So `{"a", "b", "zebra", "Init", "c"}` prints in that order, and `[qfb |-> 1, qfa |-> {1}]` prints `qfb` first when `qfb` appears first in the module.
  - Identifiers in extended modules count too: `EXTENDS Naturals` stores its operators' parameter names `a` and `b`, so it turns `CHOOSE s \in {"b", "a"} : TRUE` from `"b"` into `"a"`. Which names TLC stores before parsing also depends on how it is invoked (its classpath and start-up modules); the goldens and `--compat=tlc` follow the conformance harness's invocation.
- **Sets** order by size first, then element by element: `{{}, {1}, {2}, {0, 5}, {1, 2}}`.
- **Tuples and other functions** order by length (domain size) first, then by domain, then by values: `{<<>>, <<1>>, <<2>>, <<0, 9>>, <<1, 2>>}`.
- **Kinds:**
  - untyped model values come before every other value;
  - `FALSE` comes before `TRUE`;
  - comparing other kinds is an error ([D-009](#d-009-comparisons-that-tlc-refuses-although-tla-answers-them)).
- **Equal elements keep the first form written.** `{1..3, {1, 2, 3}}` prints as `{1..3}`, while `{{1, 2, 3}, 1..3}` prints as `{{1, 2, 3}}`.

**What dive does.** dive uses a canonical order that does not depend on the module text: names in the lexicographic order of their characters (Unicode code points), and everything else structured as TLC orders it. Reordering or adding definitions never changes a result. Under `--compat=tlc`, the order and the printing match TLC's.

**JSON.** `Json!ToJson` uses the canonical object and set order by default.
Under `--compat=tlc` it refuses objects with two or more keys, and compound keys
holding multi-field records (also nested in tuples, sets or functions), because
dive's normalized functions do not keep TLC's construction history. Scalars,
sequences, finite sets and simple keys convert, and strings use Gson escaping
without HTML escaping. Symbolic or deferred sets, the Array and Object entry
points and JSON file operations refuse. Replay accepts JSON strings already
known at binding; a name created at run time in a TLC-profile counterexample
refuses. See [modules](user/modules.md).

**Reproduce.** `ChooseIntern` and `ChooseInternUnused` (this example), and
`PrintChoose`, `PrintSets` and `PrintFcns` (122 printed values, matched byte for
byte), in `crates/dive-value/tests/fixtures/`.

---

## D-007: Exhaustiveness claims can be unconditional

| | |
|---|---|
| **Kind** | Same answer, with a stronger guarantee |
| **Default** | Fingerprint mode, as in TLC |
| **Better option** | `--store exact`: full states, with an unconditional claim that every state was checked |
| **Status** | implemented for safety and temporal properties; it gives the same results as fingerprint mode. |

**What TLC does.** TLC stores 64-bit fingerprints of states, not the states themselves. A collision between two distinct states would silently skip part of the state space. TLC prints a probabilistic estimate of this at the end of a run, but the "no error found" verdict itself is probabilistic.

**What dive does.** `--store exact` stores full states and makes an
unconditional exhaustiveness claim. Every result says which mode produced it.

```sh
dive check Spec.tla --store exact --output json
```

With temporal properties, `--store exact` builds the behavior graph from full
state identities: two states whose fingerprints collide stay two vertices.
TLC's liveness graph is keyed by fingerprint, so a collision can merge states
and change the answer. The human report states the claim ("Exact full-state
storage." or "Fingerprint storage (64-bit); collision probability not
computed.").

**Spilling to disk.** For safety checks, in both profiles and stores:

- `--frontier-memory-bytes N` spills the ordered frontier (zero forces disk),
  keeping concrete traces and ordered counts and reporting I/O and cleanup
  failures. It does not bound the visited store, candidates, traces or graphs.
- `--predecessor-memory-bytes N` (zero goes straight to disk) moves the parent
  records used to rebuild counterexamples. It does not bound the seen set,
  frontier, candidates or rebuilt paths. Simulation, DFID and graph capture
  refuse it.

Storage and cleanup failures never count as completion. Temporal checks refuse
spilled or reclaimed storage by name, and graph spill is not implemented. See
[storage and recovery](user/storage-recovery.md).

**Checkpoints and recovery.** On a finite grid that finishes uninterrupted at
5,123,201 generated and 2,563,201 distinct states, TLC's recovery resets
generated and initial counters to its saved distinct count, so the resumed run
reports 3,703,060 generated. Its timed stop also reports success while 1,511
states are still queued. dive reports a checkpoint pause as an incomplete
search and resumes the saved frontier without regenerating Init. Recovery
resets counters as TLC does by default; `--checkpoint-counters retain` keeps
the original totals. Archives are trusted local state, not proof, and Java
checkpoint files are not readable.

- Safety checkpoints can resume at 1, 4 or 8 workers, or at a different width
  from the pause, keeping discovery, predecessor and frontier order.
- `VIEW` and safety symmetry recover through the same reduced keys as live
  search. The CpView, CpSymView and CpSymConcrete controls report 7/4/4, 5/3/3
  and 3/3/3 (generated/distinct/depth) on TLC and dive. CpSymConcrete keeps the
  concrete value p2 in the witness even though its canonical key is p1.
- Recovery works with the frontier and predecessor budgets, separately or
  together. Archive workspace counts against neither.
- Strings and names created at run time recover with the saved name table: for
  `n' = n + 1 /\ s' = ToString(n + 1)`, recovery reaches the same 4-state
  invariant violation as an uninterrupted check and TLC. TLC encounter order
  runs inline at one worker.
- Runtime effects, register reads, temporal recovery and replay of TLC name
  history refuse. An effectful local alias refuses before output or an archive.

---

## D-008: Results are data, and diagnostics are built for people and tools

| | |
|---|---|
| **Kind** | Same answers, as structured data; exit conventions are selectable ([D-023](#d-023-default-process-exits-are-distinct-conformance-observables)) |
| **Default** | Human-readable output; `--output json` gives a versioned schema |
| **TLC behavior** | TLC-style output conventions under `--compat=tlc` |
| **Status** | implemented: every command offers `--output json` with a versioned schema |

**What TLC does.** Results come as human-oriented text, or as the `-tool` message stream meant for the Toolbox. Counterexamples are available as JSON only through `-dumpTrace json`. SANY's error messages give a location, but no stable error codes and no suggested fix. SANY's command line exits 0 on semantic errors unless you pass `-error-codes`.

**What dive does.** Every diagnostic has:

- a stable code (for example `DIVE-S0010`);
- a precise source span;
- a message that names the construct;
- a likely fix, where one is known.

`--output json` gives verdicts, statistics and counterexamples as structured state sequences, along with diagnostics and an `options` block that records the active profile, options and seed. The library API (`dive-api`) gives the same results in-process, with no JVM. `dive analyze` also gives every semantic diagnostic its SANY error code (`sany_code`), so tools written against SANY's codes keep working.

**`dive check` exit codes.** TLC's process statuses are the default in both
profiles. `--exit-codes native` gives 0 success, 1 rejected input, 10 property
violation, 11 deadlock, 12 assumption and 13 evaluation error. Both keep 2
usage, 3 unsupported or resource limit, 4 internal error and 5 budget stop.
Native statuses with `--compat=tlc` report `tlc+overrides`. See
[process statuses](user/checking.md#process-statuses).

**The `dive tlc` adapter** selects TLC evaluation and one worker by default,
adds missing file suffixes and prints the usual check reports. It reads the
configuration before the module, as TLC does when both are invalid. Finite
`-simulate num=N` and `-generate num=N` give validated, non-exhaustive
sampling. `-lncheck final` with temporal properties, unbounded or file
sampling, `-tool` framing and other TLC protocols refuse by name. See
[TLC checking entrypoints](user/checking.md#tlc-checking-entrypoints).

**Finite temporal-prefix exit codes.** With `S = {}`, this property is false
already in the initial state:

```tla
CONSTANT S
VARIABLE x
Init == x = 0
Next == x' = x
P == \E i \in S : []<>(x = i)
```

TLC reports `Temporal property P was violated` (2116), prints one finite
initial state, and exits **12**, normally the safety status, with 2 generated,
1 distinct and depth 1, because `LiveCheck.printErrorTrace` stores invariant
code 2110 after printing 2116. A script that classifies by exit status alone
mislabels this violation. dive reports it as TLC does: it stops at the same
state with the same counts and exits 12, with a one-state `bad-prefix`
counterexample that the trace validator proves no extension can satisfy.
The same holds when other properties are configured beside it. TLC's raw
output for it is in
`crates/dive-conformance/tests/fixtures/temporal-prefix/`.

**Coverage.** `--source-coverage` and `--coverage 0` (TLC `-coverage 0`)
refuse by name in both profiles. Both are off by default, as in TLC. See
[coverage](user/checking.md#coverage).

**PlusCal.** Scoped renaming, multiline macro substitution, branch labels,
symbolic process domains and procedure frames follow TLC's translator, and an
existing translation block is replaced in place. Expansion limits and
generated-operator name collisions refuse by name. A translation is accepted
only if the whole module passes syntax, name and level analysis: TLC's
translator can write a `PrintT` reference without `EXTENDS TLC`, which dive
rejects. Multiline expressions in sequential code translate with TLC's
substitution of changed variables, across LF and CRLF, tabs, blank and comment
lines and UTF-8 comments; junction indentation, binders and multiline
expressions inside macros, processes or procedures refuse. `dive translate
--ast` returns the original-stage `AST.tla` in memory (exit 0,
`artifact_available: true`, with `accepted` and `generated_module_accepted`
false), and `-writeAST` writes it and exits 255 as TLC does. `dive translate
--write` writes an accepted generated module to disk. Debug labeled compounds and flat procedure headers carry
TLC's exact CRCs; compound procedures, procedures owned by processes,
renaming and ordering data and historical fields are not supported. A checksum
match or a translation report says nothing about the model. [D-020](#d-020-fair-algorithm-checksums-do-not-detect-source-edits)'s
weakness for fair algorithms is kept. See [PlusCal](user/pluscal.md) and the
[translation guide](pluscal-translation.md).

---

## D-009: Comparisons that TLC refuses although TLA+ answers them

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | **TLA+ answers** for `=` and `\in` between functions, records, tuples and sets. Where TLA+ leaves the answer unspecified, such as `1 = "a"` or `<<1>> \in [a : {1}]`, dive stops with `unspecified-value` ([D-062](#d-062-values-tla-leaves-unspecified)). Finite sets are built canonically ([D-028](#d-028-canonical-finite-sets)). |
| **TLC behavior** | `--compat=tlc`. The JSON report's `options.comparisons` reads `"tlc"`, and `"tla"` by default |
| **Status** | default; TLC's comparisons are implemented under `--compat=tlc` |

**What TLC does.** TLC refuses to compare values of different kinds, which catches real mistakes such as `1 = "a"`. But it also refuses comparisons whose answer TLA+ defines, and its refusals are asymmetric and depend on the order in which elements are written. Measured on the pinned TLC:

| Expression | TLC |
|---|---|
| `<<1>> = [a \|-> 1, b \|-> 1]` | `FALSE` |
| `[a \|-> 1, b \|-> 1] = <<1>>` | error: `Attempted to check equality of record: … with non-record <<1>>` |
| `{[a \|-> 1, b \|-> 1], <<1>>}` | a set of two elements |
| `{<<1>>, [a \|-> 1, b \|-> 1]}` | error: `Attempted to compare record: … with non-record <<1>>` |
| `<<1>> \in [a : {1}]` | error: `Attempted to check if non-record <<1>> is in the set of records` |
| `[a \|-> 1] \in {1} \X {2}` | error: `Attempted to check if non-tuple …` |
| `1 \in {1, "a"}` | `TRUE`, because TLC sorts a written set only when it must |
| `"a" \in {1, 2}` | error |

The refusal also depends on *how* the function was built:

| Expression | TLC |
|---|---|
| `[qa \|-> 1, qb \|-> 2] = <<1>>` | error: a record literal refuses non-records |
| `("qa" :> 1 @@ "qb" :> 2) = <<1>>` | `FALSE`: the same function built with `:>` and `@@` compares sizes first |
| `[x \in {"qa", "qb"} \|-> 1] = <<1>>` | `FALSE` |

Whether TLC rejects a set also depends on which pairs its insertion sort compares, and so on the string order. `{[fx |-> "qzb", fy |-> 0], <<1>>, [fx |-> "qza", fy |-> 0]}` is a set in TLC (`RvCanonAsym`), but the same elements in another order are an error.

In TLA+, tuples and records are functions. Two functions whose domains have different sizes are unequal, so `[a |-> 1, b |-> 1] = <<1>>` and `[a |-> 1] \in {1} \X {2}` are `FALSE`, both orders of the two-element set are sets, and `1 \in {1, "a"}` is `TRUE` by reflexivity. Whether `<<1>>` is in `[a : {1}]`, or `"a"` in `{1, 2}`, depends on whether `1 = "a"`, which TLA+ does not say. And `=` should not depend on which side a value is written on, or on how the function was built.

**What dive does.**

- **Under `--compat=tlc`.** dive reproduces all of the above, including the asymmetry and the dependence on how the function was built.
- **In the default profile.** Functions and sets compare extensionally, and
  membership in function, record and sequence sets is structural, so the
  defined mixed cases get symmetric answers. Where TLA+ leaves the answer
  unspecified, dive stops with `unspecified-value`
  ([D-062](#d-062-values-tla-leaves-unspecified)). Both
  `{<<1>>, [a |-> 1, b |-> 1]}` and the reverse order are checked, including
  under a `VIEW` that projects the set away, and the resulting counterexamples
  validate.

This changes results where TLC stops with an evaluation error on a defined
comparison. Some heterogeneous set literals still refuse; see
[sets, functions and CHOOSE](user/checking.md#sets-functions-and-choose).

For example, with a configured model value `a`, `a \in {1,a}` is `TRUE` by
reflexivity: the default finishes with two states, while TLC hits a
typed-model comparison error before reaching that element and exits 75 after
one state (`ModelBadPrefix`). A union is read the same way:
`{1} \in SUBSET {1, 2} \cup {T_a}` is `TRUE` although TLC cannot compare `{1}`
with the typed model value `T_a`. Ten comparison models in
`conformance/corpus/comparison-receiver-primary/` compare a tuple with a
record of the same size, or nested integer and Boolean tuples: dive stops
with `unspecified-value` where TLC stops with a fingerprint error, at the same
exit code and counts. Its `Next` division-by-zero control and
`SubsequentInvariant` agree with TLC.

**Reproduce.** In `crates/dive-value/tests/fixtures/`: `AsymSetRecFirst`,
`AsymSetTupleFirst`, `AsymEqTupleRec`, `AsymEqRecTuple`, `ErrMemRcdTuple`,
`ErrMemProductRec`, `ErrMemEnumStr`, `PrintMember`, `RvFcnRcd1` to `RvFcnRcd8`
and `RvCanonAsym` hold TLC's transcripts.

---

## D-010: The order in which sets are explored

| | |
|---|---|
| **Kind** | Different answer, only at a violation |
| **Default** | **Canonical order**: sets are explored in the run's value order, which is canonical in the default profile ([D-006](#d-006-choose-does-not-depend-on-unrelated-text-in-the-module)) |
| **TLC behavior** | `--compat=tlc`. The JSON report's `options.explore_order` reads `"tlc"`, and `"value"` by default |
| **Status** | default. In the default profile, every stop at a violation, deadlock or error notes that the result may differ under `--compat=tlc`; dive does not detect whether the order mattered in that run. |

**What TLC does.** TLC explores the elements of a set in its internal value order: the elements of `\E x \in S`, `\A x \in S`, `{x \in S : P}`, `{e : x \in S}`, `[x \in S |-> e]` and `x' \in S`. For strings and model values, that order is the order in which names first appear in the module ([D-006](#d-006-choose-does-not-depend-on-unrelated-text-in-the-module)). So the module text decides which successor TLC generates first, and with it which of two violations at the same depth TLC reports:

```tla
VARIABLE y
Init == y = "init"
First == "zeta"
Next == \E v \in {"alpha", First} : y' = v
InvAlpha == y # "alpha"
InvZeta == y # "zeta"
```

With `INVARIANT InvAlpha InvZeta`, the pinned TLC reports `InvZeta` after 2 states generated, because `"zeta"` appears in the text before `"alpha"`. Exploring in the canonical order reports `InvAlpha`, also after 2 states.

**What dive does.** In the default profile, dive explores sets in the canonical order, as it does for `CHOOSE`, so the whole default profile is independent of the module text. Complete searches give the same states, totals and depth as TLC. Only *which* of several violations at the same depth is reported first, and the counts and the depth at that stop, can differ: at a stop, depth is the deepest level admitted before the stop, so it depends on order like the counts. `--compat=tlc` reproduces TLC's order.

**Symbolic strategies.** `dive check --strategy symbolic` and
`symbolic-path` expand a whole depth at once and keep no queue order. Where
several violations lie at one depth, they report an invariant first, then a
deadlock, then an action property. TLC reports whichever its queue reaches
first, so it can report a deadlock (exit 11) or an action property (exit 13)
where these strategies report an invariant (exit 12), and an action property
where they report a deadlock. The depth and the trace length are the same.

**Measured.** These Examples models report the same violated property, depth
and counterexample length as TLC in the default profile, and only the counts at
the stop differ. Under `--compat=tlc` they agree with TLC. The order of
string-valued initial states under `--compat=tlc` can still differ from
TLC's, a [compat gap](#compat-gaps).

| Model | TLC (distinct / generated / queued) | dive default profile |
|---|---|---|
| `MissionariesAndCannibals` (`Solution`) | 61 / 225 / 11 | 61 / 226 / 11 |
| `acp/ACP_NB_WRONG_TLC` (`AC1`) | 11,852 / 59,286 / 1,248 | 12,645 / 64,357 / 970 |
| PlusCal `SBB` (`Immutability`, depth 15) | 1,617 / 3,126 | 1,581 / 3,042 |

From Rust, setting only the evaluator's `Options::exploration` to
`ExplorationOrder::Tlc` reproduces TLC's `SBB` counts with every other default
unchanged. Both PlusCal label variants of `SBB` were checked, and all six
15-state counterexamples validate.

**Reproduce.** `StringOrderViolation` in
`crates/dive-api/tests/fixtures/checker/tlc-probes/`.

---

## D-011: `TLCGet("config").worker` reports the logical worker count

| | |
|---|---|
| **Kind** | Different answer (only for specs that read it) |
| **Default** | `1`, the *logical* worker count, at every `--workers` setting |
| **TLC behavior** | Under `--compat=tlc`, the physical worker count, as TLC reports it. `--compat=tlc` also defaults to 1 worker, as TLC does |
| **Status** | implemented |

**What TLC does.** `TLCGet("config").worker` returns the number of worker threads. Specs read it to protect themselves from TLC's approximate multi-worker breadth-first search ([D-001](#d-001-parallel-checking-gives-the-same-answer-at-any-worker-count)). For example, Examples `DieHard/MCDieHardest` declares:

```tla
ASSUME /\ TLCGet("config").mode = "bfs"
       /\ TLCGet("config").worker = 1
```

so that TLC is guaranteed to find a shortest counterexample. Run with `-workers 4`, TLC fails that assumption, and the spec refuses to run.

**What dive does.** dive's parallel search gives TLC's single-worker result ([D-001](#d-001-parallel-checking-gives-the-same-answer-at-any-worker-count)), so by default dive reports the logical worker count, 1, at any `--workers` setting. `dive simulate`, whose report is the same at any worker count, reports 1 too ([D-045](#d-045-simulation-config-record)). Specs like `MCDieHardest` run at full parallel speed and get the guarantee they ask for. dive's own output still reports the physical thread count.

Under `--compat=tlc`, such a spec can behave differently at different worker
counts, as it does in TLC. `MCDieHardest` agrees with TLC at 1, 3, 4 and 8
workers in both profiles: under `--compat=tlc`, at 3, 4 and 8 workers, both TLC
and dive fail the assumption (`TLC_ASSUMPTION_FALSE`).

---

## D-012: Counterexamples are checked by an independent validator

| | |
|---|---|
| **Kind** | Same answer, with a stronger guarantee |
| **Default** | Every counterexample `dive check` reports is first replayed against the specification by a separate validator. `dive validate-trace` checks any trace on demand |
| **TLC behavior** | Nothing to switch off: validation never changes a verdict. Under `--compat=tlc` the validator evaluates with TLC's semantics |
| **Status** | implemented: `dive-trace`, `dive_api::trace` and `dive validate-trace` |

**What TLC does.** TLC prints the counterexample its own search found, and nothing checks it independently. A bug in TLC's successor generation, or in how it rebuilds the trace, would print a trace that the specification does not allow. TLC's `-dumpTrace json` output cannot be read back reliably, even by TLC: a set and a sequence are both JSON arrays, and a string and a model value are both JSON strings. For example, for `x = {<<1, 2>>}` and `x = <<<<1, 2>>>>`, TLC writes the same `[[1, 2]]`.

**What dive does.** A separate validator checks the trace *as data*. It evaluates `Init` on the first state, and the next-state relation as a predicate on each pair of states, without generating successors: the search code is not compiled into it. It also checks that the claimed invariant or property really fails at the end, that nothing failed earlier, and that every state respects the `CONSTRAINT`s. A trace that fails validation is an internal error (exit 4), never a verdict.

```sh
dive validate-trace DieHard.tla --trace trace.json --claim invariant:NotSolved --compat=tlc
valid: the 7-state trace validates
```

`dive validate-trace` reads dive's own trace format, whose values are exact, and TLC's `-dumpTrace json`, which it reads by trying the interpretations of the ambiguous parts. From Rust, `dive_api::trace::SpecModel` checks a program's own recorded states against a specification. See [trace validation](user/traces.md).

**Liveness.** A lasso validates when the trace lists the complete, nonempty
`properties`: the validator checks the closing edge, every temporal conjunct of
the behavior, and that exactly the claimed properties are false. A
non-stuttering occurrence on the cycle proves both weak and strong fairness;
occurrences only in the prefix, stutters and empty subscripts do not. Without
one, weak fairness needs a disabled cycle position and strong fairness needs
every cycle position disabled. Ten pinned liveness traces validate, among
them recurring fair actions, intermittent enabledness (`LvWFIntermittent`) and
a fair disabled-action stutter (`LvStutterEnd`), all in
`crates/dive-liveness/tests/fixtures/tlc-probes/`. TLC adds implicit stuttering even under
`ACTION_CONSTRAINT x' # x`, reporting a one-state stuttering violation at
`x = FALSE` (exit 13, 3 generated, 2 distinct, depth 2), and dive allows that
stutter too (`LvStutterActionConstraint`).

**Limits.** Deadlocks, fairness and `ENABLED` are confirmed only when a finite
successor cover is available; a missing cover, effects and `VIEW` or symmetry
closing evidence refuse by name, as do unnamed liveness words. Random draws
refuse, because the seed does not fix a draw's position in the stream. See
[where dive is more limited than TLC](#where-dive-is-currently-more-limited-than-tlc).

**Measured.** Of TLC's 15 safety counterexamples in the Examples results, 12
validate and 3 refuse by name (two on unimplemented evaluator operators, one
whose `ALIAS` hides the variables). Every broken copy (a state dropped, two
states swapped, a value changed, the trace cut short, the wrong invariant
claimed) is rejected.

---

## D-013: A deterministic short liveness counterexample

| | |
|---|---|
| **Kind** | Different answer (which counterexample) |
| **Default** | A shortest prefix and a deterministic short cycle; not necessarily the globally shortest lasso |
| **TLC behavior** | Not reproduced; `--lasso tlc` is a usage error |
| **Status** | default in both profiles |

**What TLC does.** TLC's lasso depends on hash-table and SCC visiting order.
`LvNoFair` and `LvTwoLoopsRev` have several violating loops. Changing only
TLC's fingerprint polynomial changed the counterexample on 6 of 21 measured
models; `MCDistributedReplicatedLog` gave five choices, of 4, 5 or 6 states and
with different named properties. That makes diagnosis harder.

**What dive does.** Both profiles report a short lasso that the independent
validator accepts, with every false configured property attributed and checked;
omitted or extra claims are rejected. Under `--compat=tlc`,
`dive_liveness::tlc_plan::classify` reproduces TLC's two liveness formula
refusals (errors 2213 and 2214). dive also reproduces TLC's negation,
simplification, DNF and grouping order for its diagnostics; this does not
change which counterexample `dive check` returns. For example, `TpMultiple`
combines weak fairness with three properties, and TLC produces two
order-of-solution groups and three possible-error models; dive reproduces their
predicate-bin order and index arrays while keeping the original property names.
TLC's configured action name `Live` and derived temporal name `Identity` are
recorded separately, as TLC records them. Of 84 supplied-formula controls, four
refuse by shape and one hits TLC's integer-overflow bound on DNF expansion.
Temporal formulas can quantify over finite constant domains and bind tuples,
and the configured property names stay attached even when a binder splits
roles. TLC's selection, timing and
SCC order are not reproduced. The TLC profile checks once after exhaustion,
and the default profile on the schedule of [D-014](#d-014-periodic-liveness-checking-has-a-replayable-schedule).
See [temporal checking](user/temporal.md#ordinary-checking-in-the-tlc-profile).

---

## D-014: Periodic liveness checking has a replayable schedule

| | |
|---|---|
| **Kind** | Different answer (counts at a violation) |
| **Default** | Checks at completed BFS levels, on a schedule set by the graph's size |
| **TLC behavior** | `--compat=tlc`: one check after exhaustion |
| **Status** | default |

`--lncheck periodic-all` searches every configured property on each due prefix in either profile. A later property can decide the run at an earlier level. The report gives the independently validated false-property set of that word and the actual partial counts.

**What TLC does.** TLC checks liveness periodically on a wall-clock schedule,
so where it stops depends on timing.

**What dive does.** A check is due after a completed BFS level once the graph
has at least 2^16 distinct states and at least twice as many as at the last
check. All prefix checks together cost about one final check, smaller models
are checked once at the end, and the schedule is the same at every worker
count. An exhausted frontier gets only the final check. A prefix check never
proves that a property holds, searches the first configured property by default, and
reports a violation only after fresh validation, with the actual partial counts
and `capture_completed: false`. Reports name the schedule and its growth,
check, boundary and exhaustion facts. Capture limits are cumulative over the
run, while analysis bounds apply per property and per check, so repeated checks
add work: there is no total-run work or byte cap and no promised speedup. The
`--periodic-min-states N` option selects the first size threshold for
scheduled checks. Final-only checks ignore it.

A violation found on a prefix stops with fewer states than TLC's
`-lncheck final` run. As with TLC's own periodic checking, it can also preempt
an invariant violation or evaluation error beyond the checked prefix that a
final-only run would report instead. TLC's wall-clock schedule is not
reproduced, and neither is a `--lncheck default` timing emulation. Explicit
`--lncheck final --lasso short` refuses by name. See
[ordinary checking in the dive profile](user/temporal.md#ordinary-checking-in-the-dive-profile).

---

## D-015: Symmetry functions must be permutations

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | Reject a symmetry declaration that contains a non-bijective map, naming it |
| **TLC behavior** | `--compat=tlc`: accept it and close the set under composition, as TLC does |
| **Status** | implemented for pure safety symmetry in both stores and at any worker count; unverified startup errors, other declaration shapes, lazy permutations and random seeding refuse by name |

**What TLC does.** A declaration containing `[a |-> b, b |-> b]` is not a
bijection. TLC accepts it and closes the set under composition, which permits
an unsound reduction:

```tla
CONSTANT a, b
VARIABLE x
Init == x = a
Next == x' \in {a, b}
Bad == {[p \in {a, b} |-> a], [p \in {a, b} |-> p]}
Sym == Bad
Inv == x = a
```

Bind `a` and `b` to model values and check `Inv`. With `SYMMETRY Sym`, the
pinned TLC reports success: 3 generated, 1 distinct, depth 1. Without symmetry,
it finds `x = b` violating `Inv`: 3 generated, 2 distinct, depth 2, exit 12.
The collapsing map merges the violating state into the initial state's key.

**What dive does.** The default refuses the non-bijection before search, and
`--compat=tlc` reproduces TLC's success and counts. Symmetric counterexamples
show concrete states and validate independently. dive matches TLC's warnings
for a too-small or unused symmetry set, and its early declaration errors:
`Sym == 1 \div 0` is GENERAL (1000), exit 255, with a nested 2179 message, and
`Sym == {1, TRUE}` wraps its normalization error in GENERAL. dive's
symmetry-closure code has a checked setting, which rejects non-bijective maps
including collisions with implicitly fixed model values, and a TLC setting,
which keeps TLC's closure of malformed maps and its insertion order; all 1,329
direct inputs to TLC's closure code match. With temporal
properties, symmetry follows [D-005](#d-005-symmetry-with-liveness-uses-the-full-state-space).

**Reproduce.** The `SyNonBiject`, `SyNonBijectNone`, `SyDivZero` and
`SyMixedElements` transcripts in `crates/dive-model/tests/fixtures/symmetry-group/`.

---

## D-016: SYMMETRY applies only to a model it preserves

| | |
|---|---|
| **Kind** | Different answer (finds violations that TLC misses) |
| **Default** | The reduction applies when the permutations are shown to leave the model unchanged; otherwise every state is searched |
| **TLC behavior** | `--compat=tlc` always applies the reduction |
| **Status** | implemented |

**What TLC does.** `SYMMETRY` tells TLC that permuting some model values does
not change the model, and TLC does not check that claim. When it is false, TLC
can report success on a violated property:

```tla
CONSTANTS P, p2
VARIABLE s
Init == s = {}
Next == \E p \in P \ s : s' = s \cup {p}
Inv == s # {p2}
Sym == Permutations(P)
```

With `P = {p1, p2, p3}`, `Inv` is false after one step. With `SYMMETRY Sym`,
TLC treats `{p1}`, `{p2}` and `{p3}` as one state, tests `Inv` on `{p1}` only
and reports no error.

**What dive does.** Before it searches, dive looks through `Init`, `Next`, the
constraints, `VIEW`, the invariants and the properties, with the definitions,
`LET`s, overrides and instances they use. If they are the same for every
permutation, it searches one state of each group, as TLC does. Otherwise, or
when it cannot tell, it searches every state, so the verdict and the counts are those of the model without `SYMMETRY`.
Here it reports that `Inv` is violated. The report's `notes` give the reason:
`SYMMETRY Sym is not applied: invariant Inv depends on p2, whose value a
permutation changes`. In JSON, `symmetry_use` holds the declared name,
`effective` (`reduced` or `unreduced`) and the `reason`.

A model loses the reduction when it

- names a permuted value, or a set that holds only some of them. A set of all
  of them, such as `{p1, p2, p3}` here, keeps it when a definition or a
  constant gives it;
- uses `CHOOSE` where several of the values that satisfy the condition could
  be taken and a permutation exchanges them, as in `CHOOSE p \in P : TRUE`. A
  `CHOOSE` with one such value, or among numbers and strings, keeps it. So does
  `(CHOOSE r \in S : A(r)).f` when all such `r` have the same `f`;
- turns a permuted value into a string or a sequence, as in `ToString(p)` or
  `SetToSeq(P)`, or folds over the permuted values with an operator whose
  result could depend on their order;
- uses an operator that dive does not know to follow a permutation, such as
  `RandomElement` or `TLCGet` (except `TLCGet("level")`).

dive meets some of these choices only while it searches: at each `CHOOSE` it
looks for a second value that satisfies the condition, and an error during that
look counts as a second value. It then starts again without the reduction,
within the same time and memory limits. The report holds the counts, the
`Print` output and the reason of the second search only.

A search with `--checkpoint` or `--recover` does not start again. It is refused
with the reason instead (exit 3), and no checkpoint is written once such a
choice was met. Remove `SYMMETRY`, or run without these options.

The public model `BookKeeperProtocol` loses the reduction to a `CHOOSE` that
several of the permuted values satisfy. dive and TLC both report its deadlock at
depth 4, dive after 136 distinct and 136 generated states and TLC after 42 and
69. TLC gives dive's counts when `SYMMETRY` is removed from the configuration.

The declared permutations count together with all that they generate, so a set
that is not closed under composition is safe too.

dive also reports an evaluation error that only a state left out has, which
TLC with `SYMMETRY` does not. An evaluation often stops at the first element that
settles its value, and a permutation changes which element comes first. For
example, `\E p \in P : IF p \in s THEN TRUE ELSE 1 \div 0 = 1` is true at
`s = {p1}` and fails at `s = {p2}`. So where such an evaluation stops among
permuted values, dive tries the other elements too: in quantifiers, `ENABLED`,
`\subseteq`, equality, membership in `SUBSET S` and in sets of functions, and
folds with `/\` or `\/`. The search starts again without the reduction, and
reports what it finds there, when one of them fails, when one compares values
that TLA+ leaves open, or when an evaluation has more than 65,536 of them to try.
Elements that no permutation moves are not tried. What the other elements print
is dropped. A `\A` over permuted values that sets variables also ends the
reduction.

dive evaluates a `VIEW` that could fail in every permuted state, and searches
without the reduction when one fails.

When a search with the reduction ends with an evaluation error, dive also starts
again without it and reports the error it finds there, with a trace of the model
as written. If that search ends before it finds the error, at a limit such as
`--max-states`, a note gives the first search's error. `--max-states` counts the
states of the second search alone. With `--checkpoint` or `--recover` the error
of the first search is reported.

To keep the reduction, write the model without the named value: quantify over
the set, or permute only the values the model never names. With temporal
properties, dive never applies `SYMMETRY`
([D-005](#d-005-symmetry-with-liveness-uses-the-full-state-space)).

---

## D-017: Host access requires explicit grants

| | |
|---|---|
| **Kind** | Different answer (refuses where TLC reads the host) |
| **Default** | No host access; `--allow-io=env,files,exec` grants categories |
| **TLC behavior** | None: `--compat=tlc` also starts with no grants |
| **Status** | grants implemented; external inputs refuse by name |

TLC lets a specification read the environment and files (`IOUtils!IOEnv`,
`IOUtils!Deserialize`) without asking. In dive, every profile starts with no
grants. A specification that reaches `IOEnv` or `Deserialize` refuses without a
grant, naming the category it needs, and refuses with the grant too (exit 3),
because dive does not implement external inputs. For example, Examples
`TLC/TestGraphs` reads `IOEnv` at startup and `ewd998/EWD998ChanTrace` reads it
in its next-state relation. `dive validate-trace --inputs RUN.json` replays the
`external_inputs` records of an existing report offline. See
[host inputs](user/modules.md#host-inputs-and-explicit-grants).

---

## D-046: Finite function equations with strict predecessors

TLC reports an unbounded CHOOSE on the published LuPastry+ routing table.
In the default profile, dive can evaluate
`CHOOSE f : f = [i \in Domain |-> Entry(i, f[i-1])]` when the bound
expression gives a finite ordered small-integer domain and every recursive
read is at the strict predecessor. The base case must avoid reading a missing
predecessor. Each demanded entry must evaluate to a value. The independent
trace validator checks the equation on the original source.

`--compat=tlc` reports TLC's error where the `CHOOSE` is
evaluated. So does the default profile for any other unbounded `CHOOSE`.
In the published LuPastry+ models, TLC evaluates the `CHOOSE` lazily, where dive
does not know whether it fails. `--compat=tlc` refuses those by name.
See [the decision record](decisions/0165-finite-predecessor-function-equations.md).

## Under consideration

These are recorded candidates that are not decided. dive behaves as TLC does
for each of them unless the entry says otherwise.

- **Liveness under a state constraint.** TLC checks liveness on the graph that `CONSTRAINT` leaves, while `ENABLED` (and so fairness) still sees the successors the constraint removed. A behavior that leaves the model is not considered at all. For `x' = x + 1` under weak fairness with `CONSTRAINT x < 3`, TLC reports that `<>(x = 5)` holds, although no state inside the model has `x = 5` (`LvConstraint`). With `ACTION_CONSTRAINT` the cut graph can also produce a counterexample that the unconstrained spec does not have (`LvActionConstraint`). dive reproduces TLC exactly. A warning could point out when a liveness verdict depends on a constraint.
- **SANY parser artifacts.** SANY rejects some inputs that look like valid TLA+, apparently because of how its JavaCC parser is implemented:
  - `{a, b \in S}`;
  - `{f(a) \in b : a \in S}`, which is rejected with `\in` but accepted with `∈`;
  - a keyword as a record field anywhere except the first position;
  - `3 <4> 5`, where `<4>` lexes as a proof step;
  - `F(+)`, where `(+)` lexes as `⊕`.

  dive matches SANY exactly. An opt-in `--syntax=lenient` could accept these. The cases are in `crates/dive-syntax/tests/sany-cases/`.
- **SANY semantic-analysis artifacts.** `dive analyze` accepts and rejects exactly what
  SANY does. A few of SANY's verdicts look like artifacts of its implementation:
  - **Valid specifications SANY rejects:**
    - `1 \in ℕ` with `EXTENDS Naturals` ("Unknown operator: `ℕ`");
    - an `INSTANCE` of the file's own inner module inside a `LET` or a proof step
      ("Multiply-defined module");
    - a label inside an unnamed `THEOREM ASSUME ... PROVE`.
  - **Suspicious specifications SANY accepts with only a warning or silently:**
    - a variable or constant declared twice;
    - two theorems or proof steps with the same name;
    - a definition silently replaced by an `INSTANCE` that also defines it;
    - `[]` applied to an action hidden inside a `LET`;
    - an action and a temporal formula mixed inside `IF`.

  An opt-in lenient or strict mode could differ. The cases and SANY's verdicts
  are in `crates/dive-sema/tests/sany-cases/`.
- **Line breaking of printed values.** TLC wraps long values at 80 columns by re-parsing their printed form. It gives up, and prints the whole value on one line, when the value contains a model value with `_` in its name, a negative interval such as `-1..1000`, or a string with an escaped quote (`PrintWide` in `crates/dive-value/tests/fixtures/`). dive's printer matches TLC exactly. An option could wrap these too; it would change only human-readable output. dive also prints a value on one line when its text, or its layout with the indentation, would take more than about 64 MB or 256 MB.
- **`\div` on negative numbers in a spec that extends only `Naturals`.** TLC then uses `Naturals`' own Java division, which rounds toward zero when the quotient truncates to 0: `(0 - 1) \div 2` and `1 \div (0 - 2)` are `0`, although `(0 - 1) % 2` is `1` and `(0 - 7) \div 2` is `-4`. With `Integers` loaded, `(0 - 1) \div 2` is `-1`, as `a = b * (a \div b) + (a % b)` requires. `-2147483648 \div -1` also wraps under `Naturals` instead of overflowing. Under `--compat=tlc` dive matches TLC exactly; with dive's default unbounded integers, `\div` is floored division under both modules (`RvNatDiv` in `crates/dive-value/tests/fixtures/`; the `naturals-division` corpus pins TLC's values for constant and state-dependent operands, which agree). A spec that relies on negative numbers should extend `Integers`.
- **"States generated" counts that depend on how a set is represented.** TLC counts every successor its enumerator produces, duplicates included. For `x' \in S` it walks `S` without normalizing it when `S` is a lazily represented set, so an element in both halves of a lazy `\cup` is generated twice:

  ```tla
  VARIABLE r
  Init == r = [a |-> 0]
  Next == r' \in [a : {1}] \cup [a : {1, 2}]
  ```

  The pinned TLC reports 10 states generated and 3 distinct: each of the 3 states generates `[a |-> 1]` twice and `[a |-> 2]` once. Writing the same set as `[a : {1, 2}]`, or as a set enumeration, gives 7. The count also depends on history: once TLC has compared, sized or fingerprinted the same set object, it caches a normalized copy and enumerates that instead. dive enumerates the normalized set in both profiles and generates 7 ([compat gaps](#compat-gaps)). An option could count distinct successors only (`NxInLazyCup` in `crates/dive-eval/tests/fixtures/next/`).
- **`-nowarning` changes the number of states generated.** Once an action has assigned every variable, TLC evaluates the rest of it as a plain Boolean instead of enumerating it, but only while warnings are on (`TLCGlobals.warn`, the default). With `-nowarning`, the same action enumerates the rest, so `x' = 1 /\ (TRUE \/ TRUE)` generates two successors instead of one. On `NxFastPath` the pinned TLC reports 7 states generated by default and 37 with `-nowarning`, for the same 4 distinct states. Initial states always take the shortcut. dive reproduces both (`Options::warnings`).
- **The order in which `\A` explores its bindings in an action.** For `\A i \in {1, 2, 3} : A(i)` in a next-state relation, TLC enumerates `A(1)` first and then `A(3)` before `A(2)`: it conses the remaining bindings onto its continuation list, last first (`NxForallOrder`). This decides which successor comes first when the `A(i)` assign variables. dive reproduces it.
- **Java overrides that disagree with the CommunityModules' TLA+ definitions.** TLC runs the Java override, never the definition, and dive does the same. Measured on the pinned TLC and CommunityModules `202610040242` (in `crates/dive-eval/tests/fixtures/specs/`):
  - `Bitwise!shiftR(n, pos)` is Java's `n >>> pos`, which uses only the low five bits of `pos`: `shiftR(16, 32)` is `16` and `shiftR(16, 33)` is `8`, where the definition gives `0` (`CmBitwise`). On negative numbers, outside the definitions' domain, `x ^^ y`, `Not` and `shiftR` follow Java's 32-bit two's complement (`(0 - 5) ^^ 3` is `-8`, `shiftR(-16, 2)` is `1073741820`).
  - `SequencesExt!LongestCommonPrefix` on strings assumes the first string of the normalized set is the shortest. TLC orders strings by when it first met them, not by length, so `LongestCommonPrefix({"q7q", "q7"})` fails with `String index out of range: 2` instead of returning `"q7"` (`ErCmLcpStringOrder`).
  - `BagsExt!FoldBag` folds in the order TLC happens to hold the bag in, which for a bag built with `:>` and `@@` is the order it was written. Dive folds in normalized key order by default ([bag fold order](#d-031-bag-fold-order)). TLC exploration order refuses when source order cannot be recovered.
  - `SetToBag` of a non-set reports its error as `BagToSet`'s (`ErCmSetToBagNonSet`).

  dive reproduces these in both profiles. An option could follow the definitions instead.
- **Errors inside `TLCGet`, `TLCEval` and other evaluating overrides are wrapped.** An error raised while TLC evaluates `TLCGet`, `TLCEval`, `ReplaceFirstSubSeq` or `ReplaceAllSubSeqs` (including in their arguments, and in the TLA+ definition TLC falls back to) is reported as `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` with the Java method's signature, around the actual error: `TLCGet(7)` with no register 7 is reported that way instead of as `TLCGet(7) was undefined.` (`ErCmTlcGetUndefined`, `ErCmTlcGetArgError`, `ErCmTlcEvalError`, `ErCmReplaceFallbackError`). dive reproduces the wrapping. An option could report the inner error alone.
- **String length in UTF-16 units.** TLC's `Len`, `SubSeq` and `Tail` on strings count UTF-16 code units, not characters (tlaplus#1076). dive counts the same way. It refuses a `SubSeq` or `Tail` that cuts a character of two units in half, which TLC keeps as half a character.
- **Quirks of TLC's `.cfg` reader.** TLC's model-configuration reader accepts some files that it will later fail on, and it reads some values in unexpected ways. Measured on the pinned TLC:
  - `CONSTANT N = -1` is not a negative number. TLC reads `-` as a model value, and then fails on the next line with "expecting = or <-" (`CFG_EXPECTED_SYMBOL`, exit 151). A cfg file has no way to write a negative integer.
  - `N = 2147483648`, or `N = \h1F`, stops TLC with an unexpected `NumberFormatException` (`GENERAL`, exit 255) instead of a configuration error.
  - `INVARIANT Inv1, Inv2` is accepted, with the comma read as an invariant name. TLC then fails with "The invariant , … is not defined".
  - `INIT NEXT` (a forgotten name) makes `NEXT` the initial predicate.
  - `{1,}}` is read as a set containing the model value `}`.
  - String values keep their escapes verbatim, so `"a\nb"` in a cfg is four characters, unlike the same literal in a module.

  dive matches TLC exactly, and adds warnings (`DIVE-C0100` to `DIVE-C0102`) where TLC accepts input it can never resolve. An opt-in `--cfg=strict` could reject these files. The cases are in `crates/dive-config/tests/fixtures/`. Earlier TLC versions did worse: a lexical error silently truncated the file, so TLC could report success while ignoring an `INVARIANT`. The pinned TLC rejects such files, and so does dive.

### Empty symmetry sets crash TLC

```tla
VARIABLE x
Init == x = TRUE
Next == UNCHANGED x
Sym == {}
```

With `INIT Init`, `NEXT Next` and `SYMMETRY Sym`, the pinned TLC exits 255
with GENERAL and an `IllegalArgumentException`, instead of explaining that
there are no permutations. SANY accepts the module. TLC's closure code
allocates a set of capacity `size - 1`, so zero or one function throws when
called directly; normal binding often disables the singleton case first with
warning 2300. dive refuses the empty declaration by name (the `SyEmpty`
capture is in `crates/dive-model/tests/fixtures/symmetry-group/`).

## Where dive is currently more limited than TLC

dive refuses by name where it cannot match TLC. These are the refusals.

- **Extremely deep nesting** (`DIVE-S0040`). dive refuses expressions nested more than 256 levels deep, and syntax trees more than 2,048 levels high (for example a chain of thousands of `+`). SANY accepts these. No module in the corpus comes close.
- **Very deeply nested values** (`DIVE-V0030`). dive refuses to print, to convert to JSON, or to compare, test for equality or test for membership with TLC's rules, a value nested more than 500 levels deep, such as `<<<<<<...>>>>>>`. Its own equality, ordering, hashing and fingerprints handle any depth, and so does dropping a value. TLC works recursively up to the limit of its JVM stack (`-Xss`). The limit keeps dive safe on a 2 MiB worker stack.
- **Very large sets.** dive enumerates at most 2^31−1 elements of a set, within the memory limit (`DIVE-V0020`). See also [D-082](#d-082-questions-about-sets-too-large-to-build). TLC's own limit is the same, from Java's `int` sizes. Larger sets that TLC handles without enumerating, such as `0..2147483646` in a state, are handled the same way in dive. When a model needs dive to enumerate a larger set, for example in an `ASSUME`, dive refuses by name in both profiles (`unsupported`, exit 3) and names the limit. A constant definition that reaches the limit at start-up is evaluated again where the checking path uses it, and there dive streams the set where it can. Where the pinned TLC reports its own error for the same overflow, such as the size of an interval beyond 32 bits, `--compat=tlc` reports TLC's error instead. TLC streams some of these sets element by element, for example a filter of `[1..5 -> 1..121]` in an `ASSUME`, and runs far longer.
- **Very deeply nested cfg sets** (`DIVE-C0030`). dive refuses a constant value in a `.cfg` file whose sets are nested more than 1,024 deep. TLC reads them recursively, and stops with a stack overflow at a depth that depends on its `-Xss` setting. No cfg file in the corpus comes close.
- **PlusCal re-translation during analysis.** When a module contains both a PlusCal
  algorithm and its translation markers, SANY re-translates the algorithm to check it
  against the translation.
  - Two outcomes of that check reject the module: an unterminated string in the algorithm,
    and `END TRANSLATION` without `BEGIN TRANSLATION`. `dive analyze` matches both.
  - SANY would also reject a module whose re-translation throws an unexpected exception.
    `dive analyze` does not re-translate (`dive translate` does), so it could accept
    such a module. No corpus module or mutant has shown this.
- **Evaluation refusals.** The evaluator refuses, naming the feature, instead of guessing:
  - a Java-overridden operator dive does not implement: Json file operations and representation-dependent Array/Object entry points, most of `TLCExt` (`AssertError`, `TLCCache`, `TLCFP`, ...), `Randomization!RandomSubsetSet`, and the CommunityModules operators `Combinatorics`, `Statistics!ChiSquare`, `VectorClocks!CausalOrder`, `GraphViz`, SVG layout and element serialization. `SVG!PointOnLine` works on literal stored records, as described in [modules](user/modules.md); other SVG argument forms refuse. TLC never uses these operators' TLA+ definitions, so dive does not either;
  - cases of implemented overrides whose TLC result depends on something dive does not track: TLC-order `BagsExt!FoldBag` on a bag of two or more elements, `Bags!BagOfAll` with an operator that has side effects, and the error a few `Bags`, `Functions` and `IsInjective`/`AntiFunction` cases raise when values TLC cannot compare meet in an order dive does not know;
  - `TLCGet` keys that read TLC's internal description of the run (`"spec"`, `"action"`, `"revision"`) or its JVM (`"-D..."`), the live counters (`"generated"`, `"distinct"`, `"queue"`, `"diameter"`, `"stats"`, `"duration"`) while states are being checked (they are provided while assumptions are checked), and `TLCSet("pause", TRUE)`;
  - the random operators when the evaluator runs without a model checker providing a random stream (for example `ASSUME`s evaluated on their own);
  - a function that TLC keeps unevaluated (`[x \in S |-> e]` over an infinite domain, or a recursive function) stored inside another value, when computing it could fail or has side effects;
  - enumerating `S \X T` or `[a : S]` with an infinite component and no empty one, a set too large to count when it is enumerated lazily, and `IsFiniteSet` of a lazily evaluated set, or of a set built from one, where the answer depends on comparing elements;
  - in `dive validate-trace`, a check of the trace that fails while comparing a lazily evaluated set, such as `S \cap T`, or a value that holds one: TLC may never make that comparison. The default profile refuses it too;
  - applying a function of 32 or more arguments to a value TLC cannot compare with its domain.

  An evaluation nested deeper than the depth limit is a resource limit, as TLC's stack overflow is.
- **Deep successor generation.** A rule of Next whose continuation runs more than once, such as `\/` or `\E` in the body of a conjunct `\A`, nests once per element. dive refuses by name when the nesting would use more than three quarters of its 1 GiB stack, past about 400,000 elements. TLC overflows its Java stack long before that. A `\A` body that only tests runs in a loop at any size, where TLC also overflows.
- **Successor-generation refusals.** The successor generator refuses, naming the case, instead of guessing the successors TLC would generate:
  - applying, as an action, a lazily evaluated function that has pending `EXCEPT`s or an argument outside its domain;
  - a built-in operator passed as an operator argument and applied as an action (`Op(\/)`);
  - `x' \subseteq S` where `S` is not a set.
- **`dive check` refusals.** dive checks invariants, deadlock, temporal properties with fairness, and `SYMMETRY`. With a temporal property, `SYMMETRY` is checked on the unreduced state space in both profiles ([D-005](#d-005-symmetry-with-liveness-uses-the-full-state-space)). TLC's reduced liveness checking (`--symmetry-liveness=tlc`) is refused. dive also refuses, naming the feature:
  - `POSTCONDITION`;
  - `--chaos`, and action composition (`\cdot`) with conjuncts after it or variables assigned before it ([D-022](#d-022-action-composition-works-by-default-with-its-tla-meaning));
  - with temporal properties: the explicit bounded final mode (`--lncheck final --lasso short`);
  - anything the binding stage or the evaluator refuses (for example `IOUtils`, Json file operations and the CommunityModules operators listed above);
  - evaluation errors whose exact TLC error class depends on where a value came from, which dive does not record. dive reports their messages but marks the deciding class as unverified.

  `ALIAS` is not applied to printed counterexamples: dive prints the states themselves, and says so. `dive simulate` renders the `ALIAS` beside each trace's states (the trace's `alias` array), but refuses an `ALIAS` that names no definition, and leaves a trace without a rendering, with a note, when evaluating the `ALIAS` fails, prints, draws or reads other runtime state. `dive simulate` does not evaluate a `VIEW`, so it does not report an error that evaluating the `VIEW` on a sampled state would raise. `dive simulate` runs with one worker; parallel simulation workers are refused.
- **Trace validation.** The validator refuses, naming the reason, instead of trusting the checker:
  - deadlock endings whose absence of successors the finite-cover check cannot decide. A concrete successor refutes the ending, and exhausting a complete finite cover validates it;
  - liveness claims that lack a complete named-property list, or need fairness or `ENABLED` facts the evaluator cannot decide on the trace's states, effects, or `VIEW` or symmetry closing evidence;
  - the final claim of an assertion failure or evaluation error outside the [supported error endings](user/traces.md#endings). The steps are checked;
  - a TLC `-dumpTrace json` document written under an `ALIAS` whose records do not contain the variables, and one too ambiguous to search exhaustively when no interpretation tried validates;
  - traces whose states leave variables unassigned (partial implementation traces), which need a search;
  - Rust typed states with names whose text and token do not match the model's interner (`DIVE-V0041`), opaque deferred values whose names cannot be inspected without running caller code (`DIVE-V0042`), or sets, records and functions sorted in the other profile's value order (`DIVE-V0043`). Build values with the model's interner and value order, decode a trace document against that model, or read the strings of another run with `Trace::with_strings_of`;
  - whatever the evaluator refuses, and reads of the live counters, which depend on the search, not on the trace. `TLCGet("level")` is the level of the state being checked (a primed `TLCGet("level")`, which TLC evaluates at the successor's level, refuses), and `TLCGet("config")` is provided when the run's `-seed` and `-fp` are known. Register reads, including `TLCGet("all")` and `TLCGet("all:named")`, and writes of a named register refuse during evaluation, because their values can depend on evaluations outside the trace. `TLCSet` of an integer register evaluates its arguments and writes nothing. Untaken calls are fine, and validation leaves caller registers unchanged;
  - every random draw made while checking the trace, even with the run's `-seed` and `-fp`: only the successor generator determines its stream position.

  A step label that names an operator with parameters is noted and not checked.
- **`VIEW` combined with liveness, beyond the state bound.** Core checks a temporal property on the `VIEW`'s classes, as TLC does, once it has proved that every state of a class behaves like the class's first state, with the data the `VIEW` drops never decided on ([temporal checking](user/temporal.md#temporal-properties-with-a-view)); `ewd998/EWD998ChanID` is checked this way in both profiles, with TLC's counts. A violation is reported with a counterexample of actual steps; it lists the closing successor after the loop (`"closure": "view"`) where TLC repeats the loop's first state. When the proof fails, the property is checked on the full state space instead ([D-058](#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)), and the check is refused by name when that does not finish within the run's budget or state bound.
- **TLC's exact liveness counterexample.** TLC picks its lasso through hash-table and SCC visiting order, which depends on the fingerprint polynomial. dive reports a deterministic short lasso that the validator accepts, with the same verdict and state-space facts. Each report names every property proved false on its own counterexample, so different valid lassos can name different sets. `--lasso tlc` is a usage error ([D-013](#d-013-a-deterministic-short-liveness-counterexample)).
- **Configurations embedded in a `.tla` file.** TLC can read a configuration from a `---- CONFIG Name ----` section of a `.tla` file. `dive parse --config X.tla` refuses this as `unsupported`.
- **Binding refusals.** Binding a specification to its configuration refuses, naming the feature:
  - values for an operator in the `.cfg` (`F(1) = 2`) when the entry names a module (`F(1) = [M] 2`), when its number of arguments is not the operator's, when the operator also has a plain value or a replacement (`F <- G`), or when the operator is one of the standard modules';
  - unknown or changed Java classes next to a module: TLC loads them as module
    overrides, while dive cannot run arbitrary Java. The exact Hanoi `Bits.class`
    has a native port ([D-024](#d-024-the-hanoi-bits-override-gives-the-one-worker-result-at-any-width));
  - TLC's undocumented `_PERIODIC`, `_RL_REWARD` and `_POSSIBLE` sections. A `_PERIODIC` entry is bound first, with TLC's errors for an undefined name (2229) or an operator with parameters (2228), and then refused: dive does not run the hook on TLC's wall-clock timer ([D-014](#d-014-periodic-liveness-checking-has-a-replayable-schedule));
  - a definition TLC evaluates at start-up that dive's evaluator refuses, when the result decides how the model is bound (it is named in the configuration, it is a conjunct of the behavior specification, or it prints or draws), or when the refused construct splits the next-state relation;
  - the few messages whose text depends on Java objects dive does not have (a Java override used as a configuration name, a state variable used as a conjunct of `SPECIFICATION`).

---

Independent replay refuses every random draw it meets while checking a supplied
trace. Seed and fingerprint settings describe how the model binds; they do not
allow random replay or a valid result.

## Temporal checking limitations

Temporal formulas can quantify over bounded function sets, record sets,
Cartesian products and subsets, and over closed pure filters and maps of them:

```tla
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Funcs == [{1, 2} -> BOOLEAN]
Live == \A f \in Funcs : []<>(x = f[1])
Domain == {f \in [1..2 -> BOOLEAN] : f[1] = FALSE}
LiveFiltered == \A f \in Domain : []<>(x = f[1])
```

TLC holds `Live` with 3 generated states, 2 distinct states and depth 2;
replacing `Next` with `UNCHANGED x` gives a liveness violation (exit 13) with 2
generated states, 1 distinct state and depth 1. `LiveFiltered` behaves the same
way, and with `Init == x = TRUE` and `Next == UNCHANGED x` it is violated with
the same counts. dive matches these in both profiles and stores, and every
violation validates. A filter captures the state in which its value was
created, and primed predicates use the successor state.

Domain size, construction work and Cartesian bindings are bounded separately,
using cardinality upper bounds charged before any predicate runs. Infinite or
opaque domains, oversized constructors, effectful or unresolved predicates,
non-filter deferred set operations and recursive local functions as domains
refuse by name. The eight paired function, record, product and subset models,
with TLC's captures, are in `crates/dive-api/tests/fixtures/lazy-domains/`.

Pure expression arguments such as `Identity([]<>x)` keep their caller context,
including a captured `LET` value or a substituted module body. A temporal
argument passed through an exported `INSTANCE` parameter refuses:

```tla
\* Inside the instantiated Leaf:
Identity(p) == p
Claim(p) == Identity(p)
\* At the root, after two INSTANCE substitutions:
P == I!Claim([]<>x)
```

TLC reports 2213, exit 255, at the inner formal for this (`TfInstanceHolds`
and `TfInstanceFails` in `crates/dive-api/tests/fixtures/temporal-forwarding/specs/`
pass SANY). A zero-arity
`Claim == []<>v` in Leaf with `Identity(I!Claim)` at the root works. Opaque
captured operators, recursive local-function domains and more complex `ENABLED`
scopes refuse. Operators passed by a Rust caller refuse unless their purity is
proved, and unknown or missing capture metadata and unchecked expression ids
refuse with typed errors; an evaluator built with an invalid redirect target
can still panic before reaching them.

TLC's liveness evaluator skips an action body on a subscript stutter, while
ordinary action evaluation checks the body first. dive follows TLC's liveness
order, also on replay. The order holds for `WF_v(A)`, `SF_v(A)` and a written
`<<A>>_v`, as in `[]<><<A>>_v`, so a `v` without a value ends the check also
where `A` is false: TLC stops with its error (exit 255), and Core refuses the
check with that error's message. There is one gap, with and without a `VIEW`:
TLC does not read `v` for a property `WF_v(A)` whose `A` is never enabled, and
reports success, where Core refuses. TLC evaluates `[A]_v`, and an `<<A>>_v` that
is an operator's argument, body first. The `step-subscript` corpus holds
these cases. The division-by-zero example and 36 controls are in
`crates/dive-liveness/tests/fixtures/probes/temporal-action-order/`.

### Runtime names in TLC order

A model such as `s' = (CHOOSE t \in {ToString(x), ToString(x+1)} : TRUE)`
observes the order in which strings are created at run time. TLC also creates
its configuration strings before assumptions: with `x \in 0..15` and the
invariant in `crates/dive-api/tests/fixtures/checker/runtime-names/DynamicStringOrder.tla`,
seed 7 stops at 23 generated and distinct states, and seeds 0 and 14 at 30.

Under TLC value or exploration order, reachable string constructors (including
tuple uses of operators that can also build strings, record-name constructors,
wrappers and native overrides) make the check run inline at one worker, with
the reason reported. The default canonical order stays parallel. Finite safety
simulation refuses these models in the TLC profile; default sampling works.

### Independent runtime-name trace validation

TLC's encounter order can depend on strings created while exploring states
outside a counterexample, and reading the counterexample itself creates
strings, so the order cannot be inferred from the trace.

In `crates/dive-trace/tests/fixtures/runtime-names/ReplayNames.tla`, TLC with
seed 0, fingerprint 0 and one worker completes safely with 3 generated states,
2 distinct states and depth 2. A forged trace `(x=6, s="unset") -> (x=6, s="7")`
claims an invariant violation; loading `"7"` before building `"6"` would change
what `CHOOSE` selects.

So TLC-order validation follows one rule. Names created when dive binds the
model (SANY's encounter order, constants and configuration, and the checker's
start-up names) have TLC's order. If decoding the trace or evaluating any check
creates a name after binding, the result is **unsupported: runtime string
encounter order**, whether the trace would otherwise be valid or not. This
applies to dive's documents, TLC's JSON documents, the Rust API, `ENABLED`
decisions, supplied lasso formulas and independent `ENABLED` predicates. On
`ReplayNames`, both the forged `"7"` trace and the real `"6"` behavior refuse
under `--compat=tlc`; the default profile accepts the real behavior and rejects
the forged step. Literal strings are fine, and so are models whose string
operators (`Tail`, `\o`, `SubSeq`, `ToString`) only build values from start-up
names, such as `MCCheckpointCoordinationFailure`. The checker's seed and
fingerprint strings are always known in the right order.

### Bounded parallel temporal capture

Temporal capture uses the requested workers for supported models and keeps
every accepted edge, including duplicates and already seen states, in the
inline order, so reports are identical at 1, 4 and 8 workers. At most eight
states are expanded per wave. A separate bound admits at most 65,536 successors
of one state by default; reaching it is a resource refusal with ordered partial
evidence. See [the bound](temporal-api.md#bounded-parallel-graph-retention).
`VIEW`, symmetry, randomness and stateful effects refuse during capture.

## D-018: A DFID zero exit may mean only a depth-bounded check

| | |
|---|---|
| **Kind** | Reporting; the specification's meaning is unchanged |
| **Default** | Report incomplete termination at an exhausted DFID bound |
| **TLC behavior** | `--compat=tlc` keeps TLC's exit status, with the incomplete scope reported |
| **Status** | implemented for pure safety models |

```tla
VARIABLE x
Init == x = 0
Next == x' = x + 1
```

This model has infinitely many reachable states. TLC's `-dfid 2` exits zero
after 2 states generated and 2 distinct, and `-dfid 4` exits zero after 7 and
4. Neither prints the completed-check message 2193. The help calls the argument
an initial depth, but it is a maximum level. `-dfid 0` and `-dfid 1` run only
initialization and exit 255.

`dive dfid` reports the level reached, partial counts and
`termination: depth-bound`, with `exhaustive: false` and `model_proved: false`.
A zero exit in the TLC profile is never a proof. See [DFID](user/dfid.md).

TLC rejects `-dfid` with more than one worker, or with temporal properties, as
a general error and exits 255. `dive dfid` refuses both by name,
`DFID multiple workers` and `DFID temporal properties and fairness`, with exit
3, in both profiles.

Even with seed 7, aril 3 and fingerprint index 0, TLC's `DfidBranch` produces
both `0,1,3` and `0,2,4` counterexamples: each `DFIDWorker` seeds a new Java
generator from its own fresh `nextLong()`, not from the command-line seed.
`dive dfid` reports every worker seed, so default runs replay, and
`--worker-seeds` labels a TLC-profile request as mixed. dive does not
reproduce TLC's fresh seed distribution.

## D-019: DFID can truncate a counterexample after switching initial roots

```tla
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == IF x = 0 THEN x' = 0 ELSE x' = 2
Inv == x < 2
```

**What TLC does.** `DfidRootsMixed` with `-dfid 6 -workers 1 -fp 0 -seed 7
-aril 3` reports invariant code 2110 and exit 12. When root 1 is explored
first, the printed witness is `1,2`, with 3 generated and 3 distinct states.
When harmless root 0 is explored first, TLC can instead print only `1`, with 4
generated and 3 distinct states. State 1 satisfies `Inv`, so the truncated
trace does not show the reported violation. `DFIDWorker` checks the next root
before resetting its traversal depth, so its invariant printer walks the
previous root's stack depth.

**What dive does.** `dive dfid` keeps the concrete path, returns `1,2`, and
reports the violation only after independent validation. `--compat=tlc` keeps
TLC's search and counts but never labels a malformed trace valid, and there is
no mode that prints TLC's truncated witness. The observations are in
`crates/dive-api/tests/fixtures/checker/dfid/`, where `oracle-controls.json`
lists the clean TLC runs.

## PlusCal limitations

The [translation guide](pluscal-translation.md) lists the supported constructs,
options and refusals. These are the differences from TLC's translator:

- TLC's grammar scanner accepts `(1]`, `[1)`, `<<1}` and `[1, end]`, because it
  counts delimiter nesting instead of parsing expressions. dive keeps those
  source slices and validates them when it translates.
- The minimal `process P = 1 variables x=self` translates in TLC with exit 0
  but leaves `self` unbound, and SANY rejects the output. dive refuses it in
  both profiles.
- A process with missing labels always needs `--label`, unlike a sequential
  algorithm, where TLC's translator adds the labels by default.
- Against TLC's translator, dive's PlusCal parser was compared on 222 inputs
  and markers: 200 give the same AST field for field, 13 are rejected by both,
  four differ at the macro-expansion stage, one times out in TLC's translator,
  and four are documentation markers that are not standalone inputs.
- Errors in public Rust contexts (an invalid evaluator redirect, a malformed
  lazy expression id) refuse with `DIVE-EVAL-C001` to `C005` before evaluation,
  and trace and predicate APIs reject metadata from another model. Opaque
  deferred Rust bindings refuse instead of running user code. The cases are
  in `crates/dive-api/tests/fixtures/public-context/`.

### Translator success does not ensure a valid TLA module

```tla
---- MODULE TranslatorName ----
(* --algorithm A
variable Next = 0;
begin L: Next := 1; E: skip; end algorithm; *)
====
```

TLC's translator exits **0** and prints a successful translation. Its output
then declares variable `Next` and operator `Next`, and SANY rejects the module.
Changing `Next` to `vars` has the same outcome, as do two `define` cases and a
shadowing `with` binder.

dive refuses generated-name collisions and binder shadowing it cannot resolve
before returning a module, and accepts a translation only if the whole module
passes syntax, name and level analysis, in both profiles. It does not rename
to avoid the collision.

## D-020: fair-algorithm checksums do not detect source edits

This source has the same algorithm checksum after changing `x=0` to `x=9`:

```tla
---- MODULE FairCRC ----
EXTENDS Integers
(* --fair algorithm A variable x=0; begin L:x:=1; E:skip; end algorithm; *)
====
```

TLC's translator emits pcal checksum **`7c28162a`** for initial values 0, 1 and
9 in both C and P syntax.
Their TLA-body CRCs are **`64f9cea5`, `7faa8ba4`, `a530a3ac`**.
Editing only the initializer in the translated file from 0 to 9
still gives **`NO_DIVERGENCE`** in all four C and P validator runs. This is a
missed source edit: `trans.performTranslation` and `Validator` hash `"fair"`
alone because of Java ternary-expression precedence.

**Status: TLC defect; no corrected checksum adopted.** dive writes TLC's
algorithm CRC for the procedure-free shapes it supports, including this
constant one, so the checksum does not prove the source is unchanged. When an
exact algorithm CRC is unavailable, rewriting disables that value and keeps the body CRC. `--checksums full` and `--checksums tla` both select this
best-effort policy in either profile. See [PlusCal](user/pluscal.md) and the
[block rewriting](pluscal-translation.md) contract.

## D-021: PlusCal checksums need the generation options

```tla
---- MODULE OptionCRC ----
EXTENDS Integers, TLC, Sequences
(* --algorithm A variable g=0;
process P \in {1,2} begin L:g:=1; E:skip; end process;
end algorithm; *)
====
```

TLC's `pcal.trans -wf OptionCRC.tla` keeps only two hexadecimal CRCs in the
translation header and does not record `-wf`. Here the pcal CRC is `247b4187`.
A fresh Validator without options reports `PCAL_DIVERGENCE_EXISTS` with no
edit; the same Validator with `-wf` reports `NO_DIVERGENCE`. `-sf` and inserted
or custom labels show the same false change. An explicitly `fair+` process
translated with `-nof` validates both ways, because the source keeps the
declared fairness even when the generated formula omits it. The Validator
reparses with its current options and the source's `PlusCal options (...)`
declarations, so declarations in the file validate without options.

**Status: TLC behavior; no corrected default.** For supported
procedure-free process shapes, dive derives exact CRCs from the options you pass
and reports `translation_options` on every replacement. The CLI rejects
repeated or conflicting fairness flags before loading. Supported source
declarations are honored as in TLC; unknown, malformed or conflicting ones
refuse by name. Keep the options with the artifact, and validate with the same
ones: a Validator run without them proves nothing about edits. Under
`--compat=tlc` the same CRC and options context applies. The fair-algorithm
weakness ([D-020](#d-020-fair-algorithm-checksums-do-not-detect-source-edits))
can also hide changes. See [source options](pluscal-translation.md).

A declaration inside a previous translation block is still read by TLC's
translator. dive refuses before masking the old block, instead of producing
output without the requested fairness
(`crates/dive-api/tests/fixtures/pluscal-source-option-masking/`).

### Bounded pure native operator arguments

Temporal checking accepts `Len`, `Head` and `Cardinality` as operator arguments
in pure constant and state predicates: TLC and dive both report exit 13 for
`Use(F(_)) == []<>F(x); Live == Use(Head)` with `x=<<FALSE>>`. Operators
passed as formals keep their caller scope and are inspected even when unused.
One with an effect refuses. Captured concrete values, such as
`<<[tag |-> "ok", vals |-> {a,b}], <<1,2>>>>` and configured string, model and
set constants, are supported within the existing 50,000 and 128 bounds; opaque
or cached providers, invalid namespaces and effects refuse. Rust callers must
supply sets, records and functions in the evaluator's stored value order.

### D-021 retained source-option errors and partial application

TLC's translator also continues after some source-option errors. In C and P
process examples, `PlusCal options (-wf, -sf)` prints an `Unrecoverable error`,
exits **0**, writes a translation and keeps the first weak-fairness setting.
`PlusCal options (-unknown)` also exits 0 and writes a translation after
reporting the unknown option, and an unterminated declaration can consume a
later `)` from the algorithm and apply a setting. dive refuses malformed,
unknown or conflicting source options before generating anything, instead of
applying them partly. A source declaration that overrides CLI fairness follows
TLC. A zero exit from a translator never proves the model or the artifact
([D-008](#d-008-results-are-data-and-diagnostics-are-built-for-people-and-tools)).

## D-022: Action composition works by default, with its TLA+ meaning

| | |
|---|---|
| **Kind** | Different answer (only for specs that use `\cdot`) |
| **Default** | `--action-composition=tla`: `A \cdot B` is evaluated, in successor generation, in expressions and under `ENABLED`, as TLA+ defines it |
| **TLC behavior** | `--action-composition=off`, selected by `--compat=tlc`: every use is TLC's error. `--action-composition=tlc` (also spelled `-Dtlc2.tool.impl.Tool.cdot=true`) asks for TLC with that switch; dive runs it with the TLA+ meaning, a [compat gap](#compat-gaps) |
| **Status** | default for a complete enumerable first stage followed by a deterministic tail that assigns each variable once from unprimed expressions; other shapes refuse by name. The symbolic strategies also accept guards, several successors and nested compositions |

**What TLC does.** TLC refuses `A \cdot B` ("The current version of TLC does not support action composition") unless its JVM runs with `-Dtlc2.tool.impl.Tool.cdot=true`, which enables what TLC calls an incomplete implementation. With the switch, TLC enumerates the states `t` that `A` leads to, then the states `B` leads to from each `t`. Two things go wrong:

- **It counts the intermediate states as generated, and so hides deadlocks.** TLC decides that a state is deadlocked when expanding it generated nothing. The intermediate states count, so a state whose `A` steps all lead to states where `B` is disabled is not reported:

  ```tla
  VARIABLE x
  Init == x = 0
  Next == (x' = x + 1) \cdot (x < 1 /\ x' = x + 1)
  ```

  `A \cdot B` has no step from `x = 0`, so this spec deadlocks at once. The pinned TLC (with the switch, deadlock checking on) reports success: 2 states generated (the initial state and the intermediate `x = 1`), 1 distinct state.
- **Conjuncts after the composition are also applied to the intermediate state,** and a variable assigned before it is pre-set in the intermediate state to its current value:

  ```tla
  VARIABLE x
  Init == x = 0
  Next == ((x' = x + 1) \cdot (x' = x + 1)) /\ x' = 2
  ```

  From `x = 0` the formula allows the step to `x = 2`. TLC also checks `x' = 2` against the intermediate state, where `x = 1`, generates nothing and reports a deadlock (1 state generated).

Without the switch, `TLCGet("-Dtlc2.tool.impl.Tool.cdot")` returns its own key; with it, `"true"`. Examples `FiniteMonotonic/MCCRDT` and `MCReplicatedLog` assume the latter.

**What dive does.** By default, dive evaluates `A \cdot B` with its TLA+ meaning: `s -> u` is a step iff some state `t` has `A` from `s` to `t` and `B` from `t` to `u`. Only the composed successors count as generated, so a state whose `A` steps all lead to states where `B` is disabled is a deadlock. Where the composition sits inside a conjunction (conjuncts after it, or variables already assigned before it), and for incomplete intermediate states, effects, nested or recursive composition and tails dive cannot prove deterministic, dive refuses by name instead of approximating. Duplicate final candidates still count. `TLCGet("-Dtlc2.tool.impl.Tool.cdot")` is `"true"` whenever composition is enabled. An explicit composition option wins over the profile in any flag order, and `options.action_composition` reports the setting. See [action composition](user/compatibility.md#action-composition).

Under `--compat=tlc` composition is off, as in TLC; add `--action-composition=tla` to keep it with the profile's other switches, temporal properties included. `--action-composition=tlc` runs the same TLA+ meaning: the report's `options.action_composition` is `tla`, `options.action_composition_requested` is `tlc`, and the profile is `tlc+overrides`. TLC's intermediate generated counts are not reproduced. DFID and simulation count only emitted successors.

**Replay and fairness.** In `tla` mode, replay accepts pure finite complete
intermediates with at most one complete tail successor, and applies a
nonstuttering test to the original-to-final edge. For
`A == (x'=1) \cdot (x'=0)` at `x=0`, the only composed edge is `0 -> 0`:
`ENABLED A` is true, `ENABLED <<A>>_x` is false, and `WF_x(A)` and `SF_x(A)`
hold on the stuttering word. TLC's experimental implementation reports both
queries true and both fairness properties false (exit 13, one-state stuttering
counterexample). Replay refuses `off` and `tlc` modes, effects, nested or unproved
compositions, partial states and nondeterministic tails. See
[trace validation](user/traces.md#language-notes).

**Measured.** In `crates/dive-eval/tests/fixtures/cdot/`:

| Probe | TLC with the switch (generated / distinct) | dive default |
|---|---|---|
| `CdNext` (top-level composition) | success, 65 / 18 | refused by name: the tail does not assign every variable |
| `CdDeadlock` (the first spec above) | success, 2 / 1 | refused by name: the tail does not assign every variable |
| `CdConj` (the second spec above) | deadlock, 1 / 1 | refused by name |
| `CdEval` (action property) | `Prop` violated, 5 / 5 | the same |
| `CdEnabled` (`ENABLED` in an invariant) | `Inv` violated, 2 / 2 | refused by name: the tail does not assign every variable |
| `CdOff` (no switch) | error 1000 | the same under `--compat=tlc` |

The `Reduction` example on the [compatibility page](user/compatibility.md#action-composition)
succeeds with 3 distinct states, 7 generated states and depth 2, where TLC with
the switch counts 13 generated states, including six intermediate ones.
`MCCRDT` and `MCReplicatedLog` hold their `Convergence` property in both
profiles. At one worker their generated counts leave out TLC's 450,000 and
5,808 intermediate states:

| Model | TLC (generated / distinct / depth) | dive, both profiles |
|---|---|---|
| `MCCRDT` | 1,350,001 / 25,000 / 16 | 900,001 / 25,000 / 16 |
| `MCReplicatedLog` | 17,425 / 1,363 / 13 | 11,617 / 1,363 / 13 |

The finite replay controls are in `crates/dive-trace/tests/fixtures/composition/`.

## D-023: Default process exits are distinct conformance observables

| | |
|---|---|
| **Kind** | Same answer; selectable exit convention |
| **Default** | TLC's process statuses, in both profiles |
| **Native option** | `--exit-codes native`: property violations exit 10 and rejected inputs 1 |
| **Status** | implemented |

```sh
dive check docs/user/examples/Counter.tla --config docs/user/examples/CounterViolation.cfg --exit-codes native --workers 1 --seed 7 --output json
dive check docs/user/examples/Counter.tla --config docs/user/examples/CounterViolation.cfg --workers 1 --seed 7 --fp 0 --output json
```

The same invariant violation exits 10 with the native convention and 12 with
the default TLC convention; both commands use the default evaluation. The exit
status is part of every comparison with TLC, and a finite temporal violation
that TLC reports with 2116 and exit 12 keeps that classification. See
[process statuses](user/checking.md#process-statuses).

## D-024: The Hanoi Bits override gives the one-worker result at any width

| | |
|---|---|
| **Kind** | Same answer, better path |
| **Default** | The exact Examples Hanoi `Bits.class` is replaced by a native signed 32-bit AND, and every worker count gives the one-worker result |
| **TLC behavior** | `-workers 1` |
| **Status** | implemented |

TLC at 4 workers reports 243 distinct states, 907 generated and depth 33 on
Hanoi, while its one-worker result is 233, 768 and depth 32, with the same
`NotSolved` violation (2110, exit 12). dive gives the one-worker result at
every width, with a validated 32-state counterexample. A changed, unreadable
or unknown class refuses by name. See [modules](user/modules.md).

## D-026: Run budgets stop a run with a structured result

TLC runs until it finishes or its JVM runs out of memory. A runaway liveness
check can occupy a machine for hours, and running out of heap prints
`SYSTEM_OUT_OF_MEMORY` and exits 1 or 255 with nothing to act on. dive bounds
every `dive check` by two budgets:

```sh
dive check Spec.tla --time-limit 10m --max-memory 8g --output json
```

- `--time-limit` defaults to `none` in both profiles, which matches TLC. Set
  it to bound a run.
- `--max-memory` defaults to `auto`, half of physical memory, in both
  profiles, including `--compat=tlc`. That is at least the footprint TLC gets
  by default (a quarter of memory for its heap, plus off-heap fingerprints).
  `none` removes it. Like the host-access grants of [D-017](#d-017-host-access-requires-explicit-grants), the ceiling is a
  host-resource exception to compatibility mode: it protects the machine and
  can only stop a run, never change a result. Its TLC spelling is `-Xmx`:
  `dive tlc -Xmx8g Spec` sets it, as does `--max-memory 8g`. An explicit
  `--time-limit` under `--compat=tlc` labels the profile `tlc+overrides`,
  because TLC has none.

When a budget runs out, dive stops and reports what it knows instead of a
verdict:

```json
{ "verdict": "stopped",
  "stopped": { "resource": "time", "limit": 600000, "observed": 600050,
               "elapsed_ms": 600061, "unit": "ms", "phase": "safety-search",
               "hint": "raise --time-limit, or pass --time-limit=none; ..." },
  "statistics": { "distinct": 81234567, "left_on_queue": 412,
                  "reported_by_tlc": false } }
```

The exit status is 5 under both `--exit-codes` conventions. `observed` is
when the budget ran out; `elapsed_ms` is when dive actually stopped, which can
be later because binding, `ASSUME` evaluation and a single long evaluation
(for example an `Init` whose domain must first be built) are not interrupted. A stop is never a
success, a violation or `unsupported`: nothing was proved about the model. To
get TLC's unbounded behavior, pass `--max-memory none`.

`dive simulate` and `dive dfid` accept the same time and memory flags, with the
same defaults. They report `result: stopped`, the phase and completed progress,
exit 5 and no verdict. Their clock starts after the model loads, and one budget
covers all traces or iterations, including validation; when it runs out,
remaining traces are skipped. See [simulation](user/simulation.md#run-budgets)
and [DFID](user/dfid.md#run-budgets).

`--max-states N|none` and `--max-depth N|none` bound discovered states and BFS
depth (initial states have depth one). Both default to `none`, as in TLC;
TLC's simulation `-depth` does not bound exhaustive search this way. Finite
settings under `--compat=tlc` report `tlc+overrides`. A new state past either
ceiling is not admitted, and the run reports resource `states` or `depth`, the
progress reached, `statistics.exhaustive: false` and exit 5. A finite graph
exactly at the ceiling can still finish normally. With temporal properties the
ceilings stop graph capture the same way, with no counterexample and no holding
result, while a violation proven at a completed level before the ceiling is
still reported. TLC has no such ceiling for liveness checking. See
[state and depth budgets](user/checking.md#state-and-depth-budgets).

## D-027: Hidden successors in ENABLED

Consider an action inside an instance that first chooses `a' \in {1, 2}`,
then removes the chosen value from `<<1, 2, 3>>` and requires `<<1, 3>>`.
For `ENABLED Step(a')` the second choice works. If the instance renames
`a`, TLC can reuse the first choice when reading the parameter again.
It then reports that no choice works. A local `LET Cut == a'` can have
the same effect.

By default Core and the symbolic strategies use the candidate being
tested. This can either reveal an initial invariant violation or remove
one, depending on whether the invariant requires the action to be
disabled or enabled. See the [seven cases](divergences.md#d-027-hidden-successors-in-enabled).
The check requires a closed action whose variables map to different root
variables. Each `ENABLED` is decided on its own. A constant of the instance
can have any constant value, as in `INSTANCE Y WITH x <- n, L <- 2`. `--compat=tlc` refuses a nonidentity instance mapping
under `ENABLED`. Trace validation checks each profile's own answer.

## D-028: Canonical finite sets

dive builds finite set literals and mapped sets as mathematical sets:
construction order, repeated elements and TLC's earlier normalization of the
same object do not change their identity. Both orders of
`{<<1>>, [a |-> 1, b |-> 1]}` are accepted in the default profile. This extends
[D-009](#d-009-comparisons-that-tlc-refuses-although-tla-answers-them).
A set whose identity depends on an equality TLA+ leaves open, such as
`{TRUE, 1}`, is never built: `x \in {TRUE, 1}` and `\A x \in {TRUE, 1} : P`
read its elements as written, and any other use, such as its `Cardinality`,
stops with `unspecified-value` ([D-062](#d-062-values-tla-leaves-unspecified)).
Comparing a set of functions over such a domain, as in
`[{TRUE, 1} -> {0}] = [{1, TRUE} -> {0}]`, or testing whether a function over
it belongs to one, refuses, because the trace validator cannot check the
answer.
A set holding two forms of one value keeps one of them: a string is a
sequence, so `""` and `<<>>` are one value and `Cardinality({"", <<>>}) = 1`
is TRUE. `e = e` is TRUE for any expression `e` without effects, even when
its value is one TLA+ leaves unspecified, such as `ToString({TRUE, 1})`.
Because `""` and `<<>>` are one value, `ToString` and `ToJson` give one text
for both: `ToString("")` is `"<<>>"` and `ToJson("")` is `"[]"`, also inside
other values, where TLC gives the text of the string. `--compat=tlc` keeps
TLC's text. Likewise `IsFiniteSet("")` is `TRUE`, as for `<<>>`, where TLC
reports an error. `CHOOSE`, `SetToSeq` and `FoldFunction` read `{"", "a"}` and
`{<<>>, "a"}` in one order.

An operator that reads a set in order gives no result where ordering the set
needs a comparison of values of different kinds, at any depth: `CHOOSE`,
`SetToSeq`, `FoldSet`, `FoldFunctionOnSet`, `FoldFunction`, `FoldSeq`,
`FoldBag`, `AntiFunction` and `ToString` stop with an evaluation error for `{<<1, 3>>, <<"a", 2>>}` and
`{{1, "a"}, {3}}`, and `ToJson` is refused. If `"a" = 1`, the first set is
`{<<1, 3>>, <<1, 2>>}`, whose order is the other way round. TLC stops at the
same comparison. TLC compares record fields in the order in which the module
first names them, and dive in alphabetical order. Where only another order than
dive's avoids the comparison, as for `{[a |-> 1, b |-> 2], [a |-> "x", b |-> 1]}`
with `b` first, dive refuses the set by name, and TLC may give a result. A
`CHOOSE` that one element satisfies still
gives that element, where TLC stops. `Cardinality`, `\in`, `\E` and `\A` do not
read the order. An operator that builds a bag or a set of components from
such values, as `SetToBag` or `ConnectedComponents`, gives its result, where
TLC stops.

The same rule gives `Append("", 1) = <<1>>`, `DOMAIN "" = {}` and
`<<>> \in STRING`. Concatenating a tuple and a string in either order works
when one is empty. For example, `<<>> \o "a"` is `"a"`. The other operand
must still be a sequence. These cases do not require individual characters.
Core with `--compat=tlc` reports TLC's errors. The symbolic strategies can
report a confirmed failure on a successor, but still refuse an initial
failure when Core cannot verify its error class. In the default profile
a state-dependent expression such as `(IF x=0 THEN "" ELSE "é") \o <<x>>`
can also give a symbolic refusal where Core reaches an error at `x=1`.

Canonical enumeration can also reduce generated counts. `NxInLazyCup`
(`r' \in [a : {1}] \cup [a : {1, 2}]`) generates 10 states in TLC and 7 in
dive; both find the same 3 distinct states at depth 2. This is separate from
exploration order ([D-010](#d-010-the-order-in-which-sets-are-explored)).
The symbolic strategies count the same way in both profiles: with
`s = [a : {1, 2}]` held in a variable, `x' \in s \cup {[a |-> 1]}` generates
7 states where TLC generates 10.

The same counts apply to `x' \in UNION {s, {[a |-> 1]}}` when `x` starts at
`[a |-> 0]` and `s` stays fixed. TLC generates 10 states. Core and the
symbolic strategy generate 7 in both profiles. All find 3 distinct states
at depth 2. If both inner sets are explicit record lists, as in
`UNION {{[a |-> 1]}, {[a |-> 1], [a |-> 2]}}`, TLC also generates 7.

This can also change the initial count. With
`Init == x \in ([a : {0}] \cup [a : {0,1}])` and `Next == UNCHANGED x`,
TLC emits `[a |-> 0]` twice and reports five generated states. Default Core
emits each initial record once and reports four. Both complete at depth one
with two distinct states. Nominal compat refuses this direct union. Writing
`x \in (LET S == ([a : {0}] \cup [a : {0,1}]) IN S)` in Init gives four
generated states in both Core profiles and five in TLC.

Symbolic powersets, function sets and sequence sets keep lazy membership and
streaming, so huge or infinite domains are not enumerated. Using a symbolic
definition as an element, function key or stored state can need an identity
dive has not established; such a check refuses, and symbolic structure is
never treated as inequality. The trace validator also refuses it, including in
traces that claim an evaluation error.

### Default outcomes and real errors

The validator builds sets the same way. The graph, product and projection
controls in the [registry](divergences.md#d-028-canonical-finite-set-construction)
whose answer depends on a set such as `{<<1>>, <<TRUE>>}` stop with
`unspecified-value` where TLC also stops; a product or record set with an empty
axis is empty whatever its other axes hold. Malformed graph fields, non-function arguments to
`AntiFunction` and empty arguments to `LongestCommonPrefix` still report their
errors. dive also reaches the non-set operand error in `UnknownFirstProjection`
and `PrefixUnknownFirst`.

Finite bag results use the same canonical construction for their materialized
keys. For instance, a message bag can have a record carrying an integer and
a record carrying a configuration as separate keys. Adding the same message
again increments its count. Direct comparisons during accumulation still use
the selected comparison semantics.

### Compat gaps

Under `--compat=tlc`, building a set can refuse before an operation TLC would
never perform: `graph-demand/SelfDemand`, `graph-empty-product/LazyEmptyProduct`,
`product-operations/FiniteRawAxisHistory` and
`set-conversion-demand/NormalizedProjectionSkipRaw` refuse with the mixed-shape
comparison gap. `--compat=tlc` keeps TLC's integer and name order but uses the
same canonical sets, and refuses mixed comparison shapes by name instead of
emulating TLC's construction history. `SeqProductSkipRaw`,
`MappedEmptySubsets`, `SeqProductFiniteSkipRaw`, `SeqProductFiniteDemandRaw`
and `MappedMixedSubsets` in `crates/dive-api/tests/fixtures/core-receiver-consumers/`,
and `OrderShortCircuit`, `SizeShortCircuit` and `ExcludedRawState`, are sets
TLC can leave unnormalized that dive refuses under `--compat=tlc`. These gaps
do not change the trace format or allow an unvalidated counterexample.

Some comparisons and memberships that TLC stops on are answered as TLA+
defines them even under `--compat=tlc`:

- The symbolic strategies (`symbolic`, `compiled` and `symbolic-path`): with
  `x = 0`, TLC exits 75 on the invariant `~(x \in [a : {x} \ {x}])`, because
  `x` is not a record. These strategies report that it holds. Core exits 75 or
  refuses the comparison by name.
- Core, when an empty set that TLC keeps unevaluated is part of another set:
  TLC exits 75 on the invariant
  `~(<<1, 1>> \in ((SUBSET {} \ {{}}) \X {1}))`, because 1 is not a set. Core
  reports that it holds.

## D-029: Predicate-witness counts

dive evaluates an applied recursive Boolean function in `Next` as a predicate
when its compiled plan, including indirect calls, has no effects or unknown
call targets. When several existential witnesses prove it true, they do not
each create another copy of the same successor:

```tla
Next == LET f[n \in 0..1] == IF n=0 THEN TRUE ELSE \E k \in {1,2}: f[n-1]
        IN f[1] /\ UNCHANGED x
```

With `Init == x=0`, TLC generates three states (Init plus two identical
successors) and dive two, with the same one distinct state, depth one and
successful verdict. Examples `byzpaxos/VoteProof.cfg` succeeds with 6,962
distinct states and depth 14 in both, generating 27,727 states in dive against
TLC's 318,877. Verdicts, distinct counts, depth, properties, error classes,
exits, queue counts and counterexample validity are unchanged.

A recursive operator that assigns no variable is tested the same way. One that
assigns a variable, or receives an operand such as `x'` that it may assign,
generates TLC's successors.

In the `OrError.cfg` control, the predicate is already true, so dive does not
evaluate a later `1 \div 0` alternative: it succeeds with 1 distinct and 2
generated states, depth 1, exit 0, where TLC reports division by zero (2179,
exit 255).

This entry lets dive skip an undefined arm only inside a recursive Boolean
predicate that assigns no variable and that an earlier arm or witness has
decided, as at `n = 0` in the guard `f[n \in Nat] == n = 0 \/ f[n - 1]`, so the
arm cannot change the answer. An undefined arm that could give another
successor stops the run with its error or is refused.

`--compat=tlc` uses the same evaluation and does not rebuild TLC's duplicate
witnesses; see [compat gaps](#compat-gaps). Plans with effects (registers,
randomness or output) or unproved calls refuse. Recursive evaluation, including
arguments, polls budgets and refuses beyond 64 active calls instead of
exhausting the stack. Escaping recursive functions, primed applications,
unproved captures, nested recursion and other unsupported contexts refuse by
name.

This is Core. The symbolic strategies walk the function's body as TLC does, so
they generate TLC's states: 318,877 for `byzpaxos/VoteProof.cfg`. Where TLC stops
with an error in an alternative it need not read, they stop or refuse.

## D-047: Forced Boolean formals

```tla
Use(p) == /\ p = TRUE
          /\ p
          /\ x' = x
Next == Use(x = 0 \/ x = 0)
```

TLC evaluates `p` once for `p = TRUE` and then reuses that Boolean for the
second conjunct, so it emits one successor. Without the first conjunct, TLC
expands `x = 0 \/ x = 0` as an action and emits two identical successors.
Core and symbolic search expand an argument used as an action, whatever an earlier
conjunct evaluated, so each emits two identical successors in both cases.

With `Init == x = 0`, TLC generates 2 states for this `Next` and dive 3, with
the same 1 distinct state, depth 1 and successful verdict. Nothing else
changes. `--compat=tlc` behaves the same way; see [compat gaps](#compat-gaps).
If a later disjunct of such an argument would raise an error, dive refuses by
name where TLC succeeds.

## D-048: Temporal formulas TLC refuses at start-up

```tla
Both == []<>(x = 0) <=> []<>(x = 1)
Moves == <><<Next>>_x
```

TLC stops on either property before it computes a state. For `Both` it prints
"TLC cannot handle the temporal formula" (2213): it has no conversion for
`<=>` when a side is temporal. For `Moves` it prints "Temporal formulas
containing actions must be of forms <>[]A or []<>A." (2214). Both exit 255.

dive checks them. `F <=> G` means both hold or neither does, and `<><<A>>_v`
means some step of the behavior is an `A` step that changes `v`. A violation
comes with a validated counterexample like any other temporal property. To
get TLC to check `Both`, write it as `(F => G) /\ (G => F)`, which both tools
accept and dive treats the same way.

`--compat=tlc` reports TLC's error, with its code, message and exit 255,
before any ASSUME is evaluated. The shapes next to these behave the same in
both tools: `=>` and `~` of temporal formulas, `[][A]_v`, `[]<><<A>>_v` and
`<>[][A]_v` are checked, and `<>A` or `[]A` of a bare action, `[]<<A>>_v`,
`<>[A]_v` and `<<A>>_v ~> P` are rejected when the module is analyzed.

TLC also stops with 2214 on a step property `[][A]_v` that an operator with
arguments gives inside a second instance, such as `I!Step(0)` where `I` defines
`Step(p) == A!Step(p)` with `A == INSTANCE G`. Through one instance it checks
it. dive checks both as step properties: a violation ends with exit 13 and
`action-property-violation`.

TLC also refuses `~(\A i \in {} : []TRUE)` with 2214. This is a limit of TLC:
nothing is in `{}`, so the `\A` is true, its negation is false, and every
behavior violates the property. dive reports that violation in both profiles.
TLC does the same for the equivalent `\E i \in {} : []TRUE`.

TLC evaluates a part of a temporal formula at start-up when it takes the part
for a constant. It misses a variable that only an operator argument reads: in
`<>(Sum2(LAMBDA a : a * x, {1, 5}) = 6)`, where a recursive operator in a `LET`
of `Sum2` applies the argument, or in `<>(Ap(Op, 2) = 3)`, where the
configuration replaces `Op` with an operator that reads `x`. TLC then stops with
"the identifier x is either undefined or not an operator" and exit 151, or with
exit 255 from a library operator such as `FoldSet`. dive evaluates such a part
in each state, also with `--compat=tlc`.

## D-050: One value per LET-bound draw

```tla
Init == x = 0
Next == LET s == RandomElement({1, 2}) IN x' = s + s
Inv == x # 3
```

In TLA+, `s` names one value, so `x'` is 2 or 4 and `Inv` holds. TLC
evaluates a `LET` that `Init` or an action binds around the expression
using it again at every use. Here it draws `s` twice and reaches `x = 3` on
most seeds, reporting a violation of `Inv`.

dive's default profile gives `s` one value per evaluation of the `LET`, so
this model succeeds. A `LET` inside the expression, such as
`x' = LET s == RandomElement({1, 2}) IN s + s`, is drawn once by both tools.
Both profiles refuse a draw used in two conjuncts. The default profile also
refuses a second use inside `ENABLED` or in a recursive operator, as in
`s = ENABLED (s /\ x' = 1)`, also when one of the uses is in the value of
another `LET` name. An operator's argument and a value that an `INSTANCE`
puts for a declaration follow the same rule. A substituted draw that reads no
variable, as in `INSTANCE M WITH s <- RandomElement({1, 2})`, also has the same
value in `s'` as in `s`; TLC draws it again there.

An action that a `LET` names is one action too: in `LET A == x' =
RandomElement(1..9) IN A /\ A`, `A /\ A` means `A`. TLC draws at each use, so
the step is lost most of the time. The default profile refuses a second use of
such a name in one evaluation, also in another disjunct or as `~A`, and a use
under a bound variable or after a conjunct with several successors. One use
runs, and an action without a draw is not affected.

`--compat=tlc` also refuses the other models where TLC would draw such a
binding more than once: a second use in the same conjunct, as here, a use
under a bound variable such as `x' = CHOOSE v \in S : v >= s`, and a use after a
conjunct with several successors, such as `x' \in S /\ y' = s`. The refusal
names the case. A binding used once, before any such conjunct, runs
with TLC's draws. The same rules apply to `Print` and `PrintT`, and to an
operator argument, except that TLC keeps an argument's value for a second use
in the same conjunct, so that use runs.

## D-061: General class at an initial invariant error

| | |
|---|---|
| **Kind** | Different error class |
| **Default** | In both profiles: report an invariant that fails to evaluate on an initial state with its general class, `TLC_NESTED_EXPRESSION` (2103) |
| **TLC behavior** | None: TLC reports the class its diagnostic second pass raises |
| **Status** | default |

```tla
VARIABLE s
Init == s \in {<<>>, <<1>>}
Next == UNCHANGED s
Inv == s[1] = 1
```

**What TLC does.** `Inv` fails to evaluate on `s = <<>>`. To report the error, TLC generates the initial states a second time (see [D-056](#d-056-counts-at-an-initial-invariant-error)). When the error comes from a tuple, record or function value built in that second pass, TLC reports `TLC_FINGERPRINT_EXCEPTION` (2147) with the original error inside it. Which class TLC reports depends on how it built the value, not on the specification.

**What dive does.** dive reports the error as `TLC_NESTED_EXPRESSION` (2103), with TLC's message, the initial state, and exit 75, as TLC's. The verdict is `evaluation-error` in both cases. In the JSON report, `tlc.verified` is false, because 2103 is not the class TLC reports here. Under `--compat=tlc` a note says so; this is a [compat gap](#compat-gaps).

**After the first states.** An invariant that fails to evaluate in a state that `Next` reaches is reported as `TLC_INVARIANT_EVALUATION_FAILED` (2111), exit 76, with a validated trace: every step is right and the invariant raises the error in the last state. TLC evaluates the step and the invariant again before it reports, and prints the class of what that second pass raises. dive reproduces the pass only on short searches over simple values. Elsewhere `tlc.verified` is false: dive prints the first error its search met and does not claim that TLC prints the same class. The same holds for an error of a constraint, an action constraint, an action property or a `VIEW`; `--compat=tlc` refuses some of these by name instead.

**Reproduce.** `IeoTupleErr`, `IeoTupleErr3` and `IeoScalarApply` of `init-error-order`.

---

## D-060: ENABLED of a subscripted action that leaves a primed variable free

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | Decided where `v` is the free variable or a tuple containing it; refused by name otherwise |
| **TLC behavior** | `--compat=tlc` reports TLC's error for a literal `ENABLED` in an invariant, constraint or property state predicate, and refuses fairness by name |
| **Status** | default |

**What TLC does.** `WF_v(A)` and `SF_v(A)` need `ENABLED <<A>>_v`. When `A` does not say what a variable of `v` becomes, TLC stops:

```tla
VARIABLES x, h
Next == x' = 1 - x /\ h' = (h + 1) % 3
B == x = 1 /\ x' = 0 /\ h = 2
Spec == Init /\ [][Next]_<<x, h>> /\ WF_<<x, h>>(Next)
Weak == WF_h(B) => []<>(x = 2)
```

TLC reports "The action formula A appearing in a WF_v(A) or SF_v(A) operator does not specify the primed value of the variable h occurring in the state formula v." It prints the same message for a literal `ENABLED <<B>>_h` in an invariant, a constraint or a property such as `[](~ENABLED <<B>>_h)`.

**What dive does.** In TLA+, `h'` may be any value when `B` does not constrain it, so a `B` step that changes `h` exists wherever `B` is enabled. dive decides `ENABLED <<B>>_h` that way wherever it is evaluated, when the subscript is the free variable or a tuple with it as a component, written directly or through a definition (such as `vars`), an operator applied to arguments (such as `Id(h)`), a `LET` or an `INSTANCE` (such as `I!Y`), up to 64 steps deep. It reports that `Weak` is violated, with a counterexample the trace validator checks, and checks invariants, constraints and properties that use such an `ENABLED` to the end. A subscript that only computes from the free variable, such as `<<h % 1>>` or `[a |-> h]`, may not be able to change, and a later conjunct such as `<<B>>_h /\ h' = h` reads the free value, so dive refuses those by name. Under `--compat=tlc` dive reports TLC's error for a literal `ENABLED` in a safety check, and refuses fairness by name, because it does not reproduce the state at which TLC's liveness pass raises it.

**Reproduce.** `enabled-free-primes` `FreePrimes/Weak.cfg` and `EnPred/PD.cfg`.

---

## D-070: EXCEPT at a model value

With `m1` an untyped model value, `[<<0, 1>> EXCEPT ![m1] = 2]` is `<<0, 1>>`
in TLA+: `m1` differs from every value, so it is not in the domain. TLC stops
with an error on a tuple, a record or a function on an interval such as `0..1`,
and leaves functions on the other sets we tried, such as `{1, 3}`, unchanged.

| Mode | Behavior |
|---|---|
| **Default** | Core and symbolic checking leave the value unchanged. |
| `--compat=tlc` | Symbolic checking reports `unsupported` for a tuple, a record, or a function on an empty domain or on consecutive integers. TLC accepts some such domains written as sets, such as `{0, 1}`. Core and trace replay leave the record unchanged. Core reports an evaluation error for the tuple and the function on `1..2`. For `2..3`, Core reports `unsupported` when independent replay cannot confirm the error. |

A typed model value such as `T_a` used in `[[a |-> 0] EXCEPT ![m1] = 2]`
with `CONSTANT m1 = T_a` causes an evaluation error in TLC and in Core's
default profile. With `--compat=tlc`, Core reports `unsupported` for the
membership test of a typed model value among strings.

## D-078: EXCEPT on an empty tuple

`[<<>> EXCEPT !.a = 5]` is `<<>>` in TLA+: the domain of `<<>>` is empty, so
no key is in it. TLC stops with "Attempted to access tuple at a non integral
index" at a key that is no integer. It also stops on a function over an empty
interval, such as `[i \in 1..0 |-> 0]`, and leaves `[s \in {} |-> 0]`
unchanged.

| Mode | Behavior |
|---|---|
| **Default** and `--compat=tlc` | Core and trace replay leave the empty function unchanged at every key. Symbolic checking does the same or reports `unsupported`, as for `<<>>` at a string. |

To find an update that never applies, check that the key is in the function's
`DOMAIN`.

## D-086: A level read through an operator argument

```tla
ApplyTo(F(_), k) == F(k)
Early(k) == TLCGet("level") < 3
Soon == ApplyTo(Early, 1)
```

`Soon` is true at levels 1 and 2 and false from level 3 on. TLC takes it for a
constant, because the level is read only through the argument `Early`. It
evaluates `Soon` once, at level 1, so `INVARIANT Soon` holds at every depth.

| Mode | Behavior |
|---|---|
| **Default** and `--compat=tlc` | `Soon` is evaluated in each state, at that state's level. `INVARIANT Soon` fails at level 3. The symbolic strategies may report `unsupported`. |

With `TLCGet("level") < 3` written in `Soon` itself, TLC and dive agree.

TLC also keeps the value of a definition that the configuration names. Take
`Lv == TLCGet("level")` and the line `CONSTANT C <- Lv`. TLC then reads `Lv` as
1 in `Init` and in every state, so `INVARIANT Low` with `Low == Lv < 2` holds at
every depth. It still reads `C` and `TLCGet("level")` at the level of the state,
which is 0 in `Init`. Without the configuration line, it reads `Lv` that way
too. dive always reads `Lv` at the level of the state, by default and with
`--compat=tlc`, so `INVARIANT Low` fails at level 2. The same holds for a
property such as `[](Lv < 2)`, and where a property passes `Lv` to an operator.

## D-089: A variable named through a selector

```tla
P == <<x, 1>>
Init == x = 0
Next == UNCHANGED P!1
```

`P!1` names the first component of `P`, which is `x`, so `Next` keeps `x`. TLC
does not take `P!1` for the variable. It evaluates `x'` before the step has
assigned it and stops with exit 75. The same happens for `UNCHANGED <<P!1>>`,
`UNCHANGED Q` with `Q == P!1`, `P!1' = x`, `(P!1)' = P!1`, and a label used as
a selector, as in `UNCHANGED P!it` with `P == <<it :: x, 1>>`. `Init` behaves
the same way: with `Init == P!1 = 0`, TLC stops before the first state.

A tuple of variables that an instance defines is a second case. With `V ==
<<a, b>>` in module `Two` and `J == INSTANCE Two WITH a <- x, b <- y`, TLC does
not look for the variables in `UNCHANGED J!V` or `[A]_(J!V)`. It compares the
tuple in both states and stops with exit 75 when `x` or `y` has no value yet.
An argument ends this: with `P(p) == INSTANCE Two WITH a <- y, b <- p` or
`F(p) == <<a, p>>`, dive compares `UNCHANGED P(x)!V` and `UNCHANGED J!F(y)` as
TLC does, and stops with exit 75 when a variable in them has no value yet.

| Mode | Behavior |
|---|---|
| **Default** and `--compat=tlc` | The step assigns the variables, and the check continues. `--strategy auto` does the same. The symbolic strategies may report `unsupported`. |

To check such a model with TLC too, write the variable itself, or assign it
first, as in `x' = x /\ UNCHANGED P!1`. For `J!V`, write the variables of
the root module, `UNCHANGED <<x, y>>`. A label on the whole operand, as in
`UNCHANGED (it :: x)`, works in both.

## D-071: A constant that is both substituted and a target

```tla
---- MODULE M ----
EXTENDS Naturals
B == 0 + 1
====
---- MODULE Spec ----
EXTENDS Naturals, M
E == 4
H == 0
```

```
CONSTANTS
    H <- B
    B <- [M] E
```

dive reads `H` as the body of `B`, which is 1, and `B` as `E`, which is 4.
TLC reads 1 for both, because computing the constant `H` overwrites the entry
on `B`. This holds under `--compat=tlc` too.

A module-scoped value can also be a target. For example, replace
`B <- [M] E` with `B = [M] 4`. In the default profile, `H` still reads 1
and `B` reads 4. With a declared `CONSTANT H`, TLC can overwrite the value
on `B` while computing `H`. For this value assignment, `--compat=tlc`
follows TLC and can report 1 for both. If the body of `B` is a numeral or
string literal, such as `B == 1`, both profiles and TLC read 4 for both
names.

---

## D-069: A self-referential substitution that never stops

```tla
Op == 1
B == Op + 1     \* with `CONSTANT Op <- B` in the cfg
```

`B` now calls itself without end. TLC fails with a Java `StackOverflowError`
(exit 255, or 75 when an invariant, `Init`, a `CONSTRAINT` or `VIEW` reaches
it). dive reports that it reached its recursion depth limit
(`unsupported`, exit 3), under `--compat=tlc` too.

---

## D-068: EXCEPT on a record at a tuple

`[[a |-> 1] EXCEPT ![<<1, 2>>] = 2]` is `[a |-> 1]` in TLA+: the record's
domain is `{"a"}`, a string is the tuple of its characters, and `<<1, 2>>` has
another length than `"a"`. TLC stops with "Attempted to access record by a
non-string argument".

| Mode | Behavior |
|---|---|
| **Default** | Core, symbolic checking and trace replay leave the record unchanged. |
| `--compat=tlc` | Core and symbolic checking report `unsupported`. |

A key that TLA+ does not decide, such as `1`, `TRUE` or `<<"a">>`, is an error
or a refusal in both modes.

---

## D-095: Standard operators of an instance with parameters

```tla
---- MODULE Y ----
EXTENDS Naturals
VARIABLE x
====
```

In a model with `A(x) == INSTANCE Y`, `A(n)!<(n, 3)` means `n < 3`. TLC passes
the `n` of `A(n)` to its own `<` as well and stops with an evaluation error.
This happens for every operator that TLC implements in Java, such as `+`, `..`,
`Len`, `Append` or `Cardinality`, and for `A(n)!Nat`.

| Mode | Behavior |
|---|---|
| **Default** | The operator gets its own arguments. |
| `--compat=tlc` | Refused by name. |

Passing such an operator on, as in `F(A!Len)`, is refused in both modes.

---

## D-094: Nat and Int of an instance in a LET

```tla
P == LET I == INSTANCE Naturals IN n \in I!Nat
```

For a variable `n` that counts from 0, `P` holds. TLC reports that it is
violated, and accepts `~P`: in a `LET`, `I!Nat` and `I!Int` are empty in TLC.
With `I == INSTANCE Naturals` at the top of the module TLC reads them as the
natural numbers and the integers.

The same happens with an instance of a module that extends `Naturals` or
`Integers`. Operators such as `I!+(n, 1)` or `I!Len(s)` are not affected.

| Mode | Behavior |
|---|---|
| **Default** | `I!Nat` and `I!Int` are the natural numbers and the integers. |
| `--compat=tlc` | They are empty, as in TLC. |

---

## D-092: Text of a large kSubset

```tla
ToString(kSubset(2, {2 * i : i \in 1..12}))
```

This set has 66 elements. TLC gives the string
`"{s \\in SUBSET ({2, 4, ..., 24}) : Cardinality(s) = 2}"`, as it does for every
`kSubset` with 64 or more elements, also in what `Print` writes. dive lists the
elements, `"{{2, 4}, {2, 6}, ...}"`, in both profiles. Below 64 the two agree.
The set itself is the same.

TLC also compares a `kSubset` with a `SUBSET` that is too large to list, as in
`kSubset(2, 1..64) # SUBSET (1..64)`. The default profile refuses that, and
`--compat=tlc` stops with the error TLC gives when an ordinary set
stands in place of the `kSubset`.

---

## D-090: Printed lines of a run that ends in a violation or an error

```tla
Init == x = 0
Next == PrintT(<<"from", x>>) /\ x' = x + 1
Inv == x < 2
```

`Inv` fails at `x = 2`. The search evaluates `Next` in the states 0 and 1, so
it prints two lines. To show the counterexample, TLC evaluates the steps of the
trace again and prints their lines again, six in all. dive rebuilds and confirms
the counterexample without printing.

| Mode | Behavior |
|---|---|
| **Default** and `--compat=tlc` | Each line is printed once, when the search evaluates it, in the order of one worker. The verdict, the violated property, the exit code and the counts are TLC's. |

A run that prints and also warns, such as about a variable changed under
`UNCHANGED`, lists the printed lines first and the warnings after them. TLC
writes them as they occur.

An evaluation error follows the same rule, also when it is in an argument of
`Print`, `PrintT` or `TLCSet`. TLC evaluates the failing state again to
describe the error, and prints again.

`TLCSet(i, v)` with an integer `i` follows the same rule. When no check reads
the register, the violation, deadlock or error is reported once the independent
validator has confirmed its trace. A run that ends this way after it read a
register that the search can write, or used a string key such as `"s:n"`, is
refused by name.

---

## D-091: Folds over a UNION with overlapping members

```tla
SumSet(UNION {0..2, {0, 2}})
```

The set is `{0, 1, 2}`, so the sum is 3. TLC gives 5: it does not build the
union first, and adds 0 and 2 once for each member that holds them.

This happens in `FoldSet`, `SumSet`, `ProductSet`, `ReduceSet`,
`FoldFunctionOnSet` and `SumFunctionOnSet` over `UNION {...}` or
`FlattenSet({...})` when members overlap and one of them is an interval such as
`0..2`, or when the members come from a `SUBSET` or a `kSubset`, as in
`UNION {q \in SUBSET Nodes : Cardinality(q) = 2}` or `UNION kSubset(2, 1..3)`.

It also happens when the set is made from such a union `U`:

- a part of it, as in `SumSet({i \in U : i > 0})` or `SumSet(U \ {1})`;
- an extension, as in `SumSet(U \cup {7})` or a fold over `U \X {1}`;
- a function over it, as in `SumFunction([i \in U |-> i])` or
  `FoldFunction(LAMBDA a, b : a + b, 0, [i \in U |-> 1])`.

`Cardinality`, `Quantify` and `SetToSeq` count each element once in TLC too.

| Mode | Behavior |
|---|---|
| **Default** and `--compat=tlc` | A fold takes each element of the set once. A claim about the sum can hold in dive and be violated in TLC, or the other way around. |

**Gap under `--compat=tlc`.** Trace replay refuses a fold over such a union
there, so a violation that depends on one is reported without a confirmed
counterexample. The default profile confirms it.

---

## D-066: Symbolic checks print nothing

TLC writes a line each time it evaluates `Print` or `PrintT`, as in a PlusCal
`print`:

```tla
Next == /\ x < 2
        /\ PrintT(<<"x", x>>)
        /\ x' = x + 1
```

The symbolic strategies work on sets of states and print nothing. The verdict
and counts are TLC's. A symbolic search can report an action assertion
and replay its counterexample silently. For the lines of a Core run, see
[D-090](#d-090-printed-lines-of-a-run-that-ends-in-a-violation-or-an-error).

---

## D-065: The violating successor of a wide next-state choice

```tla
Init == x \in {-1}
Next == x' \in 0..1000000000
Inv == x = -1
```

Both tools report that `Inv` is violated. TLC's counterexample stops at
`x = -1`, which satisfies `Inv`. dive's continues to `x = 0`, the state that
violates it. This holds under `--compat=tlc` too.

## D-064: Apalache's Gen and Guess

With `Apalache.tla` beside the spec, TLC reads the module's definitions:
`Gen(n) == {}` and `Guess(S) == CHOOSE x \in S: TRUE`. Apalache gives the two
operators other meanings, a bounded arbitrary value and an arbitrary element.

```tla
EXTENDS Integers, Apalache
VARIABLE s
Init == s = Gen(2)
Next == UNCHANGED s
Inv == s = {}
```

TLC reports no error here, and Apalache reports a violation of `Inv`. dive
refuses the model by name (`Apalache!Gen`, exit 3). A cfg that replaces the
operator, such as `CONSTANT Gen <- MyGen`, is checked with the replacement.
`--compat=tlc` gives TLC's result.

## D-063: Lexical EXCEPT binding

An `@` inside a local operator refers to the EXCEPT update where the
operator is written. In `AtLet` from the `except-lexical-at` corpus,
`G(n) == @ + n` is written inside the update of `f[1]` and called from
the update of `g[2]`. At `x = 0` its argument is 2 and its body reads
`f[1] = 10`. The sum is 12 and `Other` holds.

The pinned TLC uses `g[2] = 2` in the body as well, giving 4 and
violating `Other` on the initial state. The pinned golden records exit
12 and the one-state counterexample. Under the default profile, Core
and the symbolic engines use the lexical binding. Under `--compat=tlc`,
Core and trace replay use the update at the call site. The symbolic
engines refuse this case by name.

## D-062: Values TLA+ leaves unspecified

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | Answer what TLA+ determines; stop with `unspecified-value` where the result depends on an identity TLA+ leaves open |
| **TLC behavior** | `--compat=tlc` |
| **Status** | default |

TLA+ does not say whether `TRUE = 1`, `1 = "a"` or `<<1>> = [a |-> 1]`. A
correct spec's meaning must not depend on such silly expressions (Specifying
Systems §6.2). TLC errors on some of them and on some comparisons TLA+ does
answer, and builds other sets, such as `{<<1>>, <<TRUE>>}`, as if their
elements were distinct.

dive answers when TLA+ determines the result:

| Expression | dive | Why |
|---|---|---|
| `{1} = 1` | `FALSE` | no set contains itself (foundation) |
| `[a \|-> 1, b \|-> 1] = <<1>>` | `FALSE` | the domains differ in size |
| `TRUE \in {1, TRUE}` | `TRUE` | reflexivity |
| `\E x \in {TRUE, 1} : x = 1` | `TRUE` | `1 = 1` is a witness |
| `<<TRUE, TRUE>> = <<1, 2>>` | `FALSE` | `TRUE` cannot equal both 1 and 2 |
| `(TRUE = 1) /\ FALSE` | `FALSE` | `FALSE` decides the conjunction |
| `Cardinality({TRUE, 1}) > 0` | `TRUE` | the size is 1 or 2 |
| `Cardinality({{TRUE, 1}, {2}}) = 2` | `TRUE` | the two elements differ either way |
| `(TRUE = 1) /\ (TRUE # 1)` | `FALSE` | the conjuncts cannot both hold |

It stops with the `unspecified-value` error when TLA+ does not:

| Expression | Why |
|---|---|
| `TRUE = 1`, `1 = "a"` | TLA+ does not say |
| `<<1, TRUE>> = <<1, 3>>` | depends on whether `TRUE = 3` |
| `Cardinality({TRUE, 1})` | 1 if `TRUE = 1`, 2 otherwise |
| `Cardinality({a, 1})` with the typed model value `a = A_1` | 1 if `A_1 = 1`, 2 otherwise |
| `{TRUE} \ {1}` | `{}` or `{TRUE}` |

The error names the expression and both outcomes, for example "a set holding
TRUE and 1 has no determined size: they are one element if TRUE = 1 and two if
TRUE # 1; TLA+ does not say which". It uses TLC's evaluation-error exit code,
so the verdict agrees with TLC wherever TLC also errors. Its class is dive's
general `TLC_NESTED_EXPRESSION` (2103), reported with `tlc.verified` false. In a
temporal property on an initial state it is `TLC_INITIAL_STATE` (2102, exit
255), also with `tlc.verified` false. Some specs that TLC completes now stop with it because their result
depends on such a set: the controls listed under
[D-028](#d-028-canonical-finite-sets).

This holds wherever a formula is evaluated, including `Init`, `Next` and
`ASSUME`: a conjunct, disjunct or `\E` binding whose value depends on such an
equality stops the check only when the others do not decide the result.
In an action or `Init`, this applies to conjuncts that follow each other with
no assignment between them, however the conjunction is written: `x = "a"` before
`x > 0` is decided when `x > 0` is false, on one line or as a list.
If a later conjunct itself fails, the first unspecified comparison's error is
reported, as in TLC: `x = "a"` before `Head(<<>>) = 1` exits 75. A conjunction
that is false however TLA+ decides the comparisons is false even then:
`y = "b" /\ ~(y = "b") /\ 1 \div 0 = 1` is `FALSE`. Both hold for every
conjunction, including those in invariants. A conjunction is refused by name when
dive cannot decide an earlier conjunct, such as an `IF` that has a value under
one reading and an error under another. `ENABLED` of an action that fails after
an unspecified comparison is refused by name. For example,
`ENABLED ((CASE 1 = "a" -> TRUE [] OTHER -> Head(<<>>) = 1) \/ TRUE)`
is refused because one reading reaches the empty sequence. With `FALSE`
in place of `Head(<<>>) = 1`, both readings give `TRUE` for the disjunction.

When connectives alone do not decide, dive evaluates the expression again
under each consistent way of deciding the equalities it meets: `TRUE = 1`
true, and also `{TRUE} = {1}` and `<<TRUE>> = <<1>>` with it, or `TRUE = 1`
false. If every way gives one answer, that is the answer:
`{TRUE, 1} \in SUBSET {TRUE, 1}` and
`Cardinality({TRUE, 1}) \in {1, 2}` are `TRUE`. If two ways give different
answers, dive stops with `unspecified-value` naming both:
`"a" \in Nat` is `TRUE` if `"a" = 0` and `FALSE` if `"a"` is no integer.
If an answer may depend on which of two identified values an operator
sees, as with `ToString`, or if the search
needs more than 10 such equalities or 64 ways, dive stops with
`unsupported: undecided-unspecified-dependence` instead of guessing. An
operator with an effect, such as `TLCSet` or `Print`, in a branch of an `IF`
whose condition TLA+ leaves open stops with
`unsupported: effect-in-unspecified-branch` before it runs. An
action whose next value depends on such an equality, such as
`v' = IF TRUE = 1 THEN 1 ELSE 2`, stops with
`unsupported: state identity depends on an unspecified value`.

States that store `<<TRUE>>` and `<<1>>` are two states, as in TLC, and a
step between them changes `v` for `[A]_v`, `<<A>>_v`, `WF_v`, `SF_v` and
`ENABLED <<A>>_v`. A subscript whose own value is open but kept by the step,
such as `x = 1` with `x = TRUE` and `x' = x`, does not change.

A function whose keys are consecutive integers, such as a tuple or
`[i \in 1..3 |-> i]`, is an exception: applied to an argument of another kind, as
in `<<4, 5>>["a"]`, it stops with TLC's error for an argument outside the domain,
although TLA+ does not say whether `"a" = 1`. A function with other keys stops
with `unspecified-value` there.

A set such as `{TRUE, 1}` can still be part of another value: a set element,
a tuple item, a record field, a function's value or a function-set domain.
Uses that do not need its size answer: `TRUE \in [e |-> {TRUE, 1}].e`
is `TRUE`, and `Cardinality([{TRUE, 1} -> {0}])` is 1 because there is one
function into `{0}` whatever the domain. `Cardinality([e |-> {TRUE, 1}].e)`,
`Cardinality([{TRUE, 1} -> {0, 1}])` and a state that stores such a record
stop with `unspecified-value`.

Set operators keep such a set as written. `\cup`, `\cap`, `\`, `UNION`,
`{x \in S : P}` and `{e : x \in S}` over it give a set whose membership is
strong-Kleene: `TRUE \in {1, 2} \cup {TRUE}`, `"none" \in Nat \cup {"none"}`,
`2 \in {TRUE, 2} \ {1}` and `TRUE \in {x \in {TRUE, 1} : x = TRUE}` are
`TRUE`, and `\A x \in {TRUE} \cup {1} : x \in {TRUE, 1}` holds.
`Cardinality({TRUE} \cup {1})` and `{TRUE, 1, 2} \subseteq {TRUE, 1}` stop
with `unspecified-value`.

Every operand is still evaluated. `{3} \in (SUBSET (1..2) \ Head(<<>>))` stops
with the error of `Head(<<>>)`, as in TLC, although `{3}` is not in the first
set. The condition of a filter over a set that TLC lists counts too, for every
element: `{2} \in (SUBSET (1..2) \ {k \in {{1}} : Head(<<>>)})` stops with the
same error.

An expression that has a value under one way of deciding an equality and fails
under another also stops the check wherever it is evaluated, with
`unspecified-value` or the refusal:
`{3} \in (SUBSET (1..2) \ {IF 1 = "a" THEN 1 ELSE Head(<<>>)})`.
`1 # "a" \/ (IF 2 = "a" THEN Head(<<>>) = 1 ELSE TRUE)` is `TRUE`: `2 = "a"`
matters only if `1 = "a"`, and then it is false. If all readings give a
Boolean but disagree, a later operand can still decide the result. A
failure under even one possible reading prevents that, and an operand that is no
Boolean under one, as `IF 1 = "a" THEN TRUE ELSE 5`, counts as a failure. A reading
that dive cannot evaluate prevents it too, unless dive knows that no reading makes the expression fail.
It knows that of operands that have a value and are joined by `/\`, `\/`,
`=>`, `<=>`, `~`, `IF`, `CASE` or a quantifier: `("a" \in Nat /\ x < 7 \div (x + 1)) \/ TRUE`
is `TRUE`. Where a part has no single value, dive knows it of comparisons, Boolean operators, quantifiers, filters, `IF`,
`CASE` with `OTHER` and integer sums over values of the right kind:
`"a" \in Nat \/ TRUE` is `TRUE`. Operators that can fail, as `\div` and
`Head`, count only in a part that reads no variable, parameter or bound name.
Such a part is evaluated once, with a fixed limit on the work. So
`(IF "a" \in Nat THEN 7 \div 2 ELSE 1) > 0 \/ TRUE` is `TRUE`, and dive refuses
the same formula with `7 \div (x + 1)` by name. It also refuses one with an
operator that has an effect, as `(PrintT("p") /\ "a" = 1) \/ TRUE`.

When the domain of a filter such as `{k \in ({"a", 2} \ {1, 2}) : P(k)}`
may contain an element, dive checks the condition for that element too.
A failure there does not count if the element can only be in the domain by
being equal to another value that dive takes the elements from. For `\cap` these
are the values of the first set, if dive can list it. In
`{k \in ({"a", 1} \cap {"b", 1}) : k > 0}`, `"a"` can only be 1, which stands beside
it. In `{k \in ({"a", 1} \cap {2, 1}) : k > 0}` it may also be 2, which is only in
the second set, and the check stops with the error, as TLC does.
Trace validation refuses this extra check if it could run an effect such as
`PrintT`.

A value of another kind than every element of a set of functions, records,
tuples or sequences, or than every element of `SUBSET S`, is in it only if it
equals one of them, which TLA+ does not say. Such a membership is `FALSE` when
the set is empty and stops with `unspecified-value` otherwise:

| Expression | dive |
|---|---|
| `1 \in {1, 2} \X {3}`, `1 \in [a : {1}]`, `TRUE \in [{1} -> {2}]` | `unspecified-value` |
| `1 \in Seq({1})`, `1 \in SUBSET {1}`, `<<1>> \in SUBSET {1}` | `unspecified-value` |
| `1 \in [{} -> {}]`, `1 \in SUBSET {}` | `unspecified-value`: `[{} -> {}]` is `{<<>>}` and `SUBSET {}` is `{{}}` |
| `1 \in {1} \X {}`, `1 \in [a : {}]`, `1 \in [{1} -> {}]` | `FALSE`: the set is empty |

TLC stops with an error on all of these. A string in such a set, or a set
that holds a function or a string, is decided under each way of deciding the
equalities, as above; so is a membership in an expression that connectives
alone do not decide.

An empty part decides a product, record set or function set whatever the other
parts are: `{} \X {0, TRUE}` is `{}`, and with `F` for
`[({} \X {0, TRUE}) -> Nat]`, which is `{<<>>}`, dive answers these where TLC
stops with an error:

| Expression | dive | Why |
|---|---|---|
| `{1, "a"} = F` | `FALSE` | `"a"` is not the empty sequence |
| `[z : 7, a : {}] = {}` | `TRUE` | an empty field leaves no record |
| `(1..3) \subseteq F` | `FALSE` | 1 and 2 cannot both be `<<>>` |

TLC reads the fields of a record set in the order in which the module first
names them and stops at one that is not a set. In dive an empty field decides,
in any order: `[z : 7, a : {}]` is `{}`, where TLC stops with an error.
A product is read from the left in both, so `7 \X {}` is an error.

The library operators that compare elements decide as connectives do:
`Contains(s, x)` is `TRUE` when some element of `s` equals `x`, whatever
the others; `IsPrefix(s, t)` is `FALSE` when a pair of elements surely
differs; `IsInjective(f)` is `FALSE` when two values are surely equal.
When an open comparison decides one of them, as in
`Contains(<<TRUE>>, 1)`, dive stops with
`unsupported: undecided-unspecified-dependence`.

`--compat=tlc` keeps TLC's comparisons and errors.

Membership in a difference from `Nat` or `Int` is decided without building
the set. When `x` is outside the left operand, the right one is not
evaluated, so `x \notin Nat \ {1 \div 0}` with `x = -1` is `TRUE`. TLC
evaluates the operand first and stops with the division error. The symbolic
strategies answer this in either profile.

Membership in a set of records with a field set that is read by member, such
as `[a : Seq(S)]`, tests the fields in alphabetical order and stops at the
first that fails. TLC tests them in the order it first met their names, so
with `S == [z : Seq(0..2), a : Seq({0})]`, `[z |-> 5, a |-> <<1>>] \notin S`
is `TRUE` in the symbolic strategies and an error in TLC, which tests `z`
first. Likewise a value that is not a record is not in `[a : {1}, b : {}]`,
which is empty, where TLC stops with an error.

## D-059: Liveness under a VIEW whose steps into one class differ

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | In both profiles: each step between two `VIEW` classes keeps its own truth values |
| **TLC behavior** | None: TLC labels a pair of kept states by the first step it generates between them |
| **Status** | default |

**What TLC does.** With a `VIEW`, TLC keeps one state per `VIEW` value and one truth value per action formula for each pair of kept states, taken from the first step it generates between them. When two steps lead into the same class and only one of them is a fairness action's step, TLC's answer depends on which one `Next` generates first:

```tla
VARIABLES x, y
Jump(v) == x' = 1 - x /\ y' = v
Next == IF Reverse THEN Jump(1) \/ Jump(0) ELSE Jump(0) \/ Jump(1)
A == x = 1 /\ Jump(1)
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next) /\ SF_<<x, y>>(A)
Bad == []<>(x = 9)
View == x
```

`Bad` is false on every fair behavior. With `Reverse = TRUE`, TLC reports the violation. With `Reverse = FALSE`, it records the step into `x = 0` as one that is not an `A` step, finds no fair cycle, and reports success.

**What dive does.** dive checks the `VIEW`'s classes once it has proved that every state of a class behaves like the state kept for it (see [temporal properties with a VIEW](user/temporal.md#temporal-properties-with-a-view)), and gives each step its own truth values. It reports the violation in both orders, with TLC's counts. The counterexample is made of actual steps, which the trace validator checks; its loop may close on the `VIEW` (`"closure": "view"`). Under `--compat=tlc` dive does the same, a [compat gap](#compat-gaps).

**Reproduce.** `liveness-quotient-primary` `ViewTwinTargets/Forward.cfg`.

---

## D-058: Liveness under a VIEW that merges states that behave differently

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | In both profiles: when dive cannot prove that a `VIEW` keeps a temporal property's answer, check the property on the full state space and report `view_liveness` as `concrete` |
| **TLC behavior** | None: TLC always checks the property on the states its `VIEW` keeps |
| **Status** | default |

**What TLC does.** With a `VIEW`, TLC keeps one state per `VIEW` value, the first it finds, and checks temporal properties on those states only. When the `VIEW` drops data that a temporal formula, a fairness condition or an action reads, the kept states do not behave like the states they stand for, and TLC can miss a violation or report one that the specification does not have:

```tla
VARIABLES x, c, z, w
Init == x = 0 /\ c \in {0, 1} /\ z = 0 /\ w = 0
Next == /\ x' = (IF x = 2 THEN 2 ELSE x + 1 - c)
        /\ c' = c /\ z' = 1 - z /\ w' = 1 - w
Spec == Init /\ [][Next]_<<x, c, z, w>> /\ WF_<<x, c, z, w>>(Next)
Prop == <>(x = 2)
DropC == <<x, z>>
```

With `VIEW DropC`, both initial states have the same `VIEW` value. TLC keeps the one with `c = 0`, which reaches `x = 2`, and reports success. From `c = 1`, `x` never moves, so `Prop` is false.

**What dive does.** dive first tries to prove that every state behaves like the state kept for its `VIEW` value (see [temporal properties with a VIEW](user/temporal.md#temporal-properties-with-a-view)). When the proof holds, the property is checked on the kept states, with TLC's counts. When it fails, dive checks the property on the full state space, as if there were no `VIEW`. It reports the result with the full state space's counts, `view_liveness` set to `concrete`, and the reason the proof failed. A violation has an ordinary counterexample, which the trace validator checks. If the full state space does not finish within the run's budget or its state bound, the check is refused by name, with the reason the proof failed. The state bound is `--max-states`, or 1,000,000 distinct states when it is not given. Under `--compat=tlc` dive does the same, a [compat gap](#compat-gaps): TLC's answer on such a `VIEW` is not reproduced.

An action property `[][A]_v` is a temporal property too. TLC checks `A` only on the steps out of the states it keeps, so `PROPERTY Prop` with `Prop == [][c' # 0]_vars` holds under `VIEW DropC` when `c` cycles through 0, 1 and 2: the step out of `c = 2` is never taken. When there is no other temporal property, dive proves the `VIEW` for `A` in the same way: a success stands with TLC's counts when `A` reads only data the `VIEW` keeps, and is otherwise checked on the full state space. A violation found on the kept states is a real step and is reported with TLC's counts.

Invariants and `[]P` properties are treated the same way. With `INVARIANT Inv`, `Inv == c # 2` and `VIEW DropC`, TLC never keeps the state with `c = 2` and reports success; dive cannot prove the `VIEW` for `Inv`, checks the full state space, and reports the violation with its full-state-space counts.

An evaluation error that only a merged state raises is reported too. With `Inv == Len(<<1 \div (h - 5)>>) = 1`, a `VIEW` that drops `h`, and `h` equal to 1 in the kept state and 5 in a merged one, TLC reports success; dive cannot prove the `VIEW`, checks the full state space and reports the division by zero. The proof computes an operator on dropped data only when it is defined for every value of the kinds that data has in the class. A gap remains under `--compat=tlc`: integer overflow of 32-bit arithmetic on dropped data is not counted, so a merged state that would overflow is not detected.

A `VIEW` used as an abstraction, such as `View == x % 2` over a counter `x` that grows without bound, keeps states whose steps differ, so dive cannot prove it. Such a run is checked only when the proof holds or the full state space finishes within the bound; otherwise it is refused by name, also when nothing is configured to check, because a state the `VIEW` merges could raise an error in `Next`. TLC reports success on the kept states.

Only a success is proved this way. A run that ends otherwise under a `VIEW`, with a violation or an error, reports what its search found first, as TLC does, so its result can differ from the run without the `VIEW` when an initial state the `VIEW` merges would raise an error that the search never evaluates.

A `VIEW` that drops the common prefix of the sequences of one function, such as the Examples `MCDistributedReplicatedLog`'s `DropCommonPrefix`, is proved by shifting instead: dive shows that each class behaves the same whatever the dropped prefix is, and reports TLC's counts. Under `--compat=tlc` that proof refuses an action or property that reads the length of a dropped prefix, which TLC's 32-bit integers bound, so such a model runs the uncertified fallback to the state bound, as without the proof, before refusing.

**Reproduce.** The `Unsound.cfg` models of `view-liveness-certificate`: `ActionReadsDropped`, `AtomReadsDropped`, `BoxReadsDropped`, `InvariantReadsDropped`, `CounterSomeMembers`, `EnabledReadsDropped`, `GuardReadsDropped` and `SuccessorDepends`.

---

## D-057: Stop requests in simulation

```tla
StopAfter ==
    TLCGet("config").mode = "simulate" =>
    \/ TLCSet("exit", TLCGet("duration") > 1)
    \/ TLCSet("exit", TLCGet("diameter") > 100)
```

Configured as a `CONSTRAINT`, as in the Examples `SmokeEWD998`, this stops
a simulation after about a second or after 100 traces. Under `dive simulate`:

- `TLCGet("diameter")` is the 1-based number of the trace being sampled in
  the run's seeded sequence, and 0 in `Init` and the initial states' checks.
  At 1 worker this is TLC's value. TLC counts the traces of each worker
  separately, so at several workers its value depends on which worker ran
  the trace; dive's does not, and the seed reproduces it.
- `TLCSet("exit", TRUE)` ends the run once the position that requested it has
  been expanded and checked; no successor of that position is added. The
  report is `stopped` (exit 5, like a `--time-limit` stop) with the reason, for example
  `TLCSet("exit", TRUE) stopped the run in trace 101`, and never a success:
  the traces it did not sample were not checked. A violation found before
  the stop decides the run with its validated trace. TLC reports success.
- `TLCGet("duration")`, the whole seconds since the run started, is read only
  as an operand of a comparison (`<`, `<=`, `>`, `>=`, `=`, `/=`) that is
  itself the condition of `TLCSet("exit", ...)`, as above. There it can only
  choose when the run stops, so the seed still reproduces every trace that was
  sampled. Anywhere else, including through a definition or inside a larger
  condition, it refuses by name, because elapsed time would change a result.

The trace validator reads the trace number from the document's
`trace_number`. Under `--compat=tlc` the same rules apply; this is a
[compat gap](#compat-gaps).

## D-056: Counts at an initial invariant error

```tla
VARIABLE s
Init == s \in {<<>>, <<1>>}
Next == UNCHANGED s
Inv == s[1] = 1
```

`Inv` fails to evaluate on `s = <<>>`, the first initial state both TLC and
dive generate. TLC reports the error after 2 states generated and 1
distinct; dive reports 1 generated and 1 distinct. TLC's extra state comes
from how it reports the error: it generates the initial states a second
time to find the error's location, and when that second pass fails inside a
tuple, record or function value, it counts the rest of the initial states
too. dive reports the counts at the point where the error was found. Under
`--compat=tlc` this difference is a [compat gap](#compat-gaps).

## D-055: Early stop on a safety-only property

```tla
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
P == [](x = 1 => [](x = 1))
```

`P` is violated as soon as `x` leaves 1, so `x = 0, 1, 2` is a prefix that no
behavior can extend to satisfy `P`. TLC prints `Temporal property P was
violated` with the finite trace `x = 0, 1, 2, 0` and exits 12, after 4
generated and 3 distinct states. dive reports the 3-state `bad-prefix` word
`x = 0, 1, 2`, exit 12, with the same counts. Before it stops, dive expands
every state at the depth of the word's last state, so a deadlock, `Next`
error, `Assert`, invariant or `[][A]_v` violation found there is reported
instead, as without the property. TLC can stop partway through that depth, so dive's
counts can be larger than TLC's on a model of any size. Because dive looks
for the word on a schedule (every level up to 4096 states, then each time the
count doubles, and the last level), on a model larger than 4096 states its
stop can come at a later level than TLC's, and a deadlock, `Next` error,
`Assert`, invariant or `[][A]_v` violation found in between is reported in
place of the property, with the exit code TLC gives that violation (13 for
`[][A]_v`). `dive validate-trace` checks that no extension of the word
satisfies the property before dive reports it. `--strategy symbolic`
and `compiled` find the word at any size, but check the whole model for
deadlocks, invariant violations and violated `[][A]_v` properties first and
report one of those in place of the property, even when it is deeper. A
property that no behavior satisfies, such as `~<>TRUE`, is reported before that
search, as in TLC. `--strategy symbolic-path` looks for the word within each
path bound in turn, after the safety violations within that bound, and reports
no counts.

This applies when there is no fairness. With several properties, as in TLC,
one that a finite prefix refutes ends the check, whatever the others are.
When prefixes refute more than one, dive reports the shortest prefix and
names a property it refutes, which can be another than the one TLC names.
When Core can tell that TLC stops at a property with no value on an initial
state, as for `<>S`, it reports that error first; otherwise it reports the
prefix ([D-076](#d-076-two-faults-one-in-a-temporal-property)).

`--strategy symbolic` and `symbolic-path` check a conjunction such as
`y = 1 /\ [](y = 0)` in parts. When the parts fail on different initial states,
TLC reports the state it reads first, with exit 13 for the first part and 12 for
the second. These strategies report the `[]` part, exit 12.
`--compat=tlc` takes the same stop; the trace length, the counts and, past
4096 states, a safety error reported in place of the property are a [compat
gap](#compat-gaps).

## D-053: A later Next error under a temporal property

```tla
Init == x = 3
Next == x' = IF x = 3 THEN 0 ELSE 1 \div x
Spec == Init /\ [][Next]_x
Live == <>(1 \div x = 1)
```

TLC checks `Live`'s state predicate on `x = 0` as soon as it generates it
from `x = 3`, and reports that division by zero with a 1-state behavior and 1
state left on the queue. dive reports the division by zero in `Next` at
`x = 0`, with the 2-state behavior and an empty queue. Both are errors in the
specification, and `dive validate-trace` confirms both reports.

The same holds for an error in `Next` on an initial state, and for every kind
of state and temporal property: a forgotten `UNCHANGED` or a wrong field name in
`Next` is reported with its trace whether or not the configuration names a
`PROPERTY`.

The two errors need not have the same class. If `Live` were
`<>(Assert(x # 0, "tab") /\ x = 7)`, TLC would report the failed `Assert`
(exit 14) and dive the division by zero (exit 255). dive reports a `Next`
error it reaches, and validates independently, whichever error TLC's search
order would name first.

`--compat=tlc` reports the `Next` error only when no other error can come
first: the erroring state is the only state outside Init, and every temporal
formula, fairness included, evaluates to a Boolean there and on every initial
state. Otherwise it refuses by name, as it does for this example; see
[compat gaps](#compat-gaps).

A successor that leaves a variable unassigned (2109) follows
the same rules, and so does an error of a constraint or of a step property
`[][A]_v`. As in TLC, that includes an error of `A` on a step that changes
nothing.

An error in a part of a temporal property or of a fairness condition, such as
`<>(r.typo = 1)`, is reported with a shortest behavior that ends in the state or
with the step where the part fails. TLC's behavior can end one state earlier,
and its error can be another one. dive reports the error only when a property
needs the value of that part: with `(n = 9) => <>P` and `n = 0` at the start,
TLC reports an error in `P` and dive refuses by name (exit 3). When the part
fails first where no property needs it and later where one does, as in
`(n = 1) ~> P`, dive reports the later state and TLC the first one.
`--compat=tlc` refuses all of these by name.

A specification with such an error can also have a deadlock or violate an
invariant. With `x` in `{0, 1}` at the start, no step and the property
`(1 \div x = 1) ~> (x = 1)`, TLC reports the division by zero and dive the
deadlock, with its trace and a note on the property's error.

With one temporal property violated and another one that cannot be evaluated,
TLC reports the error (exit 255), and dive does too with a trace to it, unless
the behavior it finds gives the other property a value. Where no behavior needs the part that fails, as in
`(n = 9) ~> ([f |-> n].g = 1)` when `n` is never 9, dive reports the violation
(exit 13), with a note on the other one. Where a violated `<>[]P` or `~[]<>P` of
a state predicate comes first and a later `<>[]P`, `<>[][A]_v` or `~[]<>P` has the
error, TLC stops at the violation (exit 13) and dive reports the error.

A property can also be violated whatever the value of its own part that fails.
`~(<>(n = 0) \/ []<>(1 \div n = 0))` is false on every behavior that starts with
`n = 0`. When no property needs the value of the part, dive reports the
violation with a note on the part. TLC reports the violation in some of these
formulas and the error (exit 255) in others. In
`[]<>(n = 0) \/ []<>(1 \div n = 0)`, neither reads the second part in a state
where the first is true. `--compat=tlc` refuses the other forms by name.
The same holds when the part is the action of `WF_v(A)` or `SF_v(A)`, or an
`ENABLED A`: dive reports the violation when the property is false with each of
them true and with each of them false.

`dive simulate` reports the violation too when the trace that violates one
temporal property gives another one no value, with a note on the other.
`--compat=tlc` refuses such a run by name.

## D-049: Inductive-safety proofs

```sh
dive check Receipts.tla --strategy symbolic --prove-inductive --output json
```

TLC establishes safety by visiting every reachable state, and its success
report gives the number it visited. dive's symbolic strategies can also prove
safety by induction: the candidate holds in every initial state, every action
preserves it, and it implies the requested safety obligations. For a named
property proof, the obligation is the selected invariant. The report then says
`proof: "inductive-safety"`, exits 0 and gives no state counts, because no
states were enumerated. A `symbolic-path` row with `--k-induction` says
`verdict: "inductive-safety"` and `model_proved: true`.

The cost of such a proof depends on the size of the invariant and the actions
as decision diagrams, not on the number of reachable states, so it can prove
models whose reachable set no search could enumerate. The result holds for
the configured constants.

If an obligation fails, the report says `proof: "inconclusive"` and names it,
with exit 3. The state that breaks the obligation may be unreachable, so this
is not a violation; run a search with the same strategy, or `dive check`, for
a concrete counterexample.

Only an explicit `--strategy` gives this verdict: `--prove-inductive`,
`--verify-predicate`, `--property-proof`, `--strategy finite-induction` and
`--strategy symbolic-path --k-induction`. TLC has no counterpart, so
`DIVE_COMPAT=tlc` does not change it, and `--strategy finite-induction` refuses
`DIVE_COMPAT=tlc`. See [symbolic checking](user/symbolic.md#prove-safety-by-induction).

## D-030: Finite symbolic safety evidence

`dive check --strategy symbolic`, `compiled` and `occupancy`, and `auto` when
it selects one of them, search the complete reachable set with a finite
representation instead of Core's explicit breadth-first search. When `auto`
selects Core, the report is Core's.

An exhaustive symbolic search reports the generated and distinct counts and
the depth at its fixed point, the same numbers TLC reports. When the model has a violation, it reports an
independently validated counterexample of the shortest depth at which any
violation exists, and omits explicit prefix counts.

The symbolic strategies check a whole breadth-first layer, every invariant on
each of its states and deadlock on each, before expanding it. TLC stops at the
first violation it meets while expanding states one by one. So the symbolic
report can name a different genuine violation: another state of the same
layer, another invariant, or a deadlock instead of an invariant, possibly at a
smaller depth than TLC's:

```tla
VARIABLE x
TypeInvariant == x \in {"a", "b", "c", "d"}
Init == x = "a"
Next == \/ x = "a" /\ x' = "b"
        \/ x = "a" /\ x' = "c"
        \/ x = "b" /\ x' = "d"
Safe == x # "d"
```

With `INVARIANT TypeInvariant` and `INVARIANT Safe`, TLC and `dive check`
report `Safe` violated by `a`, `b`, `d` at depth 3. `--strategy symbolic`
reports a deadlock at depth 2 on `a`, `c`, which is also a real execution of
the model and validates independently. Both answers are correct: the model is
unsafe.

At a stop, TLC and Core report as depth the deepest level admitted before the
stop, which can exceed the counterexample's length. The symbolic search
checks the whole layer, deadlock included, before taking its image, so no
deeper layer exists when it stops, and its depth is the violation's layer.
With `Init == x \in {0, 10}` and `Next == x = 0 /\ x' = 1`, TLC and Core
expand `x = 0` first, admit `x = 1`, then find `x = 10` deadlocked: depth 2,
a one-state trace. `--strategy symbolic` reports depth 1 for the same trace
(`DeepLast` in the `depth-at-stop` corpus).

A violation row's `depth` is the number of states in its counterexample. TLC's
depth counts only states that satisfy `CONSTRAINT`, so when the violating
state lies outside the constraint, TLC and `dive check` report one less: with
`Init == x = 0`, `Next == x' = (x + 1) % 6`, `CONSTRAINT x < 3` and
`INVARIANT x # 3`, both report depth 3 for the four-state counterexample
ending in `x = 3`, and `--strategy symbolic` reports depth 4. The same holds
when the last step fails an `ACTION_CONSTRAINT`. When another
state of the same layer satisfies the constraint, TLC's depth depends on
which state it inserts first, so the symbolic search does not try to
reproduce it. The occupancy strategy
also reports the number of reachable population vectors and exact counts as
decimal strings. Proofs are described under
[inductive-safety proofs](#d-049-inductive-safety-proofs). Use `dive check`
without `--strategy` for Core's usual report and checking order. See
[symbolic checking](user/symbolic.md).

<a id="d-030-bag-fold-order"></a>

## D-031. Bag fold order

`FoldBag(op, base, bag)` visits keys in canonical order under the default
exploration order, once per occurrence. For example, a decimal-digit fold over
`(3 :> 1) @@ (1 :> 2)` gives 113. Pinned TLC visits 3 first and gives 311.
The order can change the value of a noncommutative fold, a side effect, or
which error is reached first. With `--explore-order=tlc` the checker refuses
when TLC’s historical bag order cannot be recovered.

## D-036: Simulation checks implied initial properties

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | Checked on every initial state a simulation keeps, reported as 2108 |
| **TLC behavior** | Not reproduced; documented gap under `--compat=tlc` |
| **Status** | implemented for `dive simulate` |

With `PROPERTY x = 1` on a spec whose initial state has `x = 0`, TLC's
`-simulate` exits 0: it never checks a state-level property in simulation,
while model checking reports error 2108. `dive simulate` checks it on every
initial state, after the invariants and before the constraints as
`dive check` does, and reports the same 2108 with a one-state trace that the
trace validator checks. A property without a value in an initial state is the
error 2102, as in `dive check`. Both profiles do this, because skipping a
configured property would report a sample as clean when it is not. The
receipts are `crates/dive-sim/tests/fixtures/temporal/oracle.json` U12 and
its model-checking control B-U12, and the `simulation-stops` corpus models
`ImpliedInitOverride` and `ImpliedInitPlain`. The Examples `SmokeEWD998`
reports 2108 for `TDSpec`: one of the initial states `SmokeInit` draws has a
message pending, which `TDSpec`'s `Init` rules out.

## D-037: Simulation closes loops only on equal states

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | A loop closes only on an equal state; `VIEW` and `SYMMETRY` do not affect simulation |
| **TLC behavior** | Not reproduced; the same rule applies under `--compat=tlc` |
| **Status** | implemented for `dive simulate` |

TLC's simulation closes a liveness loop when two states have the same
fingerprint. Under `VIEW` that is the view's fingerprint, and under
`SYMMETRY` the symmetric one. Two measured results:

- `x` toggles while `y` counts up to 3 with weak fairness, `VIEW x`, and the
  property `<>(y = 3)`. Every behavior reaches `y = 3`, yet TLC reports a
  violation: its loop goes back from `x = 0, y = 2` to the initial state,
  which only has the same view.
- `x` alternates between two symmetric model values `a` and `b` with weak
  fairness, and the property `<>(x \notin {a, b})` is false on every
  behavior. Without `SYMMETRY`, TLC reports the violation; with it, TLC's
  simulation reports none, because the cycle `a, b, a` looks like stuttering
  at `a`, which weak fairness rules out.

dive's simulation treats `VIEW` and `SYMMETRY` as having no effect on
simulation and closes a loop only when a state equals an earlier one, in both
profiles. Every reported loop is then a real behavior that the trace
validator checks: dive reports no violation in the first example and reports
the `a, b` lasso in the second.

## D-038: Simulation reports how much of a property it checked

| | |
|---|---|
| **Kind** | Same answer, more report |
| **Default** | Per-property checked and undecided counts in `statistics.properties` |
| **TLC behavior** | Not applicable; report fields only |
| **Status** | implemented for `dive simulate` |

TLC's simulation checks a liveness property only on traces that return to an
earlier state or stop. When every trace is cut by `-depth` first, for example
`<>(x = 10)` on `x' = x + 1` at depth 5 or a three-state cycle at depth 2,
TLC reports success exactly as when it checked every trace. dive's simulation
reports, for each property, how many traces gave a fair behavior on which it
was checked and how many could not decide it, and why
(`statistics.properties`). It never reports that a property holds.

## D-039: Extending traces cut by the depth

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | `--liveness-extend auto`: extend an undecided trace by up to `--depth` steps, and report `bad-prefix` refutations |
| **TLC behavior** | `--liveness-extend 0` or `--compat=tlc` |
| **Status** | default for `dive simulate` |

A trace that reaches `--depth` while a temporal property is still undecided on
it continues, by up to `--depth` more steps, until it returns to an earlier
state or stops. TLC always ends the trace at `-depth`. Every violation
found this way is a real behavior and is validated, and every extra step is
checked like any other. `--liveness-extend N` sets the number of extra steps;
`--liveness-extend 0`, or `--compat=tlc`, ends every trace at the depth as TLC
does.

The default profile also refutes a temporal property on a finite prefix that
no extension can satisfy, such as `x = 0 .. 4` for `(x = 0) => [](x < 4)`,
and reports it as a `bad-prefix` word. TLC's simulation refutes only `[]P` and
`[][A]_v` parts on a prefix. As for those, the prefix is not required to
extend to a fair behavior. `--compat=tlc` does not look for bad prefixes.

## D-040: Sampling from unbounded sets

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | `--sample-unbounded geometric`: draw members of `Nat`, `Int` and `Seq(S)` with a stated, seeded distribution |
| **TLC behavior** | `--sample-unbounded off`, and the default under `--compat=tlc`: GENERAL 1000, "not enumerable" (exit 255 under TLC exit codes) |
| **Status** | implemented for `dive simulate` |

`x \in Nat` in `Init`, or `\E n \in Nat : x' = x + n` in `Next`, makes
TLC's `-simulate` and `-generate` fail with "not enumerable" (receipts G3 to
G6 in `crates/dive-sim/tests/fixtures/temporal/oracle.json`). dive's
simulation draws one member of such a set instead, wherever a generator would
have enumerated it: `x' \in S`, or an `\E` that assigns variables. `Nat` is
drawn from a geometric distribution with mean 8 (`--sample-mean N` changes
it), `Int` as a geometric magnitude with a uniform sign, and `Seq(S)` with a
geometric length and elements drawn from `S`. Tuples, records and functions
over a finite domain are drawn component by component, and a finite component
uniformly. The draws come from a stream keyed by the seed, the trace number,
the step, the action and the attempt, so `--seed` reproduces them at any
worker count, and the traces of a spec that draws nothing are the same as
without sampling.

Each drawn value is a member of its set, so every trace is a behavior of the
specification. A trace records the values it drew for an `\E` as the step's
`witnesses`; the trace validator checks that each one is a member of the set
and uses it to prove that the `\E` holds. It never uses a witness to conclude
that an `\E` is false. Nothing is claimed about values that were not drawn.
When no value drawn at a step leads to a state, the step is drawn again up to
8 times, then the trace ends early; this is counted in
`statistics.traces_stalled` and is never reported as a deadlock. The report's
notes name the distribution, the seed and every set that was sampled, with
the action that drew from it (`statistics.sampled_sets`).

Sets with no stated distribution keep a named refusal: `SUBSET Nat`, a union
or filter with an infinite part, `STRING`, and function sets with an infinite
domain. A boolean quantifier over an infinite set, such as
`~(\E n \in Nat : P(n))` or `\A n \in Nat : P(n)`, is never sampled,
because one draw cannot decide it: it reports TLC's error, as in TLC. An
infinite set inside `ENABLED` is not sampled either.

## D-041: Constructed initial states in simulation

| | |
|---|---|
| **Kind** | Opt-in option |
| **Default** | Off: Init is enumerated once and every initial state is checked, as in TLC |
| **TLC behavior** | The default, in both profiles |
| **Status** | implemented for `dive simulate --constructive-init` |

TLC's `-simulate` and `-generate` enumerate every initial state before the
first trace, so a spec whose Init has a billion states never starts (G2
enumerates a million). `dive simulate --constructive-init` builds each
trace's initial state with randomized Init choices instead, the way
`--generate` builds successors, and checks it as an enumerated one is
checked. Init is never enumerated, so such a spec starts at once. The cost is
that an initial state that violates an invariant is found only if some trace
constructs it, where enumeration finds it on the first run. When no
alternative of Init gives an admitted state, the result is the same 2118 or
2256 error as with enumeration, because the construction searches every
alternative before giving up.

## D-042: Every simulation trace as a file

| | |
|---|---|
| **Kind** | Opt-in option |
| **Default** | The report keeps the deciding trace and 10 others |
| **TLC behavior** | `-simulate file=PREFIX` and `-dumpTrace json\|tla`, described below |
| **Status** | implemented for `dive simulate --trace-dir` |

TLC's `-simulate file=PREFIX` writes each trace that violates nothing to its
own module, named by worker and trace number. It does not apply `ALIAS`, and
the module header holds the whole path, so the file does not parse. Only
`-dumpTrace json FILE` or `-dumpTrace tla FILE` writes the violating trace,
with `ALIAS` applied. Nothing checks the traces, and which traces a worker
writes depends on the worker count.

`dive simulate --trace-dir DIR` writes every trace, including the deciding
one, to `DIR/trace_<id>.json` (or `.tla`). Each trace is validated
independently and written as it commits, in trace order. The files are the
same at any `--workers`. `--trace-format json` and `--trace-format tla` write
TLC's `-dumpTrace` layouts. When the `ALIAS` is a record, it replaces each
state, as in TLC. Under `--compat=tlc` the files match the pinned TLC's dumps
byte for byte (`crates/dive-sim/tests/fixtures/trace-formats`), with two
differences:

- a state's fields are in declaration order, where TLC's follow its internal
  name table;
- the `tla` module is named `trace_<id>` after its file, so it parses.

In dive's default profile, a record value also lists its fields in canonical
order, where TLC keeps the order of the record expression.

`--trace-ids A..B` samples only traces `A` to `B`. A trace depends only on
the seed, the options and its number, so these are the traces, files and
verdicts that a larger run gives for those numbers.

On each violation, TLC also writes a trace exploration module,
`<Spec>_TTrace_<n>.tla`. dive does not write one; this is a known gap.

## D-043: Eventually-always properties on sampled traces

| | |
|---|---|
| **Kind** | Different answer (TLC is unsound) |
| **Default** | Each property is evaluated on the trace's own behaviors |
| **TLC behavior** | Not reproduced; documented gap under `--compat=tlc` |
| **Status** | implemented for `dive simulate` |

TLC's `-simulate` reports `<>[]P` violated on traces that satisfy it, when
`P` is false before the part of the trace that repeats. On
`0, 1, 2, 1, 2, ...` with weak fairness, `<>[](x > 0)` holds, but TLC reports a lasso back to
`x = 1`. On a counter that stops at `x = 2`, whose behavior repeats the last
state forever, `<>[](x = 2)` holds, but TLC reports a stuttering
counterexample. Model checking reports neither. The Examples models
`SDP_Verification/SDP_Attack_Spec`, `SDP_Attack_New_Solution_Spec` and
`YoYo/MCYoYoNoPruning` show the same: TLC's simulation reports a temporal
violation in every seed, and model checking none. dive checks each property
on the actual behavior and reports no violation, in both profiles. The
receipts are `crates/dive-sim/tests/fixtures/temporal/oracle.json` E1 and T5
and their model-checking controls B-E1 and B-T5.

## D-044: RandomElement in simulation

| | |
|---|---|
| **Kind** | Different answer (TLC reports a deadlock no behavior has) |
| **Default** | Each trace draws from its own stream; draws are recorded and validated |
| **TLC behavior** | Not reproduced; documented gap under `--compat=tlc` |
| **Status** | implemented for `RandomElement`, `RandomSubset` and `RandomSetOfSubsets` in `Init` and `Next` of `dive simulate`; `RandomSubsetSet` refuses by name |

**What TLC does.** TLC's `-simulate` evaluates `Init` once, so a
`RandomElement` in `Init` is drawn once and every trace starts in the same
state (fixture I1). A draw in `Next` comes from the worker's generator, so a
trace depends on the worker count. When a step's draw disables `Next`, TLC
reports a deadlock (2114, exit 11), although another value of the same draw
continues the behavior (D1). The same happens for a draw inside `ENABLED`
(B1). A draw in an invariant can report a violation that another draw
would not (V1).

**What dive does.** Every draw comes from a stream keyed by the seed, the
trace, the step, the action and the attempt, so a trace is the same at any
worker count and `--trace-ids` regenerates it. `Init` is drawn for each
trace, so traces start in different states. A `Print` in `Init` then prints
once per trace. The trace document records each state's draws and the values
start-up evaluation drew. `dive validate-trace` evaluates each argument
itself and accepts a recorded value only if the operator can return it: a
member of the set for `RandomElement`, a set of `min(k, Cardinality(S))`
members for `RandomSubset(k, S)`, and between one and `k` subsets of `S`
that `n` allows for `RandomSetOfSubsets(k, n, S)`. These checks never
enumerate `S`, so `RandomSubset(10, [Node -> 0..2])` validates without
listing its functions. A direct `v = RandomSubset(..)` or
`v \in RandomSubset(..)` is decided from the arguments alone, so a forged
state fails validation whatever draw it records. A recorded value is a hint,
never a result the arguments do not admit. `RandomSubset` follows TLC: a
count above the set's size gives the whole set (S2) and 0 gives `{}` (S3).
A negative count, TLC's error 2154 (S4), stops the run with a named
refusal in dive, as other evaluation errors in a sampled `Next` do. A step whose draws give no successor is drawn again with the next
attempt's stream, and after eight attempts the trace stops and is counted in
`traces_stalled`, never reported as a deadlock: one draw cannot show that no
value works. For the same reason a draw in an invariant, a constraint, an
implied property or inside `ENABLED` refuses by name. A constant-level
definition still draws once at start-up, as in TLC (C1, C2). A configured
`C <- Pick` names `Pick`'s body, which TLC evaluates at every use, and so
does dive (C3). `dive check` is unchanged. The receipts are
`crates/dive-sim/tests/fixtures/random-ops/oracle.json`.

## D-045: Simulation config record

| | |
|---|---|
| **Kind** | Different answer (only for specs that read `TLCGet("config").traces` of a huge or unbounded run) |
| **Default** | TLC's simulation record, with the exact total trace count |
| **TLC behavior** | Under `--compat=tlc`, `traces` is narrowed to 32 bits, as TLC does |
| **Status** | implemented |

**What TLC does.** Under `-simulate` and `-generate`, `TLCGet("config")` is
the record `Simulator.createConfig` builds. The pinned TLC prints, for
`-simulate num=3 -depth 7 -seed 5`:

```tla
[ install |-> "...", mode |-> "simulate", deadlock |-> TRUE, seed |-> "5",
  worker |-> 1, traces |-> 3, depth |-> 7, aril |-> "0", sched |-> "random" ]
```

`-generate` gives `mode |-> "generate"`. There is no `fingerprint` field.
`traces` is `(int) (workers * num)`, so `-workers 4 num=3` reports 12, an
unbounded run (`num` absent) reports -1 at one worker and -4 at four, and a
total above 2^31 − 1 wraps. `aril` is always `"0"`: the record is built
before `-aril` is applied. `-dfid` reports the model-checking record,
`mode |-> "bfs"`.

**What dive does.** `dive simulate` reports the same fields and values, so
`ASSUME TLCGet("config").mode \in {"generate", "simulate"}` (Examples
`SmokeEWD998`) holds. `traces` is the run's total, `--traces`, and -1 for
`--traces unlimited` at any worker count; in the default profile it is never
narrowed. `worker` is the logical count, 1, by default
([D-011](#d-011-tlcgetconfigworker-reports-the-logical-worker-count)). When the
spec reads the record, each trace document records the simulation fields
under `run`, so `dive
validate-trace` evaluates `ASSUME`s under the record the producer used. A
`--trace-ids A..B` run does not know the total of the run it regenerates part
of, so evaluating `TLCGet("config")` there refuses by name. The receipts are
`conformance/corpus/tlcget-config`.

**TLC's behavior.** `--compat=tlc` narrows `traces` to a 32-bit integer and
reports the physical worker count. dive's `num` stays a total rather than a
per-worker count, so `traces` is the total dive samples, not TLC's
`workers * num` ([compat gaps](#compat-gaps)).

## D-052: Negative and wide integers in cfg files

**Kind:** different answer. **Status:** default.

```
CONSTANTS
  Size = 4
  NULL = -1
  Big = 9007199254740993
```

**TLC's behavior.** TLC's cfg reader has no negative literals: `-` becomes a
model value and `1` starts another entry, so TLC stops with
`CFG_EXPECTED_SYMBOL` (5006), exit 151. The usual workaround is a definition
in the module and `NULL <- MinusOne` in the cfg. TLC also reads numerals
as 32-bit integers, so `Big = 9007199254740993` stops TLC with `GENERAL`
(1000), exit 255.

**What dive does.** `-1` is the integer -1, in a value or a set element such
as `{-1, 0}`. The `-` must be followed directly by digits: `- 1` keeps TLC's
reading and error. The Examples `Disruptor/APDisruptor_*.cfg` files use
`NULL = -1`. A decimal numeral of any size, negative or not, is that exact
integer. The symbolic strategies refuse, by name, a configured integer
outside their range.

**TLC's behavior in dive.** `--compat=tlc` rejects the file as TLC does,
with TLC's error class and exit status. With `DIVE_COMPAT=tlc` the symbolic
strategies read the file as TLC does too, and refuse it as an invalid
configuration, naming the reader's error.

## D-054: One JavaTime per run

**Kind:** different answer. **Status:** default in both profiles.

```tla
VARIABLE x
Init == x = JavaTime
Next == x' = JavaTime
Same == x = JavaTime
```

**TLC's behavior.** `JavaTime` returns the clock's milliseconds, masked to
31 bits, each time it is evaluated. `INVARIANT Same` can fail when the clock
ticks between two evaluations, and no seed reproduces a run that uses
`JavaTime`.

**What dive does.** `TLC.tla` defines `JavaTime == CHOOSE n : n \in Nat`,
one natural number. dive reads the clock once at start-up, or takes
`--java-time N` (`0` to `2147483647`), and every evaluation, worker and
simulated trace sees that value, so `Same` holds. The report gives it as
`options.java_time` (with `java_time_source` under `dive check`, and
`java_time_given` under `dive simulate` and `dive dfid`). A trace document of
a specification that uses `JavaTime` records it as `java_time`, and
`dive validate-trace` replays it; `--java-time` overrides it. Run with the
reported seed and `--java-time` to reproduce a run. A checkpoint refuses a
specification that uses `JavaTime`.

**TLC's behavior in dive.** `--compat=tlc` fixes one value too; reading the
clock at every evaluation is a [compat gap](#compat-gaps).

## D-067 Symbolic checks do not apply `VIEW`

TLC treats two states with the same `VIEW` value as one. `dive check` does so
only where it can prove that this hides nothing, also under `--compat=tlc` (a
compat gap, [D-058](#compat-gaps)). The symbolic strategies check every state,
so their counts are counts of states, and they report a violation that the
view hides from TLC, as `dive check` does. Each row names `VIEW` in
`not_applied`.

TLC ends with an error where a view fails. A `symbolic`, `compiled` or `auto`
check of one revision evaluates the view on every state and does not report
success where it has no value; `auto` then runs Core, which reports the error.
Proofs, path queries, occupancy search and checks of several revisions admit
only a view that cannot fail: state variables and literals, in tuples, records
and definitions without parameters. With
`--compat=tlc` the symbolic strategies refuse a configuration that has `VIEW`.

## D-075 Property proofs check unreduced states

A `SYMMETRY` declaration tells TLC that permuting the named values preserves
the model's behavior and its invariants. When that promise is false, TLC can
skip a state that violates an invariant.

For example, start two counters at zero and increment either one up to 2.
Forbid the pair `(0, 1)` but allow `(1, 0)`. The
[example](../conformance/corpus/symbolic-proof-symmetry/specifications/Asymmetric/Asymmetric.tla)
uses `CHOOSE` to single out one counter. With `SYMMETRY Sym`, the pinned TLC
reports success after six distinct states. Removing that line reveals a
violation of `IA` at depth 2.

`--strategy symbolic --property-proof IA` checks the invariant on the full
model and lists `SYMMETRY` in `not_applied`. When a second invariant or
deadlock might fail first, that search also keeps both counter orders. In
this example the proof reports the violation at depth 2 with or without
the declaration. Ordinary symbolic search refuses the asymmetric invariant
under `SYMMETRY`.

The proof also runs without reduction under `--compat=tlc` where supported.
That profile refuses this example's `CHOOSE` over model names. To compare a
property proof with TLC, remove the `SYMMETRY` line from TLC's configuration.

## D-072 SMT reports no verdict where an evaluation may fail

`dive check --strategy smt` does not model the order in which TLC visits the
elements of a set. A model such as `\E i \in {1, 2} : i = 1 \/ 1 \div (i - 2) = 5`
passes TLC and reports `inconclusive` here. So does a comparison such as
`{1} = {"a", "b"}`, which TLC settles by size. Check it with the default
strategy.

## D-077 SMT decides formulas over infinite sets

TLC lists the members of a set to choose from it, so it stops with exit 75 at
`x' \in Nat /\ x' <= x`. So does `dive check` with its default strategy.
`dive check --strategy smt` leaves the choice to a solver and can answer. From
`x = 0`, this step keeps `x` at zero, and a check of `x = 0` with
`--path-bound 10` reports `bounded-safe`: no behavior of at most ten steps
violates it. With `x' <= x + 1` instead, the invariant `x < 2` fails after two
steps, and the reported trace has passed independent replay.

Some deadlocks stay undecided. At `x = 0` the step `x' \in Nat /\ x' < x` has no
successor, but replay would have to list `Nat` to confirm it. The answer is
`inconclusive`, with exit 3. A choice written as `\E n \in Nat : n < x /\ x' = n`
can be [replayed](user/traces.md#integer-quantifiers) and is reported as a
deadlock. The strategy refuses `--compat=tlc`. To compare such a model with TLC,
replace `Nat` by a finite range.

## D-073 `--init` and `--next` replace a `SPECIFICATION`

`--init` and `--next` name the initial and next-state predicates on the command
line, as in Apalache. Where the configuration has a `SPECIFICATION`, Apalache
ignores both options. dive does what they say: together they replace the
`SPECIFICATION`, its fairness included, and one without the other is a usage
error, because a `SPECIFICATION` has no statement for the other predicate to
keep. Where that `SPECIFICATION` assumes fairness and the configuration has a
`PROPERTY`, dive refuses the run as `unsupported`: the property would be
checked without the fairness. TLC has no such options.

## D-082 Questions about sets too large to build

TLC stops with exit 75 (10 in an `ASSUME`) when it builds a set of more than
1,000,000 elements (`-maxSetSize` changes the limit). It builds one for `Big # {}`,
`Cardinality(Big)`, `\E f \in Big : P` and `CHOOSE f \in Big : P`, where
`Big == {f \in [1..9 -> 1..9] : f[1] < 9}`.

`dive check` builds a set of up to 2^24 elements, or of up to 2^28 numbers or
other scalars that a filter or a map keeps. When a set is larger than that, on
any machine, it goes through the elements one at a time and keeps none. It may
answer from part of the set only after 1,000,000 elements, where TLC has
already stopped: `Big # {}` needs no more than that. `Cardinality(Big)` needs
all of them and can take minutes. dive does not evaluate `P` on the elements it
did not need, so it does not report an error `P` would raise there. An error
within the first 1,000,000 elements, or anywhere in a smaller set, is reported
as TLC reports it, even when the domain is far larger than the set.
An `ASSUME` can still build the elements a filter keeps for a `\E` or a
`CHOOSE`, until the memory limit ends the run.

The large set must be a set of functions, records, tuples or subsets, an
interval, or a filter of one of these. A large set written with `\cup`, `\cap`,
`\` or `UNION` is refused by name, because an error in one operand could stay
unseen. `Big \cap T` and `T \ Big` with a small `T` are answered, and so is
`(Big \cup S) \subseteq T`, which ends at the first element outside `T`, as in
TLC.

A set that has to be built, such as `x' = Big`, is refused by name
(`unsupported`, exit 3) when it is too large. So is a search through a set of
more than 2^31-1 elements that finds nothing in its first 2^26 elements. Both
profiles do this.

A set may take what the memory limit leaves: `--max-memory`, by default half
of physical memory. A run that needs a larger set ends as `stopped`, exit 5,
as at any other end at that limit, and a larger limit can answer it. With
`--max-memory none` a set may take 6 GiB, and the limits on the number of
elements stay as they are.

## D-083 A walked universal guard that one element makes FALSE

```tla
Next == /\ \A m \in {0, 1, 3} : (CHOOSE e \in {0, 1} : e = m) = 0
        /\ x' = 1 - x
```

At `m = 1` the `CHOOSE` gives 1, so the guard is FALSE, and no step is
possible. At `m = 3` the `CHOOSE` has no value. TLC reads 0, then 3, and stops
with an error (exit 75) before it reaches 1. Core, the default of `dive check`, reports
the same error. The symbolic strategies (`symbolic`, `compiled`,
`symbolic-path`, and `auto` when it selects one of them) read 1 first, take the
guard as FALSE and continue the check. If nothing else fails they report
success (exit 0), where TLC and Core exit 75.

The symbolic strategies start from the smallest element when the condition is
one `=`, `#`, `\in`, `\notin` or `\subseteq`, as here. They take the elements
of a literal set as written when it is anything else, such as a negation or
`<`. Over `{1, 2, 0}` the condition
`~(2 \div m > 1)` is then FALSE at 1, while TLC sorts the set and stops at 0.

The same difference appears in an invariant that asks `ENABLED` about such an
action, because `ENABLED` reads the guard as a step does.

If the search then finds a violation or a deadlock, `dive` replays it before
reporting it, and the replay reads elements in TLC's order. When it does not
meet `m = 3`, the finding is reported, for example a violated invariant with
exit 12. When it does, `symbolic`, `compiled` and `symbolic-path` refuse (exit 3).
They say that they found a counterexample they could not confirm, and name the
evaluation error. `auto` runs Core, which reports TLC's error. A wrong trace can
end in the same refusal, when one of its states has no value for an expression
that replay reads. It is never reported as a violation.

The difference needs an element that makes the guard FALSE. Over `{0, 3}`, where
only `m = 3` could decide it, the symbolic strategies do not answer. For TLC's error,
use Core. To avoid it in both tools, keep elements without a value out of the
set, for example `\A m \in {0, 1, 3} \cap {0, 1} : ...`.

## D-074 Initial function guard errors

For `f == [i \in 0..1 |-> 1 \div i = 1]`, the initial predicate
`f[1] /\ x = 1` can fail because building the function evaluates its
entry at zero. Both tools stop with exit 75 before generating a state.
TLC classifies this error as `TLC_FINGERPRINT_EXCEPTION` (2147).
Core in both profiles reports `TLC_NESTED_EXPRESSION` (2103) with
`tlc.verified` false and the division error in the message. When `x` is
the only variable, `x = 1 /\ f[1]` evaluates only the selected entry.

## D-076: Two faults, one in a temporal property

```tla
Init == x = 0
Next == x < 1 /\ x' = x + 1
P == []<>(x = 0 => 1 \div x = 0)
```

This model has two faults. `P` divides by zero in the state `x = 0`, and the
state `x = 1` is a deadlock. TLC evaluates `P` on `x = 0` before it reaches
`x = 1`, so it reports the division by zero and exits 255. dive reports the
deadlock, exits 11 and prints the two states that lead to it. After you fix
the one your tool reports, the next run reports the other.

The same happens with a violated invariant or a second violated property in
place of the deadlock. It happens in `dive check` and `--strategy symbolic`,
with or without `--compat=tlc`. `dive check` also reports a failed `ASSUME`
before an error in a constant part of a property, such as `1 \div 0 = 0`,
which TLC evaluates first.

The error can also be in a fairness condition of the specification:

```tla
Init == x = 0
Next == x' \in {(x + 1) % 4, 0}
Spec == Init /\ [][Next]_x /\ SF_x(x' # x /\ Next)
V == [][x' > x]_x
```

TLC reads `x'` in `x' # x` before `Next` gives it a value, and exits 255. dive
reports that the step from `x = 1` to `x = 0` violates `V`, and exits 13, with
or without `--compat=tlc`. Write `SF_x(Next /\ x' # x)`, and TLC reports the
violation too. Without a violated safety property, dive refuses the first form
by name.

Symbolic checking gives TLC's error when a property has no value on an initial
state, as in `<>(1 \div x = 1)` from `x = 0`, for up to 65,536 initial states
in a model without effects. When several faults are present at start-up, it may
report another one than TLC: with `P == <>(x = 0) \/ 1 \div x = 1` and a
deadlock at `x = 0`, TLC reports the division by zero and dive the deadlock.
When `Init` reads strings, model values or records, dive reports a violated
initial state first. Core gives TLC's error for a property of the form `<>S`,
with the violating state when an invariant also fails on an initial state. For
other forms, and when the order of such names decides, it may report that
invariant; `--compat=tlc` refuses when the order decides.

When a property has no value on two initial states, TLC and
`--strategy symbolic-path` exit 75. Core reports the first of these errors with
its state and exits 255, and `--compat=tlc` refuses by name.

Two evaluation errors can also change the exit code, which follows the error
that is reported. TLC computes every successor of a state before it checks the
first one. When `Next` fails on one successor and an action property, an action
constraint or the `VIEW` fails on an earlier one, TLC reports the error of
`Next` and Core the other. If `Next` fails an `Assert` and the property reads
`<<1>>[5]`, TLC exits 14 and dive 75.

dive reports another fault in place of TLC's error only when that fault is
real. The trace of a deadlock or violation replays from the specification, and
`dive validate-trace` confirms it. A failed `ASSUME` has no trace: evaluate the
assumption to confirm it. This difference is never a reason for dive to report
success. A model whose only fault is the undefined property or fairness
condition ends with the error or is refused by name.

## D-079: A function built inside a cached argument

```tla
Use(r) == r = r /\ r.a[1]
Next == Use([a |-> [k \in {1, 2} |-> k = k \/ x = x]]) /\ x' = 1 - x
```

When an action applies a Boolean function, both tools generate one successor
for each true disjunct or witness in the function's body. In TLC the
comparison `r = r` computes the whole function first, and `r.a[1]` is then one
Boolean with one successor. dive generates the same successors with or without
the comparison. From `Init == x = 0`, TLC generates 3 states and dive 5. The
distinct states, depth and verdict are the same. `--compat=tlc` behaves the
same way; see [compat gaps](#compat-gaps).

## D-080: EXCEPT of a function applied as an action

```tla
F == [k \in {1, 2} |-> x = x]
Next == [F EXCEPT ![1] = FALSE][1] /\ x' = 1 - x
```

The guard is `FALSE`, so no step is allowed. TLC ignores the `EXCEPT` when it
applies the function as an action, takes the step and finds 2 distinct states
from `Init == x = 0`. dive takes no step, in both profiles. TLC gives the right
answer for `[F EXCEPT ![1] = FALSE][1] = TRUE`. See
[compat gaps](#compat-gaps).

## D-087: Temporal properties after the whole search

| | |
|---|---|
| **Kind** | Which of several violations is reported |
| **Default** | `--strategy symbolic` and `compiled` report a deadlock, an invariant or an action property that fails anywhere in the model before a temporal property |
| **TLC behavior** | None; `--compat=tlc` does the same in these strategies |
| **Status** | default |

```tla
Init == x = 0
Next == x < 3 /\ x' = x + 1
Kept == [](x = 1 => [](x = 1))
```

**What TLC does.** TLC also checks temporal properties while it searches. The step from 1 to 2 refutes `Kept`, so it stops with exit 12 before it looks for the successors of `x = 3`.

**What dive does.** These strategies look for a temporal violation when they know every reached state. They stop at the deadlock first (exit 11). Fix it, or turn the deadlock check off, and the check reports `Kept`. A model with a violation never passes. `dive check` without a strategy reports `Kept` in this model; in general it checks temporal properties during the search on the schedule of [D-014](#d-014-periodic-liveness-checking-has-a-replayable-schedule), while TLC goes by the clock.

**Reproduce.** `temporal-after-search` `Deadlock.cfg` and `Alone.cfg`.

## D-088: Actions held in a record or tuple

| | |
|---|---|
| **Kind** | Answer where TLC stops with an error |
| **Default** | The formula is checked as if the action were written in its place |
| **TLC behavior** | `--compat=tlc` stops as TLC does or refuses by name |
| **Status** | default |

```tla
Flip == y' = 1 - y /\ x' = x
Held == []<>ENABLED ([step |-> Flip].step)
```

**What TLC does.** TLC evaluates the record before it takes the field. `Flip` reads `y'`, which has no value yet, so the check stops with exit 255. The same happens for an action in a tuple or function.

**What dive does.** `Held` means `[]<>ENABLED Flip`, and dive checks that. `WF_y([step |-> Flip].step)` means `WF_y(Flip)`. The value can hold other actions, as in `[a |-> Flip, b |-> Step].a`, and an `EXCEPT` can have put the action there. Another part that has no value, such as `1 \div 0`, still ends the check. The same goes for an invariant such as `[]ENABLED ([step |-> Flip].step)`. The symbolic strategies refuse these formulas.

An action passed to an operator, as in `Weak(Flip)` with `Weak(A) == WF_y(A)`, works in TLC and in both profiles. dive refuses by name when the operator is an invariant with `ENABLED` in an `INSTANCE` that renames a variable.

**Reproduce.** `temporal-action-argument` `HeldFlip.cfg`, `HeldNever.cfg` and `HeldFair.cfg`.

## D-081: Primed arguments under ENABLED in a renamed instance

| | |
|---|---|
| **Kind** | Different answer |
| **Default** | A primed variable in an argument written in the instantiated module is the instance's own; an `ENABLED` that mixes them with those of another module is refused by name if its answer can depend on it |
| **TLC behavior** | `--compat=tlc` |
| **Status** | default |

```tla
---- MODULE Inner ----
EXTENDS Naturals
VARIABLE v
Can(A) == ENABLED (v' = 0 /\ A)
Passed == Can(v' = 1)
====
---- MODULE Renamed ----
VARIABLE x
I == INSTANCE Inner WITH v <- x
Init == x = 0
Next == UNCHANGED x
Passed == []<>I!Passed
NotPassed == []<>(~I!Passed)
====
```

**What TLC does.** TLC reports that `Passed` holds and `NotPassed` is violated. It reads the `v'` in the argument as `x'`, and the `v'` in `Can` as another variable, so nothing contradicts `v' = 0`. Without the renaming (`VARIABLE v` in the root and `INSTANCE Inner`), or with the action written inside the `ENABLED`, TLC gives the opposite answers. It makes the same mistake when the module passes its variable and the operator primes it, as in `Both(v)` with `Both(p) == ENABLED (p' = 0 /\ v' = 1)`. If `Can(A)` is `WF_v(A)`, TLC finds no value for `v'` and stops with exit 255.

The instance need not bind `v` to a variable. With `WITH v <- 0`, `v` is 0 in every state, but `ENABLED (v' = 1)` in the module still asks for a next value of `v`, and dive says there is one, also for `Can(v)` with `Can(p) == ENABLED (p' = 1)`. TLC reads the argument as 0 there.

**What dive does.** No step makes `v'` both 0 and 1, so `Passed` is violated and `NotPassed` holds, with or without the renaming. The same applies to a `LET` value, a `LAMBDA` or an operator passed as an argument. If the argument comes from outside the instance and has all the primed variables of the `ENABLED`, as with `Can(A) == ENABLED A`, dive and TLC give the same answer. If the `ENABLED` also uses a primed variable of the instance, as in `I!Can(x' = 1)` in the root module, `v'` and `x'` may be one variable or two. dive answers when both give the same result, as for `I!Can(x' = 0)`, and otherwise refuses by name.

To decide such an `ENABLED`, dive tries values for `v'` that TLC does not try when the instance has `v <- 0` or `v <- 1 - x`, or puts one variable for two. An error on the way, as in `ENABLED (v' \in {1, 2} /\ 1 \div (v' - 1) = 1)`, is a refusal, where TLC answers or stops with an error of its own. So is a primed variable that the action reads before giving it a value, as in `LET t(k) == v IN ENABLED (t(0)' = 0)`. With `v <- 1 - x`, TLC can stop on that one with exit 151, where Core and the symbolic strategies exit 3. An error that every next state has, as in `ENABLED (w' = 1 /\ [a |-> w'].b = 1)` with `w <- x`, is reported as in TLC.

In an invariant, a guard or a constraint Core answers an `ENABLED` of a renamed instance when its action is written inside the instance and reads variables that map to different root variables. It refuses the rest by name, and with `--compat=tlc` all of them. The symbolic strategies answer it, with the same meaning as above, when no two primed variables could be one, as in the invariant `I!Can(x' = x)` with `Can(A) == ENABLED A`. In a temporal property they answer when all primed variables of the `ENABLED`, `WF` or `SF` are written inside the instance, as in `I!Passed`. They refuse the rest by name, including `I!Can(x' = 0)` above. With `--compat=tlc` they refuse a question in such a property when a name in it stands for something that reads the next state, or is primed in it beside a variable, as in `I!Named` with `Named == Both(v)`, or beside a name from a `LET`, as in `LET s == v IN LET t == w IN ENABLED (s' = 0 /\ t' = 1)`. They also refuse an action that `ENABLED` reads through a `LET` name. The default profile can answer these.

`--compat=tlc` gives TLC's answer or refuses. In a temporal property Core refuses an `ENABLED` that reads the next state through the name of a `LET` around it, also where TLC gives the TLA+ answer, such as `[]<>I!Q` with `Q == LET D == v' = 0 IN ENABLED (D /\ v' = 1)` or `Q == LET s == v IN ENABLED (s' = 0 /\ v' = 1)`, and `[]<>I!P` with `P == LET s == v IN ENABLED <<A>>_s`. Inside `LET s == v`, an `ENABLED` that primes any name is refused, also `ENABLED (s' = 0)`, and also where an operator passed to it or a nested instance primes the name. It answers `LET D == v' = 0 IN ENABLED D`, where the `ENABLED` primes nothing that `D` does, if the instance binds its variables to different variables. Check a refused property in the default profile, which can answer it.

TLC has a second error in such a module. It tries values for `v'` one after another, but keeps the first one for a `LET` value or an argument that reads `v'`. `ENABLED (LET z == v' IN v' \in 0..2 /\ v' # z)` is then true, although no value differs from itself. dive reads `z` again for each value, so it is false.

`WF_v(A)` and `SF_v(A)` contain `ENABLED <<A>>_v`, so they differ in the same way: with `Act(e) == v' \in 0..2 /\ w' \in 0..2 /\ v' # e`, `WF_v(Act(v'))` holds in dive and is violated in TLC.

**Reproduce.** `instance-enabled-argument` `RenamedPassed.cfg` and `RenamedNotPassed.cfg`; `SameNamePassed.cfg` is the same module without the renaming. `RenamedNamed.cfg` passes the variable itself. `CapturedLet.cfg` and `CapturedArgument.cfg` show the kept value.
