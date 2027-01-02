# Divergences and enhancements

`dive --compat=tlc` selects pinned TLC behavior on supported paths, with named refusals for unfinished features; complete toolchain parity remains in progress. dive's default profile is TLC-compatible except where the owner has approved a better default. Wherever TLC's behavior is a handcuff, dive builds a named option that does better. See [ADR 0010](decisions/0010-tlc-compatible-defaults-dive-enhancements.md) for the rule. This file is the terse registry. Its user-facing narrative companion, [`tlc-differences.md`](tlc-differences.md), explains each entry with an example; every row here has a `D-NNN` entry there, kept in sync in the same PR. Every TLC handcuff found gets a row here, *before or with* its implementation.

**Kinds:**
- **preserving**: a result-preserving enhancement. It changes how dive gets the answer, never the answer. It may default to on once the harness shows equality with the TLC golden at every setting.
- **changing**: a result-changing option. It is opt-in unless the owner has approved it as the default. It is named, reported in the output's `options` block, and tested in both modes. TLC-matching settings are included where supported by nominal `--compat=tlc`; ADR 0153 documents the construction exception.

**Status** is one of `recorded` (the design keeps it possible), `planned` (has a milestone), `implemented` or `default`.

Ids are never reused. D-032 to D-035 were never assigned: the ADR 0162 design draft proposed D-031 to D-035, and the simulation entries were registered as D-036 to D-040 instead. D-025 is reserved (see [D-026](#d-026-run-budgets-stop-a-run-with-a-structured-result)).

## Registry

| Name (dive option) | TLC behavior (the handcuff) | dive default | dive option | Kind | Status | Evidence / tests |
|---|---|---|---|---|---|---|
| A walked `\A` that a defined element makes FALSE (D-083) | While a variable is still to be assigned, reads the first element of `S`, then the others from last to first, and stops with an evaluation error at an element without a value even when another makes `\A` FALSE | Core reports TLC's error; the symbolic strategies take the guard as FALSE and answer | None | changing | default (standing owner ruling) | `symbolic-quantifier-decided`; `crates/dive-api/tests/symbolic_quantifier_decided.rs` |
| Another fault beside a temporal property or fairness condition with no value in some state (D-076) | Stops with that evaluation error (255, or 75 when it fails on two initial states) | Core and symbolic checking can report the model's deadlock or violation instead, with a trace that independent replay confirms, and Core a failed `ASSUME` | `--compat=tlc` does the same; a documented gap | changing | default (standing correct-by-default ruling) | `temporal-fault-order` (`FaultDeadlock`, `FaultInvariant`, `FaultProperty`, `FaultFairness`, `FaultInitialInvariant`, `FaultAssumption`); `crates/dive-api/tests/temporal_fault_order.rs`; D-076 |
| `--property-proof` with `SYMMETRY` (D-075) | Checking one representative per symmetry class can hide an asymmetric invariant violation | The proof and its search for the first failure use the unreduced states | Same under `--compat=tlc` where supported | changing | default (standing correct-by-default ruling) | `symbolic-proof-symmetry`, `crates/dive-api/tests/symbolic_property_others.rs`, [D-075](tlc-differences.md#d-075-property-proofs-check-unreduced-states) |
| Primed arguments under `ENABLED` in a renamed instance (D-081) | With `INSTANCE M WITH v <- x`, an argument, `LET` value or operator bound outside the `ENABLED` keeps the substitution, so its `v'` and the action's own `v'` are two unknowns and `ENABLED (v' = 0 /\ A)` is true for `A` = `v' = 1` | `ENABLED` binds the instance's own `v'`, also in an argument written in that module. An `ENABLED` over primed variables of two module levels is refused by name if its answer can depend on whether two of them are one variable | `--compat=tlc` keeps TLC's answer | changing | default (standing correct-by-default ruling) | `instance-enabled-argument`; `crates/dive-eval/tests/enabled_instances.rs`; `crates/dive-api/tests/core_free_primes.rs`; D-081 |
| Temporal properties after the whole search (D-087) | Checks temporal properties during the search too, so a temporal violation can end the check before a deadlock or an invariant violation is reached | The symbolic strategies (`symbolic`, `compiled`) check them once the search has ended without another violation, and report the deadlock, invariant or action property that fails | Same under `--compat=tlc` | permanent | default (standing correct-by-default ruling) | `temporal-after-search` `Deadlock.cfg`; `crates/dive-api/tests/compiled_temporal.rs`; [D-087](tlc-differences.md#d-087-temporal-properties-after-the-whole-search) |
| Actions held in a record or tuple (D-088) | `ENABLED` or fairness of an action selected from a record, tuple or function, as in `ENABLED ([a |-> A].a)`, stops with an evaluation error, exit 255 | The formula means what it means with the action written in its place | `--compat=tlc` stops as TLC does or refuses by name | changing | default (standing correct-by-default ruling) | `temporal-action-argument`; `crates/dive-api/tests/action_arguments.rs`; [D-088](tlc-differences.md#d-088-actions-held-in-a-record-or-tuple) |
| Questions about sets too large to build (D-082) | Builds the set and stops with an evaluation error at 1,000,000 elements | Core goes through the elements without keeping them and may answer from the first 1,000,000, or refuses by name | The same under `--compat=tlc` | changing | default (standing owner ruling) | `large-set-questions` (`LargeSetAssume`) |
| Initial function guard errors (D-074) | Diagnostic replay gives 2147 | Core reports 2103 with exit 75 and the original division error | The same under `--compat=tlc` | changing | default (standing owner ruling) | `indexed-init-guard` (`PartialInit/Before`, `PartialInit/Direct`, `PartialInit/Finite`, `PartialInit/EagerUnion`) |
| A level read through an operator argument (D-086) | A definition that reads `TLCGet("level")` only through an operator argument, or that a configuration line `C <- D` names, is evaluated once, at level 1, and keeps that value | The definition is evaluated where it is used, at the level of the state | Same under `--compat=tlc` | changing | default (standing correct-by-default ruling) | `level-operator-argument`; `crates/dive-api/tests/symbolic_substitution.rs`; [D-086](tlc-differences.md#d-086-a-level-read-through-an-operator-argument) |
| A variable named through a selector (D-089) | `UNCHANGED P!1` or `P!1' = x`, with `P == <<x, 1>>`, does not assign `x`, nor does `UNCHANGED J!V` where the instance `J` defines `V` as a tuple of variables: the run stops with exit 75 | Core reads the selector as the expression it names and the tuple as if it were written there, so the step assigns the variables. Symbolic checking does the same or refuses by name | Same under `--compat=tlc` | changing | default (standing correct-by-default ruling) | `selected-variable`; `crates/dive-api/tests/selected_variable.rs`; [D-089](tlc-differences.md#d-089-a-variable-named-through-a-selector) |
| `EXCEPT` at a model value (D-070) | An untyped model value as key of a tuple, a record or a function on an interval `a..b` stops with an error | Core and symbolic checking leave the value unchanged because the key is outside the domain | Symbolic checking reports `unsupported` under `--compat=tlc`, also for a function whose domain is consecutive integers written another way. Core errors on a tuple, accepts the record and can refuse a shifted interval | changing | default (ADR 0172) | `except-model-key`; `crates/dive-api/tests/core_except_model_key.rs`; `crates/dive-api/tests/symbolic_except_model_key.rs`; D-070 |
| `EXCEPT` on an empty tuple (D-078) | A key that is no integer stops with an error on `<<>>` and on a function whose empty domain is an interval such as `1..0` | Core and trace replay leave the empty function unchanged at every key; symbolic checking does so or refuses by name | Same under `--compat=tlc` | changing | default (standing correct-by-default ruling) | `except-empty-function`; `crates/dive-api/tests/symbolic_except_empty_function.rs`; `crates/dive-trace/tests/empty_function.rs`; [D-078](tlc-differences.md#d-078-except-on-an-empty-tuple) |
| A constant both substituted and a target (D-071) | With `H <- B` and `B <- [M] E` on zero-arity `B`, precomputing `H` stores the body of `B` over the module-scoped entry, so `B` no longer means `E`; with a literal body it stops with an evaluation error | `H` has the body of `B` and `B` means `E`, as for operators with parameters | None; `--compat=tlc` does the same, a documented gap | permanent | default (standing correct-by-default ruling) | `substitution-precedence` `ChainedConstant/ChainedConstant.cfg`; D-071 |
| Non-terminating self-referential substitution (D-069) | `Op <- B`, where `B` uses `Op` without ever stopping, overflows the Java stack (`This was a Java StackOverflowError`, exit 255, or 75 when an invariant, `Init`, a `CONSTRAINT` or `VIEW` reaches it) | Refuses at the recursion depth limit (`unsupported`, exit 3), as for a non-terminating `RECURSIVE` operator | `--compat=tlc` does the same; a documented gap | refusing | default (a resource limit) | `a_self_referential_substitution_is_a_recursive_operator` in `crates/dive-api/tests/core_self_substitution.rs`; D-069 |
| `VIEW` in symbolic checks (D-067) | Identifies states by their `VIEW`, so it can report success while a skipped state violates an invariant | The symbolic strategies visit every state and name `VIEW` in the row's `not_applied`; a search does not report success where the view fails, and other strategies refuse a view that could fail | `--compat=tlc` refuses `VIEW` in the symbolic strategies | changing | default (owner may overrule) | `crates/dive-api/tests/symbolic_alias.rs` |
| `EXCEPT` on a record at a tuple (D-068) | `[[a \|-> 1] EXCEPT ![<<1, 2>>] = 2]` stops with an error, as a record takes string arguments only | The record is unchanged: a tuple of another length than each field name is outside the domain | Core and symbolic checking report `unsupported` under `--compat=tlc` | changing | default (standing correct-by-default ruling) | `except-record-tuple-key` `ExceptRecordTupleKey`; `crates/dive-api/tests/symbolic_except_record_tuple_key.rs`; D-068 |
| Standard operators of an instance with parameters (D-095) | With `A(x) == INSTANCE Y`, `A(n)!<(n, 3)` passes `n`, `n` and 3 to the Java method for `<`, which stops with an evaluation error | The operator gets its own arguments | `--compat=tlc` refuses it by name; an operator that is passed on, as `F(A!Len)`, is refused in both profiles | changing | default (standing correct-by-default ruling) | `crates/dive-api/tests/standard_instances.rs`; [D-095](tlc-differences.md#d-095-standard-operators-of-an-instance-with-parameters) |
| `Nat` and `Int` of an instance in a `LET` (D-094) | TLC does not replace the copies of standard definitions that an `INSTANCE` brings into a `LET`, so `I!Nat` and `I!Int` there are the placeholder `{ }` of the module | The natural numbers and the integers, as for an instance at the top of a module | None; `--compat=tlc` keeps the empty sets | changing | default (standing correct-by-default ruling) | `crates/dive-api/tests/standard_instances.rs`; [D-094](tlc-differences.md#d-094-nat-and-int-of-an-instance-in-a-let) |
| Text of a large `kSubset` (D-092) | `ToString`, `Print` and messages write a `kSubset(k, S)` with 64 or more elements as `{s \in SUBSET (S) : Cardinality(s) = k}` | The elements are written, as for any other set | `--compat=tlc` does the same; a documented gap | permanent | default (standing correct-by-default ruling) | `crates/dive-cli/tests/state_forms.rs`; [D-092](tlc-differences.md#d-092-text-of-a-large-ksubset) |
| Folds over a `UNION` with overlapping members (D-091) | `FoldSet`, `SumSet`, `ProductSet`, `ReduceSet`, `FoldFunctionOnSet` and `SumFunctionOnSet` take an element once for each member of a lazy `UNION` that holds it, and so do `FoldFunction` and `SumFunction` of a function over such a union, so `SumSet(UNION {0..2, {0, 2}})` is 5 | An element of a set is taken once: 3 | `--compat=tlc` does the same; a documented gap | permanent | default (standing correct-by-default ruling) | `crates/dive-cli/tests/state_forms.rs`; [D-091](tlc-differences.md#d-091-folds-over-a-union-with-overlapping-members) |
| Printed lines of a run that ends in a violation or an error (D-090) | Evaluates the steps of a counterexample again to show it, so `Print` and `PrintT` write those lines again | Each line is printed once, as the search evaluated it; warnings follow the printed lines | `--compat=tlc` does the same; a documented gap | permanent | default (standing correct-by-default ruling) | `crates/dive-api/tests/core_effects_verdict.rs`; [D-090](tlc-differences.md#d-090-printed-lines-of-a-run-that-ends-in-a-violation-or-an-error) |
| Symbolic checks print nothing (D-066) | `Print` and `PrintT` write a line at each evaluation | The symbolic strategies evaluate the message, give TLC's value and print nothing; `dive check` prints | None | permanent | default | `symbolic-tlc-module` `TlcOps/TlcOps.cfg` |
| Violating successor of a wide next-state choice (D-065) | After an invariant fails on a successor of an initial state, TLC generates all of that state's successors again to print it; over `0..1000000000` it prints the initial state alone, which does not violate the invariant | Print both states | `--compat=tlc` does the same; a documented gap | changing | default (standing correct-by-default ruling) | `interval-streaming` `WideIntervalNext`; `a_wide_successor_violation_prints_both_states` in `crates/dive-api/tests/core_default.rs`; D-065 |
| Apalache's `Gen` and `Guess` (D-064) | Evaluates the placeholder body in `Apalache.tla` (`Gen(n) == {}`, `Guess(S) == CHOOSE x \in S: TRUE`), so a spec that Apalache finds a violation in can report success | Refuses by name (`unsupported`, exit 3) when a checked definition reaches either; a cfg that replaces the name is honored | `--compat=tlc` evaluates the body, as TLC does | changing | default (owner may overrule, see open questions) | `apalache_placeholders_are_refused_by_default_and_kept_under_compat` in `crates/dive-api/tests/core_default.rs` |
| `--init` and `--next` over a `SPECIFICATION` (D-073) | TLC has no such options; Apalache ignores both, silently, where the configuration has a `SPECIFICATION` | The command line wins: both replace the `SPECIFICATION`, one alone is a usage error; refused where fairness would be dropped from under a `PROPERTY` | Same | changing | default (owner may overrule) | `crates/dive-api/tests/symbolic_predicates.rs` |
| Lexical binding of `@` in EXCEPT (D-063) | A local operator applied from another EXCEPT update reads the caller's `@` | The operator reads the `@` of its enclosing update | Core and trace replay use the update at the call site under `--compat=tlc`. Symbolic checking refuses that case by name. | changing | default | `except-lexical-at` `AtLet/AtLet.cfg`; `closure-at-other`; D-063 |
| General class at an initial invariant error (D-061) | When an invariant fails to evaluate on an initial state inside a tuple, record or function value, TLC's diagnostic second pass raises `TLC_FINGERPRINT_EXCEPTION` (2147) and reports that class; which class TLC reports depends on the value object's source and on the receiver that raised the error | Core reports the error with its general class, `TLC_NESTED_EXPRESSION` (2103), with TLC's message, state (2102) and exit 75; the report keeps `tlc.verified` false, because 2103 is not TLC's class here | `--compat=tlc` reports the same class; a documented gap | changing | default on Core; the class is excused only where `conformance/expected-divergences.toml` pins the exact pair | `IeoTupleErr`, `IeoTupleErr3`, `IeoScalarApply` (`init-error-order`) |
| ENABLED of a subscripted action that leaves a primed variable free (D-060) | `ENABLED <<A>>_v`, in `WF_v(A)`, `SF_v(A)` or a literal `ENABLED`, stops with an error when `A` does not give a primed value to a variable `v` reads | Decides it wherever `ENABLED` is evaluated when `v` is that variable or a tuple with it as a component, through definitions, operator arguments and `LET`; any other `v` that reads it is refused by name | `--compat=tlc` reports TLC's WF/SF error for a literal `ENABLED` in a safety check and refuses fairness by name | changing | default (standing correct-by-default ruling) | `enabled-free-primes` `FreePrimes/Weak.cfg`, `EnInv/*.cfg`, `EnPred/PD.cfg`; `crates/dive-api/tests/core_free_primes.rs`; D-060 |
| Liveness under a VIEW whose steps into one class differ (D-059) | Each pair of `VIEW` classes keeps the truth of the first step generated between them, so whether a fairness action is taken can depend on generation order | Each step keeps its own truth values; a violation is reported with a counterexample of actual steps that the validator checks | Nominal compat gap: `--compat=tlc` does the same | changing | default (standing correct-by-default ruling) | `liveness-quotient-primary` `ViewTwinTargets/Forward.cfg`; `crates/dive-api/tests/core_view_liveness.rs`; D-059 |
| Values TLA+ leaves unspecified (ADR 0172; D-062) | TLC errors on comparisons TLA+ answers (`{1} = 1`, `TRUE \in {1, TRUE}`), and builds some sets whose identity TLA+ leaves open, such as `{<<1>>, <<TRUE>>}`, as if their elements were distinct | Answer what TLA+ determines (foundation, domain sizes, reflexivity, strong-Kleene connectives and quantifiers, `{1} = 1` is `FALSE`); stop with the `unspecified-value` evaluation error, at TLC's exit code, where the result depends on an identity TLA+ leaves open; never build a set whose identity does | `--compat=tlc` keeps TLC's comparisons | changing | default (owner rulings 2026-12-14) | `conformance/semantics/eq3-cases.json`; `crates/dive-api/tests/eq3_cases.rs`, `crates/dive-eval/tests/eq3_cases.rs`; `comparison-receiver-primary` (ten models); D-062 |
| Liveness under an uncertified VIEW (D-058) | Temporal properties are checked on the states the `VIEW` keeps, so a `VIEW` that drops data a formula, fairness condition or action reads can miss or invent a violation | When the VIEW certificate fails, check the property on the concrete graph, within the run's budget and `--max-states` (1,000,000 by default), reporting `view_liveness: concrete` and the uncertified reason; refuse by name when it does not finish | Nominal compat gap: `--compat=tlc` does the same | changing | default (owner-approved via the coordinator, 2026-12-14) | `view-liveness-certificate` `Unsound.cfg` models, including `ActionReadsDropped`, `InvariantReadsDropped` and `BoxReadsDropped` for safety checks; `crates/dive-api/tests/core_view_liveness.rs`; D-058 |
| Stop requests in simulation (D-057) | In `-simulate`, `TLCGet("diameter")` is the number of the trace the current worker is generating, counted per worker; `TLCSet("exit", TRUE)` stops the workers and the run reports success; `TLCGet("duration")` reads the wall clock anywhere | `TLCGet("diameter")` is the 1-based number of the trace in the run's seeded sequence, 0 in Init and the initial states' checks, equal to TLC's at 1 worker; `TLCSet("exit", TRUE)` ends the run after the position that requested it, reported as `stopped` (exit 5) with the trace number, never as success; `TLCGet("duration")` (whole seconds) only as an operand of the comparison that is the condition of `TLCSet("exit", ...)`, refused by name elsewhere | Same rules under `--compat=tlc`; documented gap | changing | default on Core (`dive simulate`) | `StopDiameterInv`, `StopDurationExit` (`simulation-stops`); `crates/dive-api/tests/simulate_stop_requests.rs` |
| Counts at an initial invariant error (D-056) | After an invariant fails to evaluate on an initial state, TLC resets its generated counter and generates the initial states again to report the error; when that diagnostic run raises `TLC_FINGERPRINT_EXCEPTION` (2147), its catch-all handler lets generation run to the end, so TLC reports every initial state as generated | The counts at the stop: the initial states generated up to and including the one whose invariant failed | `--compat=tlc` reports the same counts; a documented gap | changing | default on Core; registered with D-061 | `IeoTupleErr`, `IeoTupleErr3`, `IeoScalarApply` (`init-error-order`) |
| Early stop on a safety-only property (D-055) | TLC's tableau checker ends with a finite trace only when its bookkeeping records an accepting tableau node on an already expanded state; it can print a longer trace | Once `dive-trace` refutes the shortest prefix no extension can satisfy, finish expanding the states at its depth, then report it as a `bad-prefix` word, 2116, exit 12 | `--compat=tlc` takes the same stop; the trace length and counts are a documented gap. Changed fields: trace length and counts; past 4096 states also the verdict, error class, property and exit code when a safety error comes between TLC's stop and dive's | changing | default on Core | `TfpSafetyTableau`, `TfpSafetyBounded` (`temporal-finite-prefix`); `crates/dive-api/tests/temporal_finite_prefix.rs` |
| One `JavaTime` per run (`--java-time`; D-054) | `JavaTime` reads the clock (milliseconds, masked to 31 bits) on every evaluation, so two evaluations in one run can differ and no seed reproduces a run that uses it | One value for the whole run, as `JavaTime == CHOOSE n \in Nat` in `TLC.tla` means: the clock read once at start-up, or `--java-time`; reported as `options.java_time` and recorded in trace documents, so `--seed` with `--java-time` replays the run | the same under `--compat=tlc`, a documented gap | changing | default in both profiles | `crates/dive-api/tests/java_time.rs`, `crates/dive-cli/tests/java_time_replay.rs` |
| Negative and wide cfg integers (default; D-052) | `N = -1` in a `.cfg` is not an integer: `-` is a model value and `1` starts an entry with no `=`, so TLC rejects the file (5006, exit 151). A numeral beyond 2^31 - 1 fails with `GENERAL` (1000, exit 255) | `-` directly followed by decimal digits is the TLA+ integer, in values and in sets; a `-` followed by a space stays a model value. Decimal numerals of any size are exact integers | `--compat=tlc` keeps TLC's 5006 and `GENERAL` rejections | changing | default (owner, 2026-12-11) | `crates/dive-config/tests/negative.rs`, `crates/dive-config/tests/wide.rs`, `negative_cfg_integers_follow_the_profile` in `crates/dive-cli/tests/cli.rs`; corpus `cfg-wide-integers`; Examples `Disruptor/APDisruptor_MPMC.cfg` and `APDisruptor_SPMC.cfg` (`NULL = -1`) |
| One value per LET-bound draw (Core; D-050) | A `LET` that `Init` or an action binds around the expression using it is evaluated again at every use, so `LET s == RandomElement({1, 2}) IN x' = s + s` can assign 3 | One value per evaluation of the `LET`, its TLA+ meaning | `--compat=tlc` refuses by name a second use in one conjunct, a use under a quantifier and a use after a conjunct with several successors; a single earlier use runs with TLC's draws; a use in two conjuncts refuses in both profiles | changing | default on Core | `let-random-reuse` corpus; `a_reused_let_draw_is_one_value_by_default_and_refused_under_compat` in `crates/dive-api/tests/core_random.rs`; fixture `RndLetRedraw` |
| Inductive-safety proofs (`--prove-inductive`, `--verify-predicate`, `--property-proof`, `--strategy finite-induction`, `--strategy symbolic-path --k-induction`; D-049) | No proof verdict: safety is established only by exhausting the reachable states, and the report carries their counts | Core BFS; no proof verdict | The symbolic strategies report `proof: "inductive-safety"` (path rows: `verdict: "inductive-safety"`, `model_proved: true`), exit 0 and no state counts, after proving initial inclusion, preservation and the requested safety obligations; an undischarged obligation is `inconclusive` (path rows: `induction-inconclusive`), exit 3, never a violation; `DIVE_COMPAT=tlc` does not change it and finite induction refuses that profile | changing (opt-in) | implemented in the in-process symbolic strategies | Symbolic regression suite: the predicate cases of `check_source.py`, `check_property_proof.py`, `test_finite_certificate.py`, `test_bounded_path.py`; frozen probe digests in `crates/dive-symbolic/tests/fixtures/probes/` |
| Later `Next` error under a temporal property (D-053) | TLC reports the first of several evaluation errors in its own search order, so a temporal error can be named before a `Next` error on a later state | Report the `Next` error Core reaches once `dive-trace` validates it; refuse by name otherwise | `--compat=tlc` reports it only when the erroring state is the only state outside Init and every temporal formula evaluates there and on each initial state; refuses by name otherwise (documented gap) | changing | default on Core | `LaterTableauNextError` (`next-error-temporal`); `crates/dive-api/tests/temporal_next_certification.rs` |
| Temporal formulas TLC refuses at start-up (D-048) | TLC stops before computing a state on a temporal-level `<=>` (2213) and on an action in a temporal formula outside `[]<>A` and `<>[]A` (2214), such as `<><<A>>_v` | Check the formula with its TLA+ meaning | `--compat=tlc` reports TLC's error, code and exit 255 | changing | default on Core | `temporal-startup-shapes` corpus; `crates/dive-api/tests/temporal_startup_shapes.rs` |
| Finite predecessor function equation (D-046) | TLC reports an unbounded CHOOSE on the published LuPastry+ routing table | Construct the unique solution over the finite integer domain in predecessor order | The TLC comparison profile reports TLC's evaluation error, or refuses by name where TLC evaluates the expression lazily | changing | default on Core | ADR 0165 and `crates/dive-api/tests/core_prefix_function.rs` |
| Finite symbolic, compiled and occupancy safety (explicit or automatic opt-in, D-030) | Explicit state counts at termination | Core BFS | A completed symbolic search reports exact counts. Refutations report a validated witness at the shortest depth at which any violation exists; because a whole layer is checked before it is expanded, this can be another state, another invariant, or a deadlock instead of TLC's invariant, possibly at a smaller depth (`Order.tla`, #1501). Its depth can also be smaller because no deeper layer exists when it stops, while TLC and Core count the deepest level admitted before their stop (`DeepLast`, #1809). A refutation's `depth` is its counterexample's length, one more than TLC's depth when the violating state lies outside `CONSTRAINT` or the last step fails `ACTION_CONSTRAINT`. Proofs are D-049. | changing evidence | opt-in | `scripts/symbolic/check_source.py` compares TLC goldens and concrete Core results; `d030_order_is_expected_divergence` in `crates/dive-cli/tests/symbolic_engine.rs` grades `Order.tla` (#1501) against the pinned TLC golden as an expected divergence and replays all three words; `crates/dive-api/tests/symbolic_violation_depth.rs` |
| Function built inside a cached argument (Core, D-079) | A function inside an operator argument is one Boolean once a comparison has built it; otherwise its body is enumerated | Enumerate the body whatever was read before | Nominal compat keeps the same enumeration and documents the count gap | changing | default on Core | Exact `BuiltArgument` count pair (`selected-function-action`); every other observable remains required |
| EXCEPT of a function applied as an action (Core, D-080) | The `EXCEPT` is ignored, so an entry updated to `FALSE` can still generate a successor | Read the updated entry | Nominal compat keeps the correct entry and documents the gap | changing | default on Core | Exact `ExceptApplied` count pair (`selected-function-action`); every other observable remains required |
| Forced Boolean formals (Core and symbolic search, D-047) | A formal already forced by an earlier conjunct is read as a cached Boolean in action position; otherwise its argument is expanded | Expand the argument in action position independent of demand order | Nominal compat keeps the same expansion and documents the count gap | changing | default on Core and symbolic search | Exact ForcedFormal count pair; UnforcedFormal agrees; unrelated observables remain required |
| Boolean recursive predicates (Core; D-029) | Action generation expands duplicate witnesses and can demand an already-unnecessary alternative | Evaluate effect-safe Boolean predicates and count emitted successors | Nominal compat retains Boolean evaluation and documents count/short-circuit gaps | changing | default on Core | Exact ActionCount/VoteProof count pairs and pinned OrError result; unrelated observables remain required |
| Hidden successors in ENABLED (D-027) | A lazy primed read can retain the first candidate's value | Read the current candidate | Nominal TLC mode refuses nonidentity query mappings | changing | default | B2 and B4 in the Core semantic contract, `core_enabled_instance`, `lazy_query_words` |
| Canonical finite sets (default Core; D-028) | Set construction errors and membership can depend on prior normalization of the same TLC object | Canonical finite literal and mapped sets | Nominal compat keeps canonical producers and names unsupported comparison shapes | changing | default on Core | ADR 0153; `core_receiver_consumers` |
| Deterministic parallel search (`--workers N`, default `auto`) | Multi-worker BFS is only approximately breadth-first: depth and counterexample length vary with worker count, so exactness needs `-workers 1` (`TLCTrace.java`; tlaplus#883) | Exact BFS results identical to TLC's single-worker run | Any worker count gives the same verdict, counts, depth and chosen shortest counterexample | preserving | **implemented** (`dive check --workers N`, WP-D3: ADR 0015's three-phase level engine; specs using `TLCSet`, live `TLCGet`, randomness, I/O or runtime name constructors under TLC order run in reported sequential mode (#122)) | ADR 0004; harness worker-invariance runs at 1, 3, 4, 8 workers and chaos; `crates/dive-check/tests/invariance.rs`; Examples `DieHard` (TLC depth 9 vs trace 7 at 4 workers); probes in `crates/dive-api/tests/fixtures/checker/tlc-probes/` |
| Replayable randomness (`--seed`, seed always reported) | `RandomElement`/`RandomSubset`/`Randomization` are unseeded in exhaustive mode unless `-seed` is given; state counts vary per run. Draws in `Next` are seeded from the state fingerprint, whose polynomial is random unless `-fp` is given, so `-seed` alone does not replay them. A draw before `Init` can make TLC lose the counterexample (exit 12, no trace) | TLC-like: fresh seed per run, but the seed used is always reported | `--seed S` alone reproduces the run exactly at any worker count (streams keyed by seed, state fingerprint or trace number, and position); `--compat=tlc` reproduces TLC's draws bit for bit | changing (only when a seed is fixed) | implemented in `dive-stdlib` (`random`, both modes) and wired into ordinary safety checking, including actual-bound configured RandomElement and `RandomSubset`/`RandomSetOfSubsets` in `Init` and `Next` (`conformance/corpus/random-subset`); randomness combined with VIEW or SYMMETRY uniformly refuses before binding; non-VIEW configured native random targets use the ordinary per-state stream; temporal checking admits randomness fixed at start-up in constant-level definitions (validation of its violations still refuses); strict initial-predecessor replay, randomness drawn during graph capture and recovery randomness remain explicit refusals (#178/#180, D-002) | Examples `SpanningTree/SpanTreeRandom.cfg`: 1.9k to 240k distinct states without a seed, stable with `-seed 0`, golden reproduced from the first six draws; `crates/dive-stdlib/tests/fixtures/random/` (six seeds, `RndTraceAssume`, `RndLetRedraw`); D-002 |
| Reproducible simulation (`dive simulate --seed`) | Simulation counts vary even with `-seed 0` and one worker. Each worker has its own generator for choosing steps, and every worker draws `RandomElement` from the same unreseeded `-seed` generator, so a trace's draws depend on which worker ran it. `num` counts traces per worker, and the reported trace and counts depend on the worker count (`crates/dive-sim/tests/fixtures/temporal/oracle.json` C11, W1, W4; ADR 0162 §6 makes dive's result identical at any worker count) | Same seed semantics as above | Bit-identical simulation from the same seed at any worker count: one stream per trace number | changing (only when a seed is fixed) | streams implemented in `dive-stdlib` (`Streams::simulation_trace`, used in both profiles; TLC's `tlc_simulation_worker_seeds` is ported and tested but not used, so `--compat=tlc` does not reproduce TLC's stream); safety simulation implemented at any worker count with the lowest deciding trace id and a total `--traces` (`dive-sim`, ADR 0020, ADR 0162 §7, `crates/dive-api/tests/simulate_workers.rs`); spec random operators remain named refusals | Examples `EWD840_anim` (generated counts 267k to 271k across runs); `crates/dive-stdlib/tests/java_random.rs`, `dive_mode.rs`; D-003 |
| Implied initial properties in simulation (D-036) | `-simulate` never checks a state-level `PROPERTY` conjunct; BFS reports 2108 | Checked on every initial state, 2108, in both profiles | Nominal compat keeps checking and documents the gap | changing | implemented (ADR 0162, S1; `crates/dive-api/tests/simulate_safety_roles.rs`) | `crates/dive-sim/tests/fixtures/temporal/oracle.json` U12, B-U12; `ImpliedInitOverride`, `ImpliedInitPlain` (`simulation-stops`); Examples `SmokeEWD998` |
| Concrete loop closure in simulation liveness (D-037) | Loops close on view or symmetric fingerprints: a spurious counterexample under `VIEW`, a missed violation under `SYMMETRY` | Close only on exact state equality; VIEW and SYMMETRY do not affect simulation | Same rule under `--compat=tlc` (TLC's view lassos are not behaviors and cannot validate); documented gap | changing | implemented (ADR 0162, S3; `crates/dive-api/tests/simulate_temporal.rs`) | `oracle.json` V1, B-V1, Y2, Y3, B-Y2 |
| Temporal coverage of a sample (D-038) | Success is silent when no trace could decide a liveness property | Per-trace classes and per-property checked/unchecked counts; never reports `holds` | n/a | preserving (report fields only) | implemented (ADR 0162, S3; `crates/dive-api/tests/simulate_temporal.rs`) | `oracle.json` C7, U1 to U3, U9 |
| Extend truncated traces (`--liveness-extend`, D-039) | Every trace ends at `-depth` | `auto`: extend an undecided trace by up to `depth` steps (owner-approved default, 2026-11-20) | `0` under `--compat=tlc`; any explicit step count. The default profile also reports `bad-prefix` refutations of temporal properties, off under `--compat=tlc` | changing | implemented (ADR 0162, S3; `crates/dive-api/tests/simulate_temporal.rs`) | `oracle.json` C7, U1 |
| Sampling unbounded sets (`--sample-unbounded`, D-040) | Init or successor sets over `Nat` fail with GENERAL 1000 in `-simulate` and `-generate` | `geometric`: draw members of `Nat`, `Int`, `Seq(S)` and finite-domain tuples, records and functions over them with a stated, seeded distribution, named in the report notes with every set sampled; `\E` draws are recorded as step witnesses that the validator checks (owner-approved default, 2026-11-20) | `off` (and `--compat=tlc`): TLC's GENERAL 1000 error | changing | implemented (ADR 0162, S6; `crates/dive-api/tests/simulate_unbounded.rs`, `crates/dive-trace/tests/witnesses.rs`) | `crates/dive-sim/tests/fixtures/temporal/oracle.json` G3 to G6 |
| Constructed initial states (`--constructive-init`, D-041) | `-simulate` and `-generate` enumerate Init and check every initial state before sampling | Off: Init is enumerated once, as in TLC | Opt-in `--constructive-init`: each trace builds its initial state with randomized Init choices; an initial violation is found only if a trace constructs it | changing (opt-in) | implemented (ADR 0162, S2; `crates/dive-api/tests/simulate_workers.rs`) | `crates/dive-sim/tests/fixtures/temporal/oracle.json` G2 |
| Every simulation trace as a file (`--trace-dir`, `--trace-format`, `--trace-ids`, D-042) | `-simulate file=PREFIX` writes each non-violating trace unvalidated, named by worker, without `ALIAS`, under a module header that does not parse; the violating trace is only in `-dumpTrace json\|tla`; traces depend on the worker count | The report keeps the deciding trace and 10 others | `--trace-dir DIR` writes every trace, validated, as it commits in trace order, identical at any worker count, in dive's format or TLC's `json` or `tla` layout (with `ALIAS` records); `--trace-ids A..B` regenerates those traces. No `_TTrace_` exploration module is written | preserving (opt-in output) | implemented (ADR 0162, S5; `crates/dive-api/tests/simulate_trace_dir.rs`) | `crates/dive-sim/tests/fixtures/trace-formats` |
| Eventually-always properties in simulation (D-043) | `-simulate` reports `<>[]P` violated on a lasso or a stopped trace that satisfies it, when `P` is false before the repeating part; model checking reports no violation | Each property is checked on the trace's actual behaviors, in both profiles | Same rule under `--compat=tlc`; documented gap | changing | implemented (ADR 0162, S4; `crates/dive-api/tests/simulate_temporal.rs`) | `crates/dive-sim/tests/fixtures/temporal/oracle.json` E1, B-E1, T5, B-T5 |
| `RandomElement` in simulation (D-044) | `-simulate` draws `Init`'s `RandomElement` once per run, so every trace starts in the same state; a step whose draw disables `Next` is reported as a deadlock (2114), including a draw inside `ENABLED`; a draw in an invariant decides a violation (2110) on one draw | Each trace draws from its own stream keyed by trace, step, action and attempt, identical at any worker count and replayed by `--trace-ids`; `Init` draws per trace, so a print in `Init` prints per trace; the trace document records each step's draws and the start-up draws, and the validator checks each as a possible result of its operator (`RandomElement`, `RandomSubset`, `RandomSetOfSubsets`) without enumerating the set; a step whose draws admit no successor is drawn again, then the trace stalls, never a deadlock; a draw in an invariant, constraint, property or `ENABLED` refuses by name | Same rules under `--compat=tlc`; documented gap | changing | implemented (ADR 0162 §8; `crates/dive-api/tests/simulate_random_ops.rs`, `crates/dive-api/tests/simulate_random_init.rs`) | `crates/dive-sim/tests/fixtures/random-ops/oracle.json` N1, I1, E1, D1, D2, S1 to S4, R1, V1, B1, C1 to C3 |
| Simulation configuration record (`TLCGet("config")` under `dive simulate`, D-045) | `Simulator.createConfig` narrows `traces` (`workers * num`) to a 32-bit int, so an unbounded run reports `-workers` and a large total wraps; `aril` is always `"0"` because the record is built before `-aril` applies | TLC's fields and values (`mode` `"simulate"`/`"generate"`, `traces`, `depth`, `aril` `"0"`, `sched` `"random"`, no `fingerprint`); `traces` is the exact total, -1 when unbounded at any worker count; `worker` follows D-011; trace documents record the fields (`run`) for the validator when the spec reads the record; `--trace-ids` refuses to evaluate the record | `--compat=tlc`: `traces` narrowed to 32 bits as TLC does; its total is dive's `--traces`, never `num` per worker (documented gap) | changing (only for specs that read `traces` above 2^31 − 1 or unbounded at several workers) | implemented (`crates/dive-api/tests/tlcget_config.rs`) | `conformance/corpus/tlcget-config` CfgCheck, CfgSimulate, CfgGenerate (#1249) |
| Arbitrary-precision integers (`--int=big`; TLC mode `--int=tlc`) | 32-bit ints; overflow raises `EC.TLC_MODULE_OVERFLOW` (2178); literals above 2^31−1 rejected (`Naturals.java`, `Integers.java`, `SpecProcessor.java`) | **Big integers** (owner-approved default; flips on once both modes pass the harness) | `--int=tlc`, part of `--compat=tlc`: 32-bit with TLC's overflow error, proven against full conformance | changing | implemented in `dive-value` (`IntMode::Big` default, `IntMode::Tlc`; ADR 0012); CLI flag and harness flip pending | Harness fixture `Overflow`; `crates/dive-value/tests/fixtures/specs/Ov*`, `Ar*` (messages matched byte for byte); probe `P1Overflow` in `conformance/corpus/probes/` (default profile: success, 3 states; registered expected divergence); owner decision 2026-10-08; D-004 |
| Sound symmetry with liveness (`--symmetry-liveness=unreduced`) | TLC checks a reduced graph and can both miss and invent violations | **Unreduced**: disable symmetry reduction for the whole genuine temporal run and report it | `=refuse` remains available; `--compat=tlc` also defaults to `unreduced`, a nominal compat gap (TLC's reduced counts are not reproduced); an explicit `=tlc` requests quotient checking and is refused | changing | unreduced/refuse implemented; TLC quotient still refused | Owner decisions 2026-10-08 and 2026-10-09; probes `SymLiveMissed`, `SymLiveSymProp`; `symbolic-path` for any `PROPERTY`: `symbolic-path-symmetry`, `crates/dive-api/tests/symbolic_path_temporal.rs`; `symbolic` and `compiled` for temporal ones: `crates/dive-api/tests/compiled_temporal.rs`; D-005 |
| Exact state storage (`--store exact`) | Fingerprints only, with a probabilistic collision bound | Fingerprint mode, reporting the bound (charter rule 4) | Full-state storage with an unconditional exhaustiveness claim | preserving (strengthens the claim) | implemented (`dive check --store exact`) for safety and, on Core, temporal properties (ADR 0158); ordered safety-frontier spill (`--frontier-memory-bytes`) and separately budgeted predecessor spill implemented for safety; temporal checks refuse spilled or reclaimed storage by name; seen/exact-store and graph spill still planned (ADR 0024, ADR 0031) | Charter rule 4; `crates/dive-api/tests/core_default.rs`, `crates/dive-api/tests/core_liveness.rs` (both stores equal at 1 and 4 workers); small-tier harness runs with `--impl-option store=exact`; D-007 |
| Structured results (`--output json`) | Human and `-tool` message streams; traces via `-dumpTrace json` only | Human-readable output | Versioned JSON: verdicts, stats, counterexamples as data, diagnostics, `options` block | preserving | implemented for parse/analyze/check and trace output; actual final temporal reports use schema 2; ordinary safety remains schema 1 | Charter ergonomics; D-008 |
| In-process library API (`dive-api`) | JVM process only | n/a | Embed checking, simulation and trace validation in Rust and `cargo test` | preserving | implemented for front-end, safety, final temporal and independent trace APIs; finite pure safety simulation added with independent validation; broader modes remain partial | Charter ergonomics |
| Native source work (`--source-coverage`) | `-coverage` reports a logical action-context cost tree | Off, also its TLC-equivalent setting | Native expression/generator counters at exact source locations, independently of verdict/witness proof | preserving | not implemented on Core: `--source-coverage` is a named refusal; the reference-engine implementation was removed with that engine (#791); frozen until after v0.1 (ADR 0153, #910) | ADR 0146; API/CLI source-coverage controls; D-008 |
| Final logical costs (`--coverage 0`, TLC `-coverage 0`) | Final action-context invocation/enumeration costs | Off, equivalent to TLC without `-coverage` | Separate original-source calling trees for Init/Next action-context costs | preserving | not implemented on Core: `--coverage 0` is a named refusal; the reference-engine slice was removed with that engine (#791); frozen until after v0.1 (ADR 0153, #910) | ADR 0150; `tlc-coverage-primary`; complete pinned cost fixtures; D-008 |
| Canonical `CHOOSE` order (`--choose-order=canonical`; TLC mode `=tlc`) | TLC picks the first satisfying element in its internal value order. Strings are ordered by the *interning order* of their tokens in the module text, so an unused definition `Unused == "alpha"` above `Init` changes `CHOOSE e \in {"zeta","alpha","mid"} : TRUE` from `"zeta"` to `"alpha"`. Non-empty sets order by size first, tuples by length first | **Canonical order** (owner-approved default, 2026-10-08): text-independent, restoring metamorphic invariance under reordering definitions | `--choose-order=tlc`, part of `--compat=tlc`: TLC's order exactly, including interning order, proven against TLC | changing | implemented in `dive-value` (`ValueOrder::Canonical` default, `ValueOrder::Tlc`; ADR 0012); the interner is fed in SANY/TLC's encounter order by `dive-model` (ADR 0012, "For the front end") | `docs/internal/survey/competitive.md` probes P2 and P7, in `conformance/corpus/probes/` (`P2Choose_str` is a registered expected divergence of the default profile); `crates/dive-value/tests/fixtures/specs/ChooseIntern*`, `PrintChoose`, `PrintSets`; D-006 |
| Output ordering (follows `--choose-order`) | Sets, record fields and function domains print in TLC's value order, so names (strings, model values, field names) print in intern order: `[qfb \|-> 1, qfa \|-> {1}]` when `qfb` is lexed first, `{"qsc", "qsb", "qsa"}` in order of first appearance | Canonical order (the `CHOOSE` order) | `--choose-order=tlc`, part of `--compat=tlc`: TLC's printing order exactly | changing (output text only, never a verdict) | implemented in `dive-value` (ADR 0012) | `crates/dive-value/tests/fixtures/specs/Print*`; D-006 |
| Pure JSON object ordering (`Json!ToJson`, follows `--choose-order`) | Object strings can depend on construction and normalization history | Canonical object order under the existing value-order policy | TLC value order refuses objects with two or more keys and compound keys containing multi-field records rather than inventing history | changing (JSON strings can affect predicates) | bounded native conversion with focused controls; Array/Object and host I/O remain refused; newly created TLC-profile trace names retain #124 refusal | consumed Json fixture, `crates/dive-eval/tests/json.rs` and `crates/dive-trace/tests/runtime_names.rs`; D-006 |
| TLA+ comparisons (`--comparisons=tla`; TLC mode `=tlc`) — **default** (Owner decision 2026-10-08; D-009) | TLC refuses some comparisons that TLA+ answers: `[a \|-> 1, b \|-> 1] = <<1>>` is an error while `<<1>> = [a \|-> 1, b \|-> 1]` is `FALSE`; `<<1>> \in [a : {1}]` is an error; whether `{<<1>>, [a \|-> 1, b \|-> 1]}` is an error depends on the order of its elements; `1 \in {1, "a"}` is `TRUE` but `"a" \in {1, 2}` is an error; a record literal refuses `= <<1>>` while the same function built with `:>`/`@@` gives `FALSE` | **TLA+ comparisons** and canonical finite-set construction (ADR 0153; D-028) | `--comparisons=tla`: answer `=` and `\in` between functions, records, tuples and sets as TLA+ defines them, symmetric and order-independent; stop with `unspecified-value` where TLA+ leaves the answer unspecified (`1 = "a"`, `<<1>> \in [a : {1}]`; D-062) | changing | implemented default in `dive-eval` as `Comparisons::Tla`; TLC comparisons built and tested under `--compat=tlc` | `crates/dive-value/tests/fixtures/specs/Asym*`, `ErrMem*`, `PrintMember`, `RvFcnRcd*`, `RvCanonAsym`; `crates/dive-eval/tests/options.rs`; D-009 |
| Exploration order (`--explore-order=value`; TLC mode `=tlc`) — **canonical by default** (Owner decision 2026-10-08; D-010) | Sets are explored (`\E`, `\A`, filters, maps, function constructors, `x' \in S`) in TLC's value order, so the module text decides which of two violations at the same depth is reported. The symbolic strategies keep no queue order and report, at one depth, an invariant, then a deadlock, then an action property | **Canonical order** (owner-approved default) | `--explore-order=value`: explore in the run's value order, canonical in the default profile, making that profile independent of the module text | changing (which violation is reported, and the counts and depth at the stop) | default (owner decision 2026-10-08) in `dive-eval` (`ExplorationOrder::Value`); `dive check` notes at every default-profile stop that the result may differ under `--compat=tlc`; detecting whether the order mattered is planned | Probe `StringOrderViolation` (TLC reports `InvZeta` after 2 states); `crates/dive-eval/tests/options.rs`; Examples `MissionariesAndCannibals` (226 generated vs TLC's 225) and `acp/ACP_NB_WRONG_TLC` (12,645 distinct vs 11,852), plus pinned PlusCal `SBB` (1,581 distinct / 3,042 generated vs 1,617 / 3,126), same violation, property and depth, registered in `conformance/expected-divergences.toml`; D-010 |
| Independent counterexample validation (`dive validate-trace`; every `dive check` counterexample) | TLC prints its counterexamples unchecked, and `-dumpTrace json` cannot be read back: sets and sequences are both arrays, strings and model values both strings | Every counterexample is replayed against the spec by a separate validator that shares no search code with the checker; a failure is an internal error, never a verdict | `dive validate-trace` checks any trace, including TLC's own `-dumpTrace json` and a Rust program's implementation traces (`dive_api::trace`) | preserving (never changes a verdict) | implemented in `dive-trace`, `dive-api`, `dive validate-trace` and the harness (ADR 0016 amendments 1–2); bounded independent deadlock/fairness enabledness; `dive check` wiring with WP-D2 | `dive-conformance trace-controls`: 12 of 15 TLC safety counterexamples valid, 3 refused by name, every mutant rejected; `crates/dive-api/tests/trace_controls.rs`; D-012 |
| Logical worker count (`TLCGet("config").worker`) | TLC reports its physical worker count, so specs asserting `worker = 1` (e.g. `MCDieHardest`) refuse to run in parallel | **1 (logical) at any `--workers`** (owner decision 2026-10-08) | `--compat=tlc`: physical count, as TLC reports it | changing (only for specs that read it) | implemented (`dive-check` `run_config`) | D-011; harness worker-invariance report |
| Action composition (`--action-composition=tla`; TLC modes `=off`, `=tlc`) — **default** (D-022) | `A \cdot B` is an error unless the JVM runs with `-Dtlc2.tool.impl.Tool.cdot=true`. With it, the intermediate states count as generated, so a state whose `A` steps all lead to states where `B` is disabled is not a deadlock, and conjuncts after the composition are also applied to the intermediate state | **TLA+ meaning**: composed successors only, deadlocks reported; compositions TLC's algorithm distorts (conjuncts after it, variables assigned before it) refused by name | `--action-composition=off` (part of `--compat=tlc`) is TLC's error; Core runs `--action-composition=tlc` (also `-Dtlc2.tool.impl.Tool.cdot=true`) with the TLA+ meaning and reports `action_composition: "tla"` with `action_composition_requested: "tlc"`, a nominal compat gap | changing | pure bounded mathematical composition in Core; the retained `dive-eval` implementation also supports TLC accounting; harness passes `tlc` for the Examples `action composition` feature | `crates/dive-eval/tests/cdot.rs` and `tests/fixtures/cdot/` (`CdDeadlock`: TLC success with 2 generated, dive deadlock; `CdConj`: TLC deadlock); D-022 |
| Run budgets (`--time-limit`, `--max-memory`, `--max-states`, `--max-depth`; ADR 0107) | No wall-clock limit (only the developer property `-Dtlc2.TLC.stopAfter`); memory bounded by the JVM heap, exhaustion is `SYSTEM_OUT_OF_MEMORY` (exit 1/255) with no structured result | no default `--time-limit` in either profile; `--max-memory auto` (half of physical memory) in both | without a user-set `--time-limit` a run has no time limit; any exhausted budget reports `verdict: stopped` with resource, limit, observed value, phase and progress, exit 5 | changing (a run that exceeds a set limit or the default memory ceiling stops without a verdict) | implemented for `dive check` (safety, capture, temporal analysis; inline and parallel engines); explicit state/depth ceilings are opt-in and also bound temporal capture on Core (ADR 0158); finite DFID and simulation share the same time/memory policies, with explicit after-loading execution scope | `crates/dive-api/tests/budget.rs`, `crates/dive-liveness/tests/budget.rs`, `crates/dive-check/src/budget.rs` tests; harness budgets `crates/dive-conformance/src/pipeline.rs`; D-026 |

The opt-in [native distributed safety route](user/distributed-safety.md) extends
D-001's preserving ordered-commit contract to explicitly trusted authenticated
processes (ADR 0151). Its TLC-equivalent setting is distribution off. Current
pure safety/refusal/private-admission bounds and complete-unit retry are explicit;
focused both-profile process/word controls do not claim broad distributed-family
or performance qualification. It introduces no result-changing default.

## D-027: Hidden successors in ENABLED

Core and the symbolic strategies isolate the successor of a closed
`ENABLED` action whose variables map to different root variables, for each
`ENABLED` on its own. The instance can also
give constants a value that no state changes, as in `WITH x <- n, L <- 2`.
Each candidate
supplies the primed values used by lazy actuals and `LET` definitions.
TLC's root-variable cache can reuse a previous hidden value (B2 and B4
in the [Core contract](developer/core/02-semantic-contract.md)). The
default also checks those hidden assignments during independent replay.

In `lazy-enabled-cache/hidden_remove_two` and `lazy-query-lifetimes/` cases
`delayed_helper_remove_two`, `delayed_let_remove_two`, `delayed_let_sibling_or`
and `leading_helper_remove_two`, the second choice enables the step.
TLC reports an initial `Inv` violation (2107, exit 12, no counts).
The default succeeds (2193, exit 0, two generated, one distinct, depth one).
For `delayed_let_remove_two_inverse` and `leading_helper_remove_two_inverse`
the same choice reverses that outcome. The default reports `Inv` on the
initial state (2107, exit 12, one generated and distinct, depth one).
Only the violation has a finite one-state word. Every word must validate.

`--compat=tlc` retains the named refusal on these nonidentity mappings.
Independent replay in that profile keeps the original TLC answers.

## D-028: Canonical finite-set construction

Core finite-set literals and mapped sets use canonical order and extensional
identity, independent of TLC's mutable normalization history (ADR 0153).
This is an owner-approved changing default extending D-009. Mixed structured
sets can therefore produce a validated answer where TLC raises a construction
error. Direct scalar comparison errors remain unchanged. Symbolic domains stay
lazy; canonical construction does not enumerate every member of a powerset or
function set merely to test membership.

Bag union, difference, addition and mapping also construct their resulting finite
function domains in canonical order. They can retain concrete record keys with
different payload shapes. Nominal TLC comparisons keep checked normalization.
The `BagCounts` and `BagFailure` controls exercise counts and trace replay.

Identity-demanding operations require complete materialized children, including
singleton set elements, function keys and values, and compound states. An
unproved symbolic identity is `unsupported`, never structural inequality or a
specification evaluation error. Lazy operator membership and cardinality remain
available without this identity claim. Independent replay applies the same
boundary and cannot certify a violation or error word using an implementation
refusal.

The TLC-equivalent setting would retain TLC's constructor-object history. Core
intentionally does not implement that setting: nominal `--compat=tlc` uses
canonical producers with its existing checked-comparison refusals. The gap is
listed in [tlc-differences.md](tlc-differences.md#d-028-canonical-finite-sets).
The existing pinned `NxInLazyCup` control generates 10 states in TLC and 7
in default Core, with 3 distinct states, depth 2 and no queued states in both:
canonical enumeration removes the repeated `[a |-> 1]` from the lazy union.
`core_rules` asserts that exact generated-count difference without an oracle edit.

The symbolic strategies count the same way in both profiles. A union that
`x' \in` enumerates over a set held in a variable yields each member once: with
`s = [a : {1, 2}]`, `x' \in s \cup {[a |-> 1]}` generates 7 states where TLC
generates 10.

The same counts apply to `x' \in UNION {s, {[a |-> 1]}}` when `x` starts at
`[a |-> 0]` and `s` stays fixed. TLC generates 10 states. Core and the
symbolic strategy generate 7 in both profiles. All find 3 distinct states
at depth 2. If both inner sets are explicit record lists, as in
`UNION {{[a |-> 1]}, {[a |-> 1], [a |-> 2]}}`, TLC also generates 7.

The same difference applies to initial membership. With
`Init == x \in ([a : {0}] \cup [a : {0,1}])` and `Next == UNCHANGED x`,
TLC emits three initial witnesses and five states overall. Default Core emits
two initial witnesses and four states overall. Binding the union to `S` in
`LET S == ... IN S` gives the same results. Nominal compat refuses the direct
form and reports the canonical counts for the `LET` form. Every completed
run succeeds with two distinct states, depth one, exit zero and an empty
queue.

Tests: `core_receiver_consumers` covers both MixedView literal orders,
MappedMultipleSubsets, independent valid/invalid words and large symbolic domains.

The shared evaluator uses the same construction for independent replay.
A set whose identity depends on an equality TLA+ leaves open is never built
(D-062): membership and `\A`/`\E` read its elements as written, and every
other use stops with `unspecified-value`. So the controls whose answer depends
on such a set now stop where TLC does, 1 distinct / 1 generated / depth 1,
exit 75 (owner ruling 1, 2026-12-14): `graph-empty-product/LazyProductHistory`,
`reference-finiteness-demand/AliasSizeAfterFiniteness`,
`set-conversion-demand/AliasSizeAfterProjection` and `NonemptyMixedProjection`,
and `crates/dive-api/tests/fixtures/comparison-receiver-unclassified/InitialOverride.tla`.
Four controls keep their completed answers, because every identification
gives the same one: `graph-demand/DemandedEdges` (the invariant is FALSE),
`graph-demand/SimpleEmpty` and `graph-empty-product/LazyDemandedProduct`
(a graph with no nodes) and `product-operations/DemandedRawProductSize`.
A product, record set or function set that is empty whatever such an axis
holds is empty: `set-conversion-demand/OtherConvertedConsumers`,
`product-operations/FiniteFunctionDomainHistory` and
`compound-domain-emptiness/EmptyRecordSkipsMixedInit` match TLC.

Real argument errors remain errors: `graph-demand/FieldPriority` reaches the
edge-field type error, `set-conversion-demand/AntiFunctionRawEmpty` rejects a
set where a function is required, and `set-diagnostic-demand/PrefixReverse`
reports the nonempty-set requirement. Core reaches these real argument errors
without receiver-history admission. The other empty-prefix controls
`PrefixNestedReverse`, `PrefixNestedUnknown`, `PrefixUnknownAfterEmpty` and
`PrefixInfiniteAfterEmpty` also report that requirement; `PrefixUnknownFirst`
and `UnknownFirstProjection` retain the demanded non-set operand error. Each
reached initial error has 1 distinct / 1 generated / depth 1, exit 75; independent
named-error words validate, while changed error/state claims fail. The
`ConvertedEmptyProducts` positive/opposite fixture matches TLC: success 3/3/3
or initial `Inv` violation, exit 12, with a validated violation word. Core reports
1/1/1 for the initial violation; TLC omits those statistics.
Context-only TLC observations remain
unclassified; no deciding oracle class is inferred for registry entries.

## Oracle facts behind the registry

- **Reflexive model-value membership (D-009).** The exact
  `construction-set-history/ModelBadPrefix` model checks `a \in {1,a}`.
  Its default run succeeds with 2 distinct/generated states and depth 2;
  pinned TLC reaches the earlier typed-model prefix comparison and stops with
  fingerprint exception2147, exit75, at 1/1/depth1. The registry recognizes
  only this model's default success, exact exit75→0 and generated1→2 pairs,
  and its differing verdict/class/distinct/depth fields. It supplies no trace
  permission or strict-profile waiver and never counts as agreement. This does
  not specify the answer to arbitrary mixed-type comparisons.
  A second entry covers `--strategy symbolic-path`, which gives the same answer
  and reports no counts.

- **Receiver comparison controls (D-062).** Ten exact models in
  `comparison-receiver-primary` compare a tuple with a record of the same
  size, or nested integer and Boolean tuples, so their result depends on an
  identity TLA+ leaves open. The default profile stops with `unspecified-value`
  at TLC's verdict, exit and counts, with class 2103 where TLC reports
  `TLC_FINGERPRINT_EXCEPTION` (2147). Each registry entry pins only that class
  pair. `SubsequentInvariant` agrees with TLC.

- **Introspecting specs.** Specs can legitimately depend on `TLCGet("config").worker`. The owner-approved default reports logical 1; `--compat=tlc` reports the requested physical count, matching TLC. `MCDieHardest` therefore runs in the default profile at any width but fails its assumption under multi-worker compat mode. Physical threads remain visible in the result (D-011).

- **Finite temporal prefixes (D-008).** `QtEmpty` prints temporal violation 2116
  and a finite initial-state trace, but exits with safety status 12 rather than
  ordinary temporal status 13. The harness preserves both facts and verifies
  the specific complete stream shape. TLC-exact phase-L checker behavior remains
  pending; this parser correction does not enable a new checker default.

- **Action-composition generated counts (D-022).** The harness registry
  recognizes, in the default profile and as a TLC-profile compat gap, the exact TLC/native pairs 1,350,001/900,001 for
  `FiniteMonotonic/MCCRDT.cfg` and 17,425/11,617 for `MCReplicatedLog.cfg`.
  Both entries permit no other differing field. The original full gate at
  `345a9bd1` exposed the missing MCCRDT entry after that model reached a
  completed result: success 2193, physical exit 0, 25,000 distinct states and
  depth 16 agreed; only the already documented 450,000 composition intermediates
  differed. The original failed gate remains a failure, and this classification
  is expected divergence rather than strict agreement. Issue #413 records the
  evidence. Goldens and checker behavior are unchanged.

- **Composition nonstuttering and fairness (D-022).** Independent bounded TLA
  replay tests the original-to-final edge. For `(x'=1) \cdot (x'=0)` at `x=0`,
  `ENABLED <<A>>_x` is false and both fairness kinds hold on the stuttering word.
  Pinned experimental TLC answers true and violates each fairness property.
  These exact truth fields are the additional D-022 scope, proved by finite
  relation enumeration and retained oracle facts in
  `crates/dive-trace/tests/fixtures/composition/`. No unrelated field is waived.

## Refusals where SANY accepts

These are not divergences, because `dive` gives no different answer: it refuses with
an explicit error code and never approximates (soundness rule 3).

- **Very deep syntax** (`DIVE-S0040`; ADR 0009). SANY's parser is limited only by the
  Java stack.
  - `dive-syntax` refuses nesting of more than 256 expressions, proofs or modules.
  - It also refuses a module unit whose syntax tree is more than 2048 levels high, such
    as a chain of thousands of `+`, because rowan frees trees recursively.
  - Tests: `crates/dive-syntax/tests/roundtrip.rs`. No corpus module comes near either
    limit.
- **Very deep cfg sets** (`DIVE-C0030`). `dive-config` refuses constant values with sets
  nested more than 1024 deep. TLC parses them recursively and fails with a stack overflow
  at a depth that depends on `-Xss`. Test: `crates/dive-config/tests/robustness.rs`.
- **Very deep values** (`DIVE-V0030`; ADR 0012).
  - **What is refused.** `dive-value` refuses printing, JSON, and TLC's checked comparison, equality and membership for values nested more than 500 levels deep.
  - **What still works.** Dropping, `==`, `cmp_with`, hashing and FP64 are iterative and handle any depth.
  - **TLC's limit.** TLC recurses up to its JVM stack (`-Xss`).
  - **Tests:** `crates/dive-value/tests/limits.rs` and `review_adversarial.rs` (a million levels for dropping, 200,000 for `==` and fingerprints, on a 2 MiB stack).

## TLC cfg reader artifacts (candidates)

`dive-config` reads every cfg exactly as the pinned TLC's `ModelConfig` does. There are no
disagreements on 886 corpus files or on 99 mutants; see
`crates/dive-config/acceptance/README.md`. The behaviors below look like artifacts of
TLC's reader rather than intended format rules. Each has a minimal case with TLC's
recorded result. dive matches TLC on all of them, and warns (`DIVE-C0100`–`C0102`)
where TLC accepts input that it will later fail to resolve. A future opt-in, result-changing
`--cfg=strict` could reject them. Nothing is implemented.

| Case | TLC behavior |
|---|---|
| `CfgNegativeInt` | `N = -1` cannot be written: `-` becomes a model value, then 5006 on the next entry. The default profile reads `-1` as the integer ([D-052](#d-052-negative-and-wide-cfg-integers)); `--compat=tlc` matches TLC. |
| `CfgBigInt`, `CfgHexInt` | Integers above 2^31−1, or written in `\h`/`\o`/`\b` notation, fail as `GENERAL` (1000, exit 255), not as config errors (exit 151). The default profile reads decimal numerals of any size ([D-052](#d-052-negative-and-wide-cfg-integers)); `--compat=tlc` matches TLC. |
| `CfgCommaList` | `INVARIANT A, B` is accepted with `,` as an invariant name; TLC fails later (2229). |
| `CfgKeywordAsValue` | `INIT NEXT` makes `NEXT` the init predicate. |
| `CfgSetTrailingComma` | `{1,}}` is a set containing the model value `}`. |
| `CfgStringRaw` | cfg strings keep escapes verbatim (`"a\nb"` has four characters), unlike TLA+ strings. |

## Successor-generation artifacts (candidates)

`dive-eval`'s successor generator reproduces TLC's enumeration rule by rule
(`crates/dive-eval/src/next.rs`). These TLC behaviors look like artifacts rather than
intended semantics. dive matches TLC on each, or refuses where TLC's answer depends on
history it does not track. Nothing different is implemented. Fixtures and TLC's
transcripts are in `crates/dive-eval/tests/fixtures/next/`.

| Case | TLC behavior |
|---|---|
| `NxInLazyCup` | `r' \in [a : {1}] \cup [a : {1, 2}]` generates `[a \|-> 1]` twice per state (10 generated, 3 distinct; 7 for `[a : {1, 2}]`). The count also depends on whether TLC already normalized and cached the same lazy set object. dive refuses the case. |
| `NxFastPath` | The all-assigned shortcut runs only while warnings are on, so `-nowarning` changes "states generated": 7 by default, 37 with `-nowarning` (4 distinct either way). |
| `NxForallOrder` | `\A` in an action visits its first binding, then the others last first. |

## SANY acceptance artifacts (candidates)

`dive-syntax` matches SANY's parser acceptance exactly by default. Zero disagreements were found across 13,646 modules; see ADR 0009. SANY rejects the inputs below, and they look like artifacts of its JavaCC implementation rather than TLA+ semantics. Each has a minimal spec with SANY's recorded verdict in `crates/dive-syntax/tests/sany-cases/`.

They are recorded so that a future opt-in `--syntax=lenient` (result-changing) could accept them deliberately. They are not implemented.

| Case | SANY behavior |
|---|---|
| `SetEnumCommaIn` | `{a, b \in S}` is a syntax error. |
| `SetMapIn` vs `SetMapInUnicode` | `{f(a) \in b : a \in S}` is rejected with `\in` but accepted with `∈`. |
| `RecordKeywordSecond` | A keyword works as a record field only in first position. |
| `InstanceKeywordName` | Top-level `INSTANCE ACTION` is rejected, but `LOCAL INSTANCE ACTION` is accepted. |
| `LexStepInExpr` | `3 <4> 5` is rejected because `<4>` lexes as a proof-step token. |
| `BadJunctionLexeme` | `a./\` lexes as a token that no grammar rule accepts. |
| `OpArgPlus` | `F(+)` lexes `(+)` as `⊕`. |

## SANY semantic-analysis artifacts (candidates)

`dive-sema` matches SANY's semantic acceptance exactly by default: zero disagreements on
the corpora, the error corpus and 12,441 mutants (`crates/dive-sema/acceptance/README.md`).
The cases below are places where SANY's verdict looks like an artifact of its
implementation rather than of TLA+. Each has a minimal spec with SANY's recorded verdict
in `crates/dive-sema/tests/sany-cases/`.

They are recorded so that future opt-in options could deliberately differ: a lenient mode
for valid specifications SANY rejects, and a strict mode for suspicious ones SANY accepts.
None is implemented.

| Case | SANY behavior | Possible option |
|---|---|---|
| `UnicodeNat` | `1 \in ℕ` with `EXTENDS Naturals` is "Unknown operator: `ℕ`": `ℕ`, `ℤ` and `ℝ` lex as identifiers that no standard module defines. | lenient: read them as `Nat`, `Int`, `Real` |
| `LetInstanceInner`, `ProofInstanceStep` | An `INSTANCE` of an inner module inside a `LET` or proof step makes the loader read the inner module a second time from the root file's text (`MonolithSpecExtractor`), then reject "Multiply-defined module". | lenient: resolve the inner module |
| `LabelOnAssumeProve` | A label inside an *unnamed* `THEOREM ASSUME ... PROVE` is "not in definition or proof step". | lenient |
| `DupVariable`, `DupConstant`, `DupTheoremName`, `DupStepNames` | Declaring a variable or constant twice, or reusing a theorem or step name, is only a warning (4801). | strict: reject |
| `UnnamedInstanceConflict` | `z == 2` then `INSTANCE P` with `P` defining `z == 1` is a warning; the instantiated `z` is silently dropped. | strict: reject |
| `BoxLetAction` | `[](LET y == 1 IN x' = x + y)` is accepted; the stuttering check on `[]A` looks only at a bare operator application. | strict: reject |
| `TemporalInIf` | `IF []TRUE THEN x' = x ELSE TRUE` is accepted; the mixed action/temporal check covers `/\`, `\/`, `=>`, `<=>` and junction lists, not `IF` or `CASE`. | strict: reject |

## Approved M6 additions (2026-10-09)

The checking-only TLC adapter uses D-008's existing human/JSON
reports and D-013's bounded short-lasso selection: `dive tlc -lncheck final`
selects that backend directly. Tool framing and other TLC mode protocols remain
named refusals. Filename normalization belongs to the adapter; native file APIs
are unchanged. The adapter reads and parses the configuration first, matching TLC's
input-error priority. See the
[checking guide](user/checking.md#tlc-checking-entrypoints).

| ID | Capability | Intended default | TLC counterpart | Status and evidence |
|---|---|---|---|---|
| D-013 | Liveness counterexample selection | `--lasso=short`: shortest prefix, deterministic short cycle | none: TLC's exact lasso is not a parity obligation (ADR 0082); `--compat=tlc` keeps the short validated lasso. `--lasso=tlc` was withdrawn on 2026-10-12 and its emulation removed | partial implementation: bounded final Rust API with WF/SF, finite constant-domain quantifiers, pure constant/state-argument operators and independent scoped ENABLED covers, original property claims and independent validation; explicit final/short CLI access with mixed-profile reports and eligible ordinary TLC-profile final access; bounded ordered parallel capture with 1/4/8/chaos controls; eligible ordinary dive-profile requests use bounded deterministic completed-level checks (D-014); remaining recovery/error and resource boundaries retain named refusals. ADRs 0017–0018, `LvNoFair`, `LvTwoLoopsRev`, fingerprint series |
| D-014 | Periodic liveness scheduling | Eligible ordinary dive requests: deterministic completed-level checks once the graph has at least 2^16 states by default (selectable with `--periodic-min-states`) and has doubled since the previous check (`options.lncheck: deterministic`, ADR 0018 §7) | Ordinary TLC profile and explicit `--lncheck final --lasso short`: final checking; no TLC wall-clock emulation | Bounded implementation; ordinary prefix checks search the first configured property, and opt-in `--lncheck periodic-all` searches every configured property in order in either profile; prefix words require fresh typed and serialized validation, actual partial counts retained; no corpus or performance claim |
| D-015 | Malformed symmetry declarations | Reject non-bijective functions | TLC acceptance under `--compat=tlc` | bounded checked/TLC closure and pure safety reduction implemented; default non-bijections refuse before search, compat reproduces SyNonBiject; staged startup warnings match source-backed probes; TLC quotient liveness, randomness and unverified declaration/value shapes still refused; supported whole-run unreduced temporal checking follows D-005 (ADRs 0019 and 0085) |
| D-016 | `SYMMETRY` of a model it does not preserve | Search every state and give the reason; the reduction applies only when the permutations are shown to leave the model unchanged | The reduction always applies under `--compat=tlc`, and can hide a violation or an evaluation error | implemented: a check before the search, and tests of `CHOOSE`, library calls and early stops during it (`crates/dive-api/tests/symmetry_default.rs`). Registered: `BookKeeperProtocol` (42/69/4 distinct/generated/depth reduced, 136/136/4 unreduced) |
| D-017 | Host access from a specification | No access without explicit category grants | Explicit grants also required under `--compat=tlc`; restrictions are reported | partial: bounded Reference startup IOEnv/TXT inputs, recorded assumptions and fresh CLI/API replay; runtime reads, writes, exec, recovery and unproved TLC name ordering refuse (ADR 0148, #757/#758); full corpus host models remain unqualified |

## Temporal constructor restrictions (candidate, D-013)

The pinned TLC accepts the syntax but cannot check temporal CASE (`CdCaseOverlap`,
2213, exit 255) or an action-guarded temporal IF (`CdAction`, 2214, exit 255).
Minimal specs and raw results are in
`crates/dive-api/tests/fixtures/temporal-conditionals/`. Pure state- and
temporal-guarded IF works. Broader support may become a named TLA+ formula option;
it is not an adopted default. Both checker profiles retain explicit refusals.

D-013 finite-predicate coverage now includes constant-domain quantified actions
and state predicates. Six clean `action-quantifiers` probes match final truth/counts;
independent ENABLED uses necessary covers rather than the checker enumerator.
Exact TLC temporal ordering, timing and selection remain pending.

D-013 scoped predicate coverage includes pure LET values/operators and
independent covers over their captured contexts. Six clean `temporal-let`
probes match final truth/counts; exact TLC temporal selection/timing remains open.

D-013 INSTANCE predicate coverage includes pure value/variable substitutions,
nested contexts and priming. Six pinned `Is*` probes match final truth/counts
in both profiles/stores. Operator substitutions and independent substituted
disabledness proofs remain refused; strict TLC temporal selection is pending.

D-013 finite-data coverage includes constant-domain set maps, filters and
function constructors with retained local contexts. Seven pinned `Bc*` probes
match final truth/counts in both profiles/stores; bounded state-dependent
predicate domains are now supported, while effects remain refused. Strict TLC temporal selection/timing remains pending.

D-013 independent validation now supports finite constructor bindings in necessary
ENABLED covers (`constructor-covers` probes); primed domains, uncovered reads
and bounds remain named refusals. No strict temporal compatibility claim changes.

D-013 state-dependent predicate domains are read at each concrete state/edge,
with pure symbolic bindings only for static level/purity analysis. Eight `Df*`
probes match final truth/counts in both profiles/stores, and every violation
validates independently. Infinite/oversized concrete domains and dynamic
temporal quantifier expansion remain named refusals.

D-013 finite predicate coverage includes bounded CHOOSE and pure Min/Max-style
operators over constant or state-dependent domains. Domain levels are retained
even when bodies ignore their binders. Five `Cf*` probes match final truth/counts
in both profiles/stores; existing canonical/TLC choice ordering is unchanged.

D-013 pure value/action helpers now retain action-level caller arguments (for
example `IsStrictPrefix(log, log')`). Four `Aa*` probes match final truth/counts
in both profiles/stores with independent periodic validation. Temporal-helper
action arguments, temporal-valued/higher-order forwarding and effects remain
refused; this does not enable strict TLC temporal checking.

D-013 bounded final/short fairness uses separate recurring-edge conditions and
reachable products, without increasing resource defaults. Three five-process
`fairness-factoring` probes match final truth/counts in both profiles/stores;
fresh independent validation rejects an unfair stuttering mutant. DiningPhilosophers
also matches; the remaining LM1 refusal names VIEW graph capture. Exact TLC
planning, scheduling, lasso choice and parallel capture remain pending.

### Empty symmetry declarations (candidate)

The pinned TLC normal CLI accepts SyEmpty in SANY, then exits 255 with
GENERAL and `IllegalArgumentException` for `SYMMETRY Sym`, `Sym == {}`.
Its direct closure kernel throws for zero or one supplied function. The new
bounded kernel returns `TooFewGenerators`; binding/reduction remain refused.
No alternative empty-declaration default is adopted. Raw evidence:
`crates/dive-model/tests/fixtures/symmetry-group/` and the corresponding
under-consideration entry in `docs/tlc-differences.md`.

D-013 finite lazy-domain bindings now support bounded `SUBSET S`, `[S -> T]`,
record sets and Cartesian products, including nested constructors and the
singleton empty-domain function with an infinite range. Eight pinned `Ld*`
models match final truth/counts in both profiles/stores at requested workers
1/4/8; actual final capture remains sequential. Preflight preserves raw operand
normalization order and bounds component and generated value slots. Deferred,
infinite, oversized and excessive-work domains remain named failures. This does
not change the strict temporal compatibility refusal.
## D-018: DFID depth exhaustion is incomplete

The pinned `-dfid N` is a maximum level, despite the CLI describing an initial
depth. `DfidBound` (`Init == x = 0`, `Next == x' = x + 1`) exits zero at
`-dfid 2` after 2 generated/2 distinct and at `-dfid 4` after 7/4, without
completion message 2193. Native DFID reports a depth-bound stop as
incomplete with no exhaustive-proof claim. `--compat=tlc` retains the measured
TLC exit status while exposing the incomplete termination; the default uses an
explicit incomplete disposition. ADR 0021; clean controls under
`crates/dive-api/tests/fixtures/checker/dfid/`.

**Refusals:** TLC rejects `-dfid` with several workers or with temporal
properties as general error 1000 (exit 255). `dive dfid` refuses both by name
(`DFID multiple workers`, `DFID temporal properties and fairness`) with exit 3
in both profiles; `crates/dive-cli/tests/mode_refusals.rs`.

**D-002 DFID replay finding:** the same seed 7/aril 3/fingerprint 0 yields
both `0,1,3` and `0,2,4` on `DfidBranch`. `DFIDWorker` self-seeds its Java
generator instead of using the CLI seed. Native default replay is implemented;
TLC mode reports all actual worker seeds and distinguishes replay overrides.

## D-019: DFID cross-root witness prefix

Pinned `DFIDWorker.run` leaves `curLevel` from the previous initial root when
`doNext` checks the next root; `printInvariantTrace` walks that stale stack.
`DfidRootsMixed` clean controls emit both the valid `1,2` and truncated `1`
witness for the same invariant violation. The truncated word does not exhibit
the violated invariant. Native DFID keeps the actual concrete root/path and
certifies it independently. TLC printed-witness reproduction is a named
unsupported display mode, never a validated witness. Raw primary observations
are retained; structured native trace selection does not claim equality in this
case. See ADR 0021 and [D-019](tlc-differences.md#d-019-dfid-can-truncate-a-counterexample-after-switching-initial-roots).


D-013 bounded deferred-domain support admits closed pure captured filters over
finite structural inputs and maps over those filters. Six clean `finite-deferred-audit`
probes match final truth/counts in both profiles/stores with independent periodic
validation. Preflight bounds input and conservative output work before predicates
run; cached results do not bypass the original input bound. Infinite/opaque/
effectful domains and recursive scoped functions still refuse. This is staged
F-007 evidence, not strict temporal certification; F-006 recursive scope support
remains open. The original full ten-row study retains its nine refusals/bounds
and one timeout until a new immutable whole-selection report is completed.


D-013 filter admission additionally refuses opaque captured Rust operator
arguments and unproved captured thunk/function effects before invocation. This
preserves the F-006 gap; IR call-site effects alone do not prove operator values
supplied dynamically through the Rust scope API pure. The native no-output
regression and retained pre-fix repro are implementation controls, not TLC
conformance evidence.

D-013 retained temporal expression arguments now support direct/local calls and
forwarded nested substituted bodies in the explicit final/short path, including
supported ENABLED expressions. Raw controls and the complete native matrix live
in `conformance/probes/temporal-forwarding/`. Exported INSTANCE temporal-formal
calls rejected by the pinned oracle remain named refusals; recursive/higher-order
scope support remains partial. No result-changing default or resource limit changed.

D-013 temporal endpoint checks also refuse missing scoped expression/definition
metadata without panics. Public evaluator construction and scope admission now reject malformed IDs,
redirect signatures/cycles and foreign captures before interning or callbacks
(ADR 0028, #129). Bare indices still cannot prove foreign provenance, and this
does not certify arbitrary caller-supplied semantic annotations; F-035 stays
partial. The same malformed-input checks apply in both compatibility profiles.

D-013 planning progress now includes a bounded, separate TLC normalization and
pre-tableau grouping projection (ADR 0025, `tlc-planning` controls). It preserves
predicate occurrence tags, exact DNF encounter order, recurrence collection,
EA/AE classification and first-encounter OOS/PEM bins. Original property names
remain available independently of combined DNF. This is diagnostic planning
support only: no new default or strict integrated-liveness
claim. Existing opaque/scope/effect and construction-limit refusals remain.

D-013 diagnostic planning now also projects bounded TLC particle/tableau
numbering and promise identities (ADR 0027). Actual pinned graph fields and
independent periodic/closing-witness controls cover this artifact; it never
reports a temporal verdict. Empty/nonpositive direct structures, actions,
unchecked group/tag/bin metadata, opaque/effectful scopes and resource limits
remain named refusals. Strict integrated TLC liveness, phase-L timing, SCC and
witness selection remain unsupported by this stage. Original configured/Action
claims and derived role names stay separate; no new default is adopted.



### PlusCal translator artifact admission (candidate/current limitation)

Clean pinned `pcal.trans` exits 0 for a sequential variable named `Next` or
`vars`, but SANY rejects each generated module. All five SANY-invalid outputs
in the complete translation matrix remain visible. Native generation refuses
generated-operator collisions in both profiles and admits an artifact only
after complete-module syntax/name/level analysis. Scoped name rewriting,
multiline substitutions and branch labels now follow the pinned translator;
successful generation does not imply an available Full algorithm checksum. No alternate
naming default is adopted. Minimal example, raw evidence and pending options
are recorded in `docs/tlc-differences.md` and `docs/pluscal-translation.md`.

D-008 public Rust admission additionally checks model/evaluator ownership at
independent proof entry points. Opaque deferred bindings refuse without invoking
caller callbacks; native captures are inspected structurally. Original panic and
pre-interning observations are retained in
`crates/dive-api/tests/fixtures/public-context/`. These are native safety controls,
not TLC parity certification or a new result-changing default.

The sequential normalization follow-up matches pinned automatic-label option
defaults, default model-value initialization and sequential label modifiers;
[its full selection](pluscal-translation.md) retains branch/name refusals. No
alternate label/fairness default is introduced. Process/procedure/macro and
historical/checksum/map contracts remain pending.

D-013 diagnostic phase-L receipts now retain concrete TLC successor slots and
logical capacity history, with ordered null-tableau bins and separate initial
consistency (ADR 0029). All receipts say graph_insertion=false. Tableau graph
revisitation, wider diagnostic execution and unproved state-kind IF planning
remain explicit refusals; strict integrated liveness remains unsupported. The
original native error-order gaps (#147/#149) are retained and receive no match credit.

D-013 planning/error-order update (#147): `[]<>(IF x = 1 THEN 1 \div 0 = 0
ELSE x = 2)` raises TLC code2179 before any exploration, even if a reachable
state would not select the erroneous branch. The TLC-shaped native planner now
preserves that error and the reference's distinct user-call/boolean fallbacks.
No alternate default is adopted: independent formula evaluation keeps its
existing semantics, and strict integrated liveness remains unsupported. Complete
24 current controls, original18 and the native false completion are retained in
`conformance/probes/state-if-planning/`. That capture predates the bounded
pure state-IF admission in explicit final TLC mode (#168);
ordinary periodic scheduling and upstream-refused temporal-argument IF forwarding remain refused.
This is a native limitation repair, not family certification.

The [single-process increment](pluscal-translation.md) matches unfair constant-ID
and finite-membership process storage/action semantics and the distinct process
`-label` default. Subsequent bounded fairness and multiple-block support is
described below; unproved names remain named refusals.
Constant-ID `self` references that leave the primary output SANY-invalid are
retained without artifact credit; no alternate mathematical default is adopted.

D-013's next staged graph path now consumes concrete source receipts into actual
native graph nodes for one null-tableau OOS. The safety pool retains original
successor values and reports its true execution width; graph/predicate commits
run inline in logical source order. Twelve complete pinned graph projections
match fields at widths 1/3/4/8; all fifteen selected rows and clean TLC outcomes
are preserved in `conformance/probes/tlc-phase-l-graph/`. Resource and opaque-scope
refusals are explicit. This is graph evidence, not strict temporal verdict or
TLC stopping/SCC/lasso/scheduling credit; #140 remains open.

Checkpoint evidence for D-007 is preserved in
`conformance/probes/native-checkpoint/README.md`. TLC recovery resets counters;
original totals are an opt-in proposed native capability, not an approved default.
An incomplete native pause must never report a complete model-checking verdict.

The [bounded process-fairness increment](pluscal-translation.md) adds weak/strong
declarations, label guards and explicit pinned fairness options. Translation
artifacts remain nonproof results. Unproved/overlapping process domains, procedure fairness, renaming
and unproved domain normalization are still named refusals; full-family
certification remains pending.

D-008 also records a pinned PlusCal fairness line of 87 columns under the
default 78-column setting. Native generation currently preserves the measured
reference junction grouping in both profiles; a width/layout improvement remains
pending. The minimal source and raw output are retained in the fairness corpus.

D-008 public Rust admission also covers ordinary/native checker startup and
bound graph capture (#157): malformed arena IDs and foreign predicate/action
contexts refuse before effects; error-report metadata cannot index an invalid
variable declaration. Stable context codes and original panic evidence are
retained in `conformance/probes/public-ir-admission/`; F-035 stays partial.

The [multiple finite-process increment](pluscal-translation.md) proves
per-block storage, label and fairness ownership for disjoint literal domains.
Overlapping IDs, namespace rewrites and cross-process local references remain
explicit refusals in both profiles. Full translation families remain partial.


Pure supported VIEW and safety symmetry now compose with D-007 native recovery
(ADR 0038). Saved visited keys are recomputed through the configured search
path, while actual concrete discoveries/predecessors remain unchanged. The
separate concrete witness validator rejects altered equivalent-key Init/Next
states. Runtime/graph/liveness recovery remain refused; no default
or independent archive-certificate claim changes. Captures and the initial
unused-standard-body refusal are preserved in
`conformance/probes/native-checkpoint-keys/README.md`.

### D-008 progress: native PlusCal artifact admission


The bounded [native macro translator](pluscal-translation.md) retains all invalid
primary outputs as diagnostic evidence. Under D-008, public CLI/API module
admission rejects them in both profiles and never grants artifact/proof credit.
Lexical macro substitution itself remains reference-compatible; general binders,
procedure interactions and name rewrites remain explicit refusals. No new
capture-avoidance or Unicode-string default is adopted.



The recursive procedure selection adds a D-008 artifact-admission case: a
zero-parameter same-procedure adjacent call/return produces a blank conjunction.
Pinned `pcal.trans` reports success, but SANY rejects the generated module.
`Recursive_C_self_tail_no_params` retains the raw source/output and rejection
before native changes; the full P-syntax selection is retained too. This is
candidate evidence, never an admitted artifact or finite-loop proof. Native
public admission keeps invalid primary output rejected in both profiles; no
silent repair/default is adopted.

### D-013: ordinary TLC-profile final route

Eligible ordinary TLC-profile requests now reuse the existing pure bounded final
analyzer, actual configured-role dispatch and fresh independent word validation.
The selected schedule is reported as final, with deterministic short witnesses;
periodic scheduling, finite-prefix stopping (except for a property that every
behavior violates) and general temporal error timing are not implemented by this
route. Actual completed counters remain observable in
schema 2; safety-only roles keep the complete ordinary schema-1 result and startup
host. Ordinary default-profile requests use D-014's deterministic completed-level
schedule instead. Excluded options retain their
existing named refusals. See [the temporal guide](user/temporal.md#ordinary-checking-in-the-tlc-profile)
for precise eligibility. This changes no resource bounds or periodic defaults.


D-013 acceptance resource policy: file-based eligible ordinary/final checking
uses compact acceptance-buffer bytes (8,000,000) and independent materialization
work (32,000,000) in both profiles. Existing public custom-limit APIs retain
legacy cells; additive APIs select the new policy explicitly. TLC has no fixed
counterpart, so exhaustion is a resource refusal, never a verdict. Covered
allocations and excluded owners are listed in [the temporal guide](temporal-api.md).
This does not bound process memory or change vertex/edge/domain/transition limits.


### D-013 historical increment: ordered temporal execution

The earlier staged source records this scope; the later explicit final CLI
contract is described in the current user guide.

The bounded Rust execution path now commits real multiple-OOS/tableau graphs in
source order, with initial consistency before initial invariants and immediate
done-state re-enumeration. Fifteen completed pinned graph-field cases match at
1/3/4/8 workers; all 26 cases and eight clean TLC stopping controls are retained
in `conformance/probes/tlc-phase-execution/`. Logical prefix counters, speculative
batch emissions and recursive enumeration work remain separate. Independent
validation rejects altered words, closing edges and incomplete property claims.

This remains intermediate: accepting-sink witnesses, exact TLC SCC/lasso choice,
initial error replay and periodic checking are not certified. Ordinary strict
liveness stays refused; no defaults or fixed budgets increase. F-020/F-021/F-022
remain partial/audit-required, F-023 missing and #140 open. Previous complete
studies keep their original outcomes and receive no new corpus verdict credit.

### D-013 historical library increment: pinned final-only SCC and witness selection (removed 2026-10-12)

This section preserves the first library producer and its selected controls.
The later CLI exposure does not retroactively change that receipt.

The bounded `dive_api::tlc_temporal` Rust mode now constructs its own ordered
graph and reproduces TLC's deciding component, greedy postfix and fingerprint-
bucket closure. It retains configured claims separately from derived role names.
At 1/3/4/8 workers, 19 completed pinned controls match their SCC/witness fields;
all 30 controls, including 11 uncredited failures, remain available in
`conformance/probes/tlc-final-check/`. Fresh independent validation accepts the
supported original words and rejects changed Init, Next/closing edges, loop
targets and incomplete claims. A 4,096-graph independent census checks acceptance
and selected path labels.

This is an explicit final-only TLC/fingerprint library mode, not ordinary strict
CLI parity or periodic-schedule support. Exact-store temporal proof is refused:
a fingerprint graph must not silently merge concrete states while claiming exact
identity. Accepting-sink reconstruction, initial error replay, symmetry/VIEW/ALIAS,
periodic hooks, unsupported scopes/effects and fixed resource bounds remain named
limitations. Holds results retain collision qualifications; backend candidates
never carry their own validation certificate. F-019 through F-022 remain partial/
audit-required, F-023 missing and #140 open. Old broad studies retain their original
outcomes; no default or ordinary strict conformance credit changes.

See final-only Rust API guide for examples, resolved schedule,
actual evidence and refusal boundaries. The API admits startup sources before
binding creates a host; effectful ASSUMEs, unused top-level constants, config
replacement candidates and hooks return named refusal with zero used workers.
Standard-module classification does not bypass this admission. Explicit sequential
requests/fallback execution remain refused until their observer path is certified.


**Explicit final/TLC integration update (withdrawn 2026-10-12: the `--lasso tlc` mode, the `dive_api::tlc_temporal` API and the `dive-final-tlc` harness mode were removed with the rest of the TLC-internal liveness emulation):** `dive check --compat=tlc --lncheck final
--lasso tlc` now exposes the independently certified bounded final-only path.
Actual counts/worker/stage metadata and original property identities are retained,
including TLC's stuttering marker. This does not enable periodic checking or lift
exact-store, accepting-sink, recovery, effect or resource refusals. The separate
`dive-final-tlc` harness mode requires a final-schedule golden and fresh independent
replay; ordinary schema-1 results and earlier studies are unchanged. Configuration
alias targets are admitted through actual module contexts before any startup
binding effect. See the user guide.


### D-013 progress: explicit final-mode safety-only routing

A freshly bound model with no implied temporal obligations now routes through
bounded ordinary safety checking in explicit final/TLC mode. This checks real
invariants, initial/action properties, constraints and supported deadlocks;
absence of a temporal obligation is not a fabricated NoOOS/product result.
Finite witnesses require fresh independent in-memory and JSON replay. Reports
name `bounded-safety-only`, preserve actual stopping counts and worker facts,
and state `temporal_certificate: false` and `product_constructed: false`.

The same entry/work ceilings stay active. They bound retained graph data, not
aggregate memory: a graph-state limit of three on `x'=x+1` refuses while the
engine truthfully records the deciding fourth inserted state. It never reports
success or completed capture. Constraint/property combinations whose stopping
order the independent validator has not proven remain explicitly refused before
pool work. No ordinary schedule, liveness-family or broad corpus credit follows.
Original all-refusal studies and the constant `Next == FALSE` binding rejection
are preserved. See the safety-only user contract
and `conformance/probes/tlc-final-safety` for clean paired evidence.

D-013 conditional-admission progress (#168): pure state IF atoms are admitted
through the corrected shared planner and independent final-word replay. This
removes the older duplicate syntax refusal without changing conversion/error
order, resource defaults or ordinary periodic scheduling. All original refusal
and failed-capture histories remain available. Effects, opaque bindings and
unverified errors remain explicit; no whole-family certification is claimed.
See conditional user guide, ADR 0036 and
`conformance/probes/tlc-state-if/`.

Temporal-kind IF remains a named bounded final-mode refusal (#170). Its
shared-guard normalization/numbered-particle repair is now implemented as
diagnostic language evidence, with actual final execution
and independent witnesses still pending. D-013 and temporal families stay partial.

The proven direct temporal-IF subset now runs in explicit final/TLC mode after
shared-object tag repair, exact particle/edge checks and fresh independent
in-memory/JSON witness replay. The unchanged full selected controls retain
upstream 2213/2214 errors and source-prefix 2116/exit-12 cases as named refusals,
without matching-error credit. Compound guards and INSTANCE claim/role identity
are separately checked. Existing arena/work ceilings and whole-arena forwarding
admission remain; no aggregate memory bound or periodic-family claim is added.
See the user guide and
`conformance/probes/tlc-temporal-if-final/`.


D-008 now includes native single finite process procedure ownership (ADR 0044).
No result-changing default is introduced: all owned call/return generation is
matched to the pinned reference. Explicit source `stack` stays unsubstituted;
generated stack operations index the owner. Invalid primary artifacts remain
public rejections; multiple blocks/renaming/fairness and strict #124 witnesses
remain pending, as documented in `docs/pluscal-process-procedures.md`.

A further D-008 candidate is a procedure/parameter named `ProcSet` in a process
algorithm. Four retained C/P primary translations exit 0 but their clean SANY
runs exit 4 because generated ProcSet conflicts with the source name. Native
public admission rejects these in both profiles; generation is diagnostic-only,
with no corrected-output option or naming default adopted. The minimal source
and exact disposition are in the D-008 user log and process procedure `names`
study, not credited as artifact matches.

D-008's later shared-procedure increment (ADR 0045) admits multiple disjoint
finite process blocks with individual owned frames. Procedure definitions and
slots are generated once, with reference constant/procedure/member scheduling.
No mathematical default changes: both profiles preserve reference generation
and reject invalid enclosing artifacts. Scope rewriting, overlapping/unproved
domains, process-declared fairness and strict #124 replay remain explicit
limitations. See `docs/pluscal-multiple-procedures.md`; prior single-process
limitations above describe that historical increment.

The shared-procedure D-008 study also retains two constant-caller local `self`
initialization artifacts: pinned translation exits 0 but SANY exits 4 because
call actions leave `self` unbound. An empty P process similarly produces invalid
zero-exit output. Native public admission rejects these without adopting a
corrected-output default; all source/raw outputs and dispositions stay selected.
See the minimal user log examples and shared procedure acceptance manifest.

**D-008 PlusCal procedure fairness status:** native bounded finite processes can
now generate caller-owned weak/strong fairness for syntactically reachable
procedures, including process/procedure label modifiers and pinned fairness
options. The [fair procedure guide](pluscal-translation.md) describes exact
use and admission. Generation is nonproof; strict runtime-name witness replay,
scoped renaming, unproved multiline fairness domains and sequential procedure
modifiers remain separately refused or pending. Original malformed modifier
controls and primary SANY-invalid artifacts remain uncredited historical evidence.


D-007 native pure safety recovery now uses the deterministic worker pool at the
requested width, with cross-width saved-level continuation and ordered counter-limit
stop evidence (ADR 0038 addendum). Boundary-zero pauses remain actual 1 before the
pool starts. TLC-reset/explicit-retain policies, archive trust/bounds and remaining
runtime/graph/liveness/spill refusals are unchanged. See
`conformance/probes/native-checkpoint-parallel/README.md`; no full F-032 claim.

D-007 native recovery additionally composes with the existing opt-in frontier
and predecessor budgets, independently or together. This removes a native
limitation; it is not a new TLC defect or result-changing default. Saved concrete
frontiers/parents are reconstructed into fresh transient stores in reference
order. Archive/discovery workspace is excluded from both budgets; no total RAM,
Java byte-interop or archive certificate claim. Counter reset/Retain and pure
VIEW/symmetry witnesses retain their existing semantics. See
[the runnable recovery guide](user/storage-recovery.md)
and separate preserved study.

## D-020: fair-algorithm checksum collision (candidate)

The pinned PlusCal translator computes `7c28162a` for every tested `--fair`
algorithm, because its ternary checksum expression hashes only `"fair"` and
omits the normalized AST. Changing `x=0` to `x=9` without changing the translation
leaves `Validator` reporting `NO_DIVERGENCE`. C/P primary bodies still have different
TLA CRCs. No native corrected fair CRC default is adopted. Exact
procedure-free AST serialization retains the reference CRC, including this
weakness. That CRC is not source identity or proof. Unavailable algorithm CRCs
use the disabled-value spelling while retaining the real generated-body CRC;
`--checksums full` and `--checksums tla` select the same best-effort policy. See D-020 in the
[user log](tlc-differences.md), D-008 for separate artifact admission, and
`crates/dive-pluscal/rewrite-acceptance/fair-checksum/` for all six primary/four
source-edit controls.

Bounded final scope evidence (#134) now distinguishes configured names from
local/formal/INSTANCE derived roles; see the scoped final guide.
Exported INSTANCE temporal-formal and opaque/effectful combinations remain named
refusals. Original expanded-action attribution is still a missing native field,
not an approved result-changing default. Ordinary periodic scheduling remains
unsupported; the whole small-model study from the prior IF slice is unchanged.



D-007 native recovery admits pure runtime string/name constructors, preserving
saved encounter order and the typed actual inline fallback under TLC value or
exploration order. Canonical order may use the deterministic pool. Effects,
checker/register reads and independent TLC name-history witness proof remain
explicitly unsupported; no archive certificate or total-memory claim is added.
See `conformance/probes/native-checkpoint-runtime-names/README.md` and
`docs/native-checkpoint.md#pure-strings-and-recovery-encounter-order`.

**Historical checksum-era scope (superseded by issue #241):** D-008 checksum continuation retains strict generated-operator CST comparison,
including an initially missing empty-Else TRUE conjunct now reproduced exactly.
The checksum-only producer did not lift multiline-generation refusal. The later
bounded non-junction sequential generator is documented in `docs/pluscal-translation.md`;
multiline junction/macro/process/procedure layouts and empty-Then generation still
refuse explicitly. All 320 primary controls and original
failures are in `crates/dive-pluscal/checksum-expression-acceptance/`. D-020
remains compatibility reproduction only; no stronger checksum default.

### Expanded temporal identity evidence (#134)

Completed bounded final TLC results now preserve the original name on each
expanded temporal Action separately from original configured claims and derived
role labels. This matches the pinned binder and adds no semantic divergence.
Conjunctive `PROPERTY P` can expose Action names `P;P` while the trace claims `P`
once. The complete18 source-bound selection retains two exported-formal failures
as refusals; ordinary schedules and broad family certification remain pending.
See the identity guide.

Callback-free captured concrete values now have a bounded matching admission
in explicit final mode; this resolves a native limitation, not a new divergence.
Stored representations, context/name authority, fixed recursive work/depth and
deferred/opaque refusals are documented in the guide.
No ordinary scheduling or whole-corpus certification is implied.


**Historical checksum-era scope (superseded by issue #241):** D-008 finite-process Full checksum continuation: declared-fairness records and
source-owned modifier lists have native post-Explode byte/CRC controls in
`crates/dive-pluscal/process-checksum-acceptance/`. Exact-CST/SANY/Validator
admission and finite model/witness stages remain separate. Unproved process
options/calls/name scopes stay Full refusals in both profiles. D-020 remains
reference reproduction only; no stronger checksum default or family certificate.

Pure operator-formal forwarding now has bounded explicit-final TLC admission;
this resolves a native refusal rather than adding a result-changing default.
Known user targets preserve caller scopes and are inspected even when unused;
opaque/native/recursive/higher-order and configured-origin-ambiguous targets
remain refused. Clean accepted INSTANCE operator-formal controls are separate
from older exported temporal-expression failures2213. Full periodic/corpus/family
parity is unclaimed; see the operator guide.

## D-021: PlusCal option context is absent from checksum headers (candidate)

A clean pinned `pcal.trans -wf`/`-sf` or automatic-label translation can give
`PCAL_DIVERGENCE_EXISTS` in a fresh unconfigured Validator, but `NO_DIVERGENCE`
with the same settings. Declared-fairness `-nof` and fair-header cases retain
separate measured outcomes. Source `PlusCal options (...)` comments do carry
context into the reference Validator; the source context continuation admits only proved fairness/label settings and
refuses unknown/malformed/conflicting contexts before generation/CRC instead of
silently ignoring their semantics.

No stronger checksum/default policy is adopted. Explicit typed/CLI options have
proved bounded process AST serialization; replacement reports record them.
D-020's fair-only CRC weakness remains. See [D-021 user evidence](tlc-differences.md#d-021-pluscal-checksums-need-the-generation-options),
[option use](pluscal-translation.md), and all clean configured,
unconfigured and original ignored-option native captures in
`crates/dive-pluscal/process-option-checksum-acceptance/validator-context/`.

**Historical checksum-era scope (superseded by issue #241):** D-008 process checksum options update: supported explicit fairness and inserted
label settings now have stage-separated raw/full controls; unproved procedure/macro ASTs,
scoped renaming and unproved source-option declarations remain named Full refusals.
F-034/F-035 are still partial; CRC derivation, artifact admission and finite
model/witness checks do not certify the whole translator or liveness.

D-021 native masking repair: original bounded source declarations are checked
before hiding previous translation output. Full and body-only high-level
rewriting refuse deciding declarations overlapping old output, including
modified-block grants. Proved declarations outside old output are resolved by
the bounded source-context continuation. The retained
missing-fairness reproduction and current source-span regression are distinct
from reference CRC/Validator limitations. See the user log and issue #182.

D-009 implementation boundary (#619): the core now applies its existing
comparison-shape proof to compound set normalization in both profiles. Unproved
nested comparisons return unsupported rather than default success; exact
checked sorting remains pending. Size and earlier-field short circuits can
cause conservative refusals even where TLC succeeds. This preserves C2,
without adding an approved divergence. Pinned consumed controls are in
`crates/dive-api/tests/fixtures/core-normalization/`.

D-009 implementation boundary (#188): pure VIEW now deep-normalizes every
concrete variable before projection. The pinned primary exits255/EC1000 for
an ignored reverse-ordered tuple/record set; dive explicitly refuses the
unproved normalization/error-class case instead of a four-state violation
with unprintable values. This is an honest implementation refusal, not a new
result-changing default. See `conformance/probes/view-concrete-normalization/`.

The subsequent bounded native operator actual slice
accepts Len/Head/Cardinality with separately proved constant/state arguments and
stored-input admission. It changes no result default or schedule. Other native,
configured/opaque/effectful and unsupported state-storage/error boundaries retain
named refusals; all20 clean probe outcomes remain accounted for separately.

D-021 source parsing study: pinned unknown/conflicting declarations can print
`Unrecoverable error`, exit 0, and write a partially configured translation.
Both primary syntax studies are retained under
`crates/dive-pluscal/source-option-semantics-acceptance/prestudy/` before native
implementation. Unknown/malformed/partial-error contexts remain named refusals;
no silent corrected default or unsupported-success credit is adopted.

## Stored successor admission (existing final-mode limitation)

The bounded final TLC path uses explicit stored Enum/Raw set elements and stored
function entries before fingerprints/comparison, including normalized Raw sets.
This is a native representation admission change, not a changed TLC semantic
default. Cached provider/deferred sets remain refused. Existing8m/depth256
Session bounds and separate50k/128 context bounds are unchanged. Pinned
`LiveCheck.addNextState`/`SetOfStates` concrete-value behavior is retained; see
stored-state guide and
paired source/evidence.
Ordinary schedules and whole-family parity remain partial.

Bounded final native forwarding additionally admits `Append` with exactly two
constant/state expression operands. Tail/SubSeq runtime-name admission remains
refused, not a default change; see `docs/native-sequence-operators.md` and the
complete source-bound controls. No new D-ID or family certification applies.

## Bounded partial temporal SCC diagnostics (#185)

Native ordered source commits now have a separate bounded partial-check API.
It skips unfinished records, retains original root/EA/OOS/PEM order and candidate
identities, and charges projection/SCC/witness work against the existing shared
graph quota. Successful partial checks never mean temporal `Holds`; ordinary
strict checking remains refused until real clock/quiescence/error/stop-count
contracts are implemented. The complete32 explicit-prefix projections and8
repeated forced original checks are diagnostics, not ordinary schedule runs.
See the user/API guide and
complete controls.
No new result-changing default or family certification is claimed.

### D-008 macro checksum stage qualification

Bounded nonrecursive macro Full serialization retains expanded reference AST
bytes separately from module admission. The original 240-row primary selection
has 28 translated/SANY-invalid artifacts; none earns artifact or proof credit.
Embedded ASCII-star decoration is now selected without source mutation, while
two C/P arbitrary trailing-prose native syntax
disagreements remain archived, with exact parser-consumed embedded end ownership
now matching the paired controls. Full procedural/scoped layout and multiline/junction actuals
remain explicit refusals. See [macro checksum scope](pluscal-translation.md).
D-020 fair-header-only CRC weakness remains unchanged in both profiles.


### D-008 embedded marker ownership repair

A minimal comment containing `--fair algorithm A` (assigning `x := 1`) and a
complete `--algorithm B` (assigning `x := 2`) on a later line exposed a native
selector defect: the pinned translator emitted `x' = 1`, while source5 emitted
`x' = 2` and admitted the module. Exact selector bytes in shipped main `fe35c73f5`
match the original base; the source5 runtime evidence is not retagged as a main
runtime. Original 16-case controls retain four raw and eight public wrong-answer
rows. The repair uses pinned line order, preferring unfair only when both markers
share the same line, in both profiles. Expanded split/tab/space and malformed
controls preserve real reference rejection boundaries. See the
macro checksum study.
Artifact admission and CRC equality still never establish model correctness.

D-008 bounded DEFINE progress: [DEFINE helpers](pluscal-translation.md) can be
serialized and emitted with reference declaration ordering. Raw AST/CRC equality
is separate from enclosing-module SANY/native admission and finite-model
checking. Invalid primary artifacts stay uncredited; recursive, symbolic,
action/temporal and unproved scope shapes remain named refusals. Neither profile
inlines helpers or silently repairs the reference output.

## Supplied pure periodic expressions (bounded diagnostic limitation)

ADR0054 adds a pure supplied-expression API at native dispatch pauses. Ordinary configured `_PERIODIC` binding and checkpoints stay refused. TRUE never means Holds; false/evaluation stops preserve original errors and no EOF credit. This changes no default/TLC semantic option and earns no family certification. See the guide and complete59 controls.

D-008 bounded LOCAL/function DEFINE progress: [the executable guide](pluscal-translation.md)
preserves local export visibility, pre-state helper lookup and function domains.
Domains and bodies share the action/temporal/cycle guard. Exact raw CRC equality
is distinct from public enclosing-module admission and model proof; invalid
reference outputs remain uncredited. Both profiles keep these same semantics.
Configured periodic diagnostic scope (#197): the pure snapshot factory is additive; ordinary `_PERIODIC` checking remains refused. Source/startup/effect and Java-exception restrictions are explicit limitations, not new result-changing defaults. See the current user contract.
D-009 trace transport boundary (#190): trace format version 1 retains the
known mixed-set shape failures. The opt-in stored-representation version 2
was withdrawn on 2026-10-12.
trusted-storage tuple bit loss (#195) is repaired by explicitly versioned structural storage format 2; older ambiguous archives refuse.


Producer request limitation (#201): the bounded Rust diagnostic stops actual new expansion claims and joins admitted work, but current-wave outputs remain uncommitted until the existing ordered source path. These receipts do not certify ordinary Java queue suspension, schedule/count parity or a model verdict. Checkpoint and ordinary CLI refusals stay in place; no new default or family credit.

### Actual committed request-prefix limitation (#204)

The Rust request diagnostic publishes only an actually returned contiguous source prefix before its periodic check, using the shared safety/output/count path and retaining later buffers. Graph/source publication can precede physical frontier append; deciding callbacks preserve that boundary. Complete24 actual pinned method observations include returned-but-unwritten Next output, later graph writes,2179 worker errors,2116 candidates,2104 hook stops and EOF. Hook exceptions exit2 without probe cleanup; early nonexception returns can leave workers alive. These measured boundaries earn no ordinary native scheduling/count/verdict credit. The original8192-binding candidate retains its independent-validator work refusal. No new semantic default or D-ID applies; ordinary scheduling/checkpoint/model proof remain unfinished.
D-007 storage increment (ADR 0063): additive `dive_store::seen::DiskSeen`
provides actual fallible disk fingerprint/exact membership with bounded
workspaces and explicit owned cleanup. ADR0063 qualified the standalone library only. ADR0068 now also admits
explicit INIT/NEXT safety through the ordinary disk route described below;
parallel read views and a total seen-memory budget remain pending. Neither
increment certifies the full storage family. See [the library guide](user/disk-seen-library.md)
and [the current CLI/API route](user/disk-seen-safety.md).

D-014 also retains the controlled zero-duration NaN updater/controller observation
and a failed native diagnostic resource experiment in [the known-issues log](internal/tlc-differences-notes.md#zero-duration-ratio-edge-case-controlled-component-evidence).
A finite-ratio improvement remains under consideration; no ratio default changes.


**Historical checksum-era scope (superseded by issue #241):** D-008 disjoint sequential procedure Full checksum continuation (ADR 0069)
represents target/current frame owners separately from the last declaration's
shared main-call vector. The original 64 C/P rows retain 62 clean reference
translations and two grammar errors; two corrected declarations and 32 declared
ownership/call-graph/option controls remain distinct. Named unproved call-graph,
process/scoped and modifier boundaries emit no replacement or CRC. Both profiles
retain the pinned header behavior, unchanged global quotas and D-020 weakness.
Invalid `-fair` commands are command-stage uncredited controls, not language
rejection or exit-equivalence credit. Artifact and strict saved-frame replay
remain separately qualified. See [the runnable guide](pluscal-translation.md).
## Supplied pure periodic expressions (bounded diagnostic limitation)

ADR0054 adds a pure supplied-expression API at native dispatch pauses. Ordinary configured `_PERIODIC` binding and checkpoints stay refused. TRUE never means Holds; false/evaluation stops preserve original errors and no EOF credit. This changes no default/TLC semantic option and earns no family certification. See the guide and complete59 controls.

Configured periodic diagnostic scope (#197): the pure snapshot factory is additive; ordinary `_PERIODIC` checking remains refused. Source/startup/effect and Java-exception restrictions are explicit limitations, not new result-changing defaults. See the current user contract.

Producer request limitation (#201): the bounded Rust diagnostic stops actual new expansion claims and joins admitted work, but current-wave outputs remain uncommitted until the existing ordered source path. These receipts do not certify ordinary Java queue suspension, schedule/count parity or a model verdict. Checkpoint and ordinary CLI refusals stay in place; no new default or family credit.

### Actual committed request-prefix limitation (#204)

The Rust request diagnostic publishes only an actually returned contiguous source prefix before its periodic check, using the shared safety/output/count path and retaining later buffers. Graph/source publication can precede physical frontier append; deciding callbacks preserve that boundary. Complete24 actual pinned method observations include returned-but-unwritten Next output, later graph writes,2179 worker errors,2116 candidates,2104 hook stops and EOF. Hook exceptions exit2 without probe cleanup; early nonexception returns can leave workers alive. These measured boundaries earn no ordinary native scheduling/count/verdict credit. The original8192-binding candidate retains its independent-validator work refusal. No new semantic default or D-ID applies; ordinary scheduling/checkpoint/model proof remain unfinished.

D-007 ordinary disk-seen increment (ADR0068): `--seen-disk-entries N` now admits
bounded inline safety membership for full fingerprint/exact keys. The resident
reference remains default in both profiles. Typed limits/cleanup and actual
inline workers are explicit; graphs, recovery and parallel read views remain
unproved. This is result-preserving completed behavior with explicit limits,
not a new semantic default or total-memory promise. See the
[user and Rust guide](user/disk-seen-safety.md).


D-007 storage implementation note (#217, ADR0072): the existing opt-in inline
INIT/NEXT disk engine now has a positioned fallible invariant-error replay path.
Clean ReplayNew reports 2 generated/4 distinct/2 queued while the generated
counter remains frozen. First query/insertion/bound/cleanup failures retain the
original error and ordered prefix and refuse completion. This adds no new
result-changing default, disk parallel/capture/recovery support or family credit.
Original guarded and incorrect-count epochs remain separately linked in
the replay study.

ADR0072's D-007 disk continuation retains an explicit actual-Print/PrintT
error-reconstruction refusal. Clean `ReplayPrint` has three output events,
pre-review native one; equal counts do not grant class/output or certificate
credit. Pure key/count replay, original errors and positioned failure evidence
remain separately qualified. This adds no result-changing default.


**Historical checksum-era scope (superseded by issue #241):** D-008 acyclic sequential procedure Full checksum continuation (ADR0073) separates
actual body edges from the reference LAST-header main-call alias. The clean
130-row C/P selection retains the original98 and adds32 acyclic shapes;
original-header/CRC, exploded frames, public artifact and replay evidence remain
separate. Real recursive/process/scoped graphs and other unproved checksum
shapes remain named refusals with no Full replacement. Shared quotas and
D-020 fair-header weakness are unchanged. See
[the executable guide](pluscal-translation.md); F-034/F-035 remain
partial and strict saved-frame replay stays qualified under #124.


## Historical D-008 recursive sequential procedure checksum continuation

The retired bounded Full editor serialized source-finite self/mutual call
vectors without unrolling execution. Pinned ordinary/tail ownership and LAST
header alias remain distinct in both profiles; quotas and D-020 CRC weakness do
not change. The 162-case selection keeps all 130 predecessors and two new
primary-generated/SANY-invalid zero-parameter self-tail artifacts uncredited.
Process/scoped checksum and strict #124 saved-frame replay remain qualified;
CRC equality is neither artifact admission nor a model proof. See
[the executable guide](pluscal-translation.md).

D-007 role continuation (#221, ADR0075): opt-in disk checking binds PROPERTY and
SPECIFICATION roles through the shared binder and gives the resident route's
results. Temporal checking with disk keys remains unsupported; requested
widths still disclose actual inline execution.
[Executable CLI/Rust guide](user/disk-seen-safety.md).

**Historical checksum-era scope (superseded by issue #241):** D-008's process-owned procedure Full-checksum continuation (#225/ADR0079)
separates original stored header ownership from process-indexed runtime slots.
One unfair finite process/one disjoint labeled procedure has bounded native
serialization; general process/fairness/scoped checksum contexts remain named
refusals. The clean C/P With binder `a` shadowing procedure parameter `a`
generates SANY-invalid duplicate operators; no successful artifact or CRC is
credited from those invalid references. Strict #124 frame replay is unchanged.
See [the current PlusCal contract](pluscal-translation.md).

## D-023: Truthful default numeric-exit accounting

**Current CLI status (ADR 0097):** ordinary `dive check` now uses TLC physical
statuses while retaining its native evaluator defaults. `--exit-codes native`
and historical `CheckReport::exit_code()` keep the earlier native contract.
The following captures describe the measurement correction before this new
explicit runtime default decision. New agreement requires actual matching
exits and every existing count/property/class/witness obligation; no corpus
projection below is new measured credit.


The original correction recorded the then-stable native exit contract documented
in D-008; it changed conformance accounting while preserving CLI/API behavior.
That historical default used physical exit 10 for property violations and 1
for rejected input. It now requires `--exit-codes native`; ordinary checking
uses TLC's deciding status in both semantic profiles. Numeric equality
is required for Agree in both profiles; documented unequal codes are explicit
ExpectedDivergence only on the exact registered model paths.

The measured exit-only correction covers these 14 previously false Agree rows:

| Model paths under `specifications/` | Pinned TLC → native default |
| --- | --- |
| `CheckpointCoordination/MCCheckpointCoordinationFailure.cfg` | 12 → 10 |
| `DieHard/DieHard.cfg`, `DieHard/MCDieHarder.cfg`, `DieHard/MCDieHardest.cfg` | 12 → 10 |
| `N-Queens/Queens.toolbox/FourQueens/MC.cfg` | 12 → 10 |
| `SlidingPuzzles/SlidingPuzzles.cfg`, `SlidingPuzzles/SlidingPuzzles_anim.cfg` | 12 → 10 |
| `spanning/MC_spanning.cfg`, `tower_of_hanoi/Hanoi_anim.cfg` | 12 → 10 |
| `P5TLCGetSet/P5TLCGetSet.cfg`, `P8ParallelDet/P8ParallelDet.cfg`, `P9Random/P9Random.cfg` | 12 → 10 |
| `M1Syntax/M1Syntax.cfg`, `M2Undefined/M2Undefined.cfg` | 150 → 1 |

The historical two D-010 safety entries also required 12 → 10; their ordinary
CLI statuses now match12 in direct controls, while their unchanged count
exceptions remain. P1Overflow
requires 255 → 0 (D-004), and P2Choose_str requires 12 → 0 (D-006), alongside
only their previous allowed fields. No wildcard registers future models.
The optional typed pair in `conformance/expected-divergences.toml` requires the
exact two integer codes and expected native verdict. Null, signals, unrelated
codes, booleans, floats and out-of-range values never match. Class, property,
count, depth and witness differences remain failures unless already explicitly
allowed; failed or unconfirmed independent trace validation is never excused.

Historical default90/4/60 is qualified as an exit-only estimate of 76 Agree /
18 ExpectedDivergence / 60 Unsupported, not a fresh conformance certificate or
an approved lower floor. Original reports and floors remain visible; full
remeasurement and review are pending. See [ADR 0096](decisions/0096-truthful-default-numeric-exit-conformance.md)
and the current measurements in [the scoreboard](scoreboard.md#corpus-scoreboard).

D-008 original PlusCal AST artifact continuation: explicit `translate --ast` and
public original-AST APIs expose bounded earlier-stage bytes as data in both
profiles. `artifact_available` does not mean a generated enclosing module was
accepted, no header CRC is claimed at that stage, and no file is written. Actual
`-writeAST` remains a named filesystem refusal; its retained successful primary
writes return null from translation and exit255. Procedure-free `-debug` header CRCs match
the retained primary while preserving TLA body bytes. Modern original procedure/
macro and compound ownership now have genuine pre-generation controls. Generated
debug labeled compound procedure-free headers retain exact CRC/body controls.
The historical flat procedural header CRC captures describe retired alias
emulation; current direct exact procedure CRCs are unavailable. Broader flags and
historical later-stage fields remain unfinished. SANY semantic/linting success with warnings
is separate from original checksum validation. This adds no semantic
default or completed flag/corpus milestone. See [the guide](pluscal-translation.md).


D-008 PlusCal checksum/API continuation: schema2 translation reports contain real
artifact/replacement acceptance, whole-module analysis and requested/effective
settings without proof-only fields or duplicate option-context dumps. The one
best-effort checksum policy retains exact procedure-free CRCs and the real TLA
body CRC; unavailable algorithm CRCs use `chksum(pcal) \in STRING`, including in
compatibility mode. This is an explicit header difference, not byte equality to
an unlike unmodified primary translation. A predeclared primary input with that
value disabled preserves it during actual retranslation; original primary facts
remain separate. Literal clause omission disables body-change warning detection
and is not emitted. Unknown CRCs never gate generation/rewrite/debug or claim a
model result. Default native modified-body protection keeps `--replace-modified` as the
explicit counterpart; the TLC profile resolves ordinary pinned pcal's Noop
overwrite behavior automatically. Algorithm changes
alone regenerate without a grant. `--checksums full` and `--checksums tla`
select the one policy; direct exact procedure CRCs remain unsupported. Full flags/filesystem/
backends/149 and ordinary model-checking milestones remain open. See the current
[PlusCal guide](pluscal-translation.md) and [ADR0084](decisions/0084-pluscal-translation.md).

Current PlusCal overwrite policy: the default API/CLI protects modified or
unverified existing bodies, with `--replace-modified` as its explicit overwrite
counterpart. `--compat=tlc` resolves that protection to ordinary primary Noop
overwrite automatically. Pure low-level `rewrite_document` retains its caller's
explicit policy. `requested_editing` records input settings, `editing` records
effective settings, and old body CRC/match data remains observable. Marker,
source-option, generation, module-analysis and quota refusals are unchanged.
The fresh exact modified-body primary control supports its own complete output
comparison; missing/disabled header variants do not inherit header byte-identity
credit from that control.

The historical checksum-era scope notes above preserve earlier primary facts and
retired admission boundaries. They do not describe current translation support:
checksum availability no longer gates generation, rewriting or debug, and exact
procedure-header alias serialization has been removed. Procedure-free exact CRC
and original-AST operations remain real features. See the current
[PlusCal contract](pluscal-translation.md); historical input gaps and model-parity
obligations remain open.

## D-024: Pinned local Bits exhaustive checker scope

Historical guard; stable ID/link retained, not reused or converted to an
ExpectedDivergence entry.

Three retained directTLC4 Hanoi runs report243distinct/907generated/depth33;
historical native4 and the primary/golden1 report233/768/depth32, with the same
NotSolved/2110/physical12 and valid32state native words. All raw observations and
negative comparisons remain historical and are not regraded. The former local-
class one-worker restriction fenced that stopping-prefix discrepancy. The
existing comparator uses the one-worker reference for native implementations
at every width; only TLC oracle self-checks have multiworker leniency.

The proposed revised checker follows the maintained native contract: every
supported native width compares to the pinned one-worker reference. Required
verdict/property/class/physicalexit, counts/depth and independent validation of
the actual concrete native word remain unchanged. This removes only the local
class width guard; exact class admission and checkpoint class-source identity
stay binding. General store/effect/capture, simulation and DFID scopes retain
existing restrictions. No comparator, golden, ExpectedDivergence, queue-order or
timing exemption changes.

Acceptance requires latest-parent original-MC1 qualification, a separate
complete-search primary/native1 diagnostic, supported native4 pinned-reference
and independently validated actual-word controls, fresh review/fullgate/all4/CI.
Issue #272 remains open; this source proposal is not runtime acceptance.


D-013 query-language continuation: evaluator ENABLED uses canonical-name partial
successors for root and hidden INSTANCE variables in both profiles, retaining
actual lazy branch cutoffs. This is TLC language behavior, not a new divergence.
Independent INSTANCE query/word and general callable/temporal integration remain
unfinished. D-022 composition still uses root-only intermediates; assigned hidden
query names refuse explicitly rather than being projected away. See
[query execution and boundaries](user/temporal.md#instance-query-namespace-controls)
and ADR 0099.

## D-026: Run budgets stop a run with a structured result

ADR 0107. `dive check --time-limit DURATION|none` and `--max-memory
BYTES|auto|none` bound a whole check. Neither profile has a default time limit, as TLC has none
(its `-Dtlc2.TLC.stopAfter` is a developer property); both profiles default to
half of physical memory. A symbolic strategy takes half of the control
group's limit where that is lower. An exhausted budget reports
`verdict: "stopped"`, a `stopped` block and exit status 5 in both exit
conventions; it never reports a verdict about the model. TLC's counterpart of
an exhausted memory budget is `SYSTEM_OUT_OF_MEMORY` (1001–1003, exit 1 or
255), which carries no structured result. The memory ceiling is a
host-resource exception to `--compat=tlc`, like the host-access grants of
D-017: it applies in compat mode too (owner, 2026-10-20). Its TLC counterpart
is `-Xmx`, which `dive tlc` accepts (`-Xmx8g`, or `--max-memory SIZE|auto|none`),
so an explicit ceiling does not label the profile. An explicit `--time-limit`
under `--compat=tlc` labels it `tlc+overrides`, since TLC has no time limit. Count limits are unchanged by this
entry. D-025 is reserved for PR #334's proposal, which this policy supersedes.

Finite `dive simulate` and `dive dfid` accept the same time/memory settings.
Their reports use `result: "stopped"`, actual mode phase and prefix progress,
with exit 5. These clocks begin after model loading. Execution, retained-state
serialization checkpoints and fresh independent finite-word replay share the
same owner; exhausted runs skip unprocessed retained traces. Initial loading
and individual value encoding/decoding remain uninterruptible. One watchdog
samples resources again before publication. See the mode user guides and
`crates/dive-api/tests/mode_budgets.rs`.

The opt-in discovery budgets `--max-states N|none` and `--max-depth N|none`
extend this stopped outcome to state identities and BFS depth. Both default
to `none`, their TLC-equivalent setting. An explicit finite setting under
`--compat=tlc` labels the profile `tlc+overrides`. TLC's simulation `-depth`
does not provide this exhaustive-search setting. A first over-budget new
identity stops before admission, with resource `states` or `depth`; no fixed
liveness analysis count changes. With temporal properties a ceiling stops
graph capture (phase `graph-capture`, `capture_completed: false`) without a
verdict; violations already proven at a completed level are kept (ADR 0158).
See `docs/user/checking.md` for exact-bound, parallel-publication and recovery
semantics.


### Symmetry with liveness

D-005 disables symmetry reduction for the entire supported temporal run by
default in both profiles, after actual property-role binding. Safety-only
roles retain existing symmetry behavior. `refuse` remains explicit, and `tlc`
is the TLC-equivalent requested setting but its quotient temporal
implementation refuses. Under `--compat=tlc` the unreduced default is a
nominal compat gap (ADR 0153) and reports profile `tlc`; an explicit `refuse`
or `tlc` reports `tlc+overrides`.

The single default-profile P4 registry entry binds all three exact counts
(distinct/generated/depth: reduced TLC 1/2/1, full reference 2/3/2) and requires
the strict native reader's actual bound whole-run unreduced mode. Missing,
neighboring or reversed facts and any other observable difference are not
excused. It is an expected divergence, never `agree`, and cannot apply to TLC,
override or oracle/adapter profiles. Two TLC-profile compat-gap entries bind
the same kind of exact tuple and apply only under the TLC profile: P4 (1/2/1
reduced, 2/3/2 unreduced) and MCKVsnap (32293/63082/13 reduced,
189664/365596/13 unreduced). D-022 generated-count pairs are unchanged.
The no-SYMMETRY [primary references](conformance-corpora.md#liveness-quotient-primary-controls)
are separate from established populations. VIEW remains refused; its order-sensitive
primary result and fairness reconstruction gap are tracked in #428.

## Native debugger execution boundaries

`dive debug` and `debug::Session` opt into real one-worker Core safety observation
in both profiles. `CheckRequest.debugger = None` is the default and TLC's
debugging-off setting. This native DAP route changes no model semantics and adds
no result-changing default or new D-ID. TLC `-debugger` remains unsupported.
Unsupported temporal, checkpoint, remote and inspection combinations refuse;
termination of incomplete checking cannot report success. The ordinary report
and independent word validator keep their authority. See the
[debugging guide](user/debugging.md) and
[ADR 0152](decisions/0152-compiled-source-maps-and-native-debugging.md).

## D-029: Predicate-witness counts

The owner approved evaluating recursive Boolean action predicates as predicates,
without expanding every logical witness into an identical successor (ADR 0153,
2026-11-06; #813). Admission requires a complete compiled plan without effects
or unknown call targets, conservatively covering indirect compiled calls.
Effectful or unproved plans refuse by name instead of changing register, random
or output behavior. Counts are actual emissions, including Init. A recursive
operator that assigns no variable is also tested once; one that can assign
generates TLC's successors (#2534).

The two count controls preserve verdict, distinct states, depth, violated
property, error class, physical exit and independent word validation.

The exact default-profile registrations allow only generated counts:

| Model | TLC generated | Core generated | Distinct | Depth |
|---|---:|---:|---:|---:|
| `predicate-witness-counts/specifications/ActionCount/ActionCount.cfg` | 3 | 2 | 1 | 1 |
| `examples/specifications/byzpaxos/VoteProof.cfg` | 318877 | 27727 | 6962 | 14 |

Both succeed with an empty queue, no violated property or counterexample and
exit 0. These entries use exact `generated_count_pair` values and no field
wildcards; unrelated count or result changes remain disagreements. The opposite
invariant control fails initially and its actual word validates independently;
a forged property claim and an invalid successor are rejected. A false recursive
predicate also produces the pinned deadlock (1 generated, 1 distinct, depth 1,
exit 11), with an independently validated deadlock word.

The pinned `specifications/ActionCount/OrError.cfg` separately proves the Boolean
short-circuit case: a recursive predicate is true before a later `1 \div 0`
alternative. Core succeeds (2193, exit 0); TLC's action generator demands the
unnecessary alternative and reports `TLC_MODULE_DIVISION_BY_ZERO` (2179, exit
255), with an error prefix. Both have 1 distinct / 2 generated / depth 1 and an
empty queue. Its exact model/default registration declares only verdict,
class, error-prefix presence and exit pair 255→0. It does not authorize count,
property or independent word-validation differences.

This entry lets Core skip an undefined arm only inside a recursive Boolean
predicate that assigns no variable and that an earlier arm or witness has
decided, as at `n = 0` in the guard `f[n \in Nat] == n = 0 \/ f[n - 1]`, so the
arm cannot change the answer. An undefined arm that could give another
successor stops the run with its error or is refused.

Core keeps Boolean evaluation under nominal `--compat=tlc`; strict comparison
reports these count and short-circuit differences as findings, without registry
credit. Calls, including argument evaluation, poll run control and refuse beyond
64 active calls before unbounded recursion exhausts the host stack. The pinned
RegisterWitness regression, which TLC violates after three generated/distinct
states, refuses in Core because of its compiled effects. No lexical-capture,
prime, escape or nested-recursion guard is removed.
See [the user explanation](tlc-differences.md#d-029-predicate-witness-counts).

## D-047: Forced Boolean formals

When an operator's argument is a prime-free expression, TLC binds the formal
to a lazy value. If an earlier conjunct has already evaluated the formal, a
later use of it as an action conjunct reads the cached Boolean. Otherwise TLC
expands the argument as an action, so a disjunction emits one successor per
true disjunct. Which of the two happens depends on demand order.
Core and symbolic search expand the argument in action position, independent of what an earlier
conjunct evaluated (#1166). Reproducing TLC would mean tracking at run time
whether each thunk was forced earlier in the same expansion, and keeping that
consistent with Core's guard memoization; that is demand-order emulation, which
the standing direction rules out.

Only the generated count changes. Verdict, distinct states, depth, queue,
property, error class, exit and independent trace validation are unchanged:

| Model | TLC generated | dive generated | Distinct | Depth |
|---|---:|---:|---:|---:|
| `forced-boolean-formal/specifications/ForcedFormal/ForcedFormal.cfg` | 2 | 3 | 1 | 1 |
| `forced-boolean-formal/specifications/ForcedFormal/UnforcedFormal.cfg` | 3 | 3 | 1 | 1 |
| `K4/action-guard-forced` (symbolic) | 2 | 3 | 1 | 1 |

`UnforcedFormal` drops the forcing conjunct and agrees exactly. Both profiles
behave the same; the `ForcedFormal` count pair is registered for the default
profile and as a nominal compat gap. If a later disjunct of a forced formal
raises an evaluation error, TLC succeeds with the cached value while Core's
expansion reaches the error; independent validation does not reproduce that
error, so Core refuses by name instead of reporting it.
See [the user explanation](tlc-differences.md#d-047-forced-boolean-formals).

## D-048: Temporal formulas TLC refuses at start-up

TLC converts each fairness conjunct and temporal property to its own liveness
form before it evaluates an ASSUME or computes a state. Two shapes with a
plain TLA+ meaning stop it there (`temporal-startup-shapes` corpus, pinned
oracle, exit 255 in every case):

| Shape | TLC | Corpus models |
|---|---|---|
| `F <=> G` with a temporal `F` or `G` (the other side may be a state predicate) | 2213 `TLC_LIVE_CANNOT_HANDLE_FORMULA`: the conversion has no case for `<=>` | `IffTemporalHolds`, `IffTemporalFails`, `IffStateLeftHolds`, `IffStateRightFails` |
| `<><<A>>_v` | 2214 `TLC_LIVE_WRONG_FORMULA_FORMAT`: an action is accepted only as `[]<>A` or `<>[]A` | `EventuallyActionHolds`, `EventuallyActionFails` |

TLC checks the neighboring shapes, and dive agrees with it on each in both
profiles: `=>` and `~` with temporal operands in any position, `[][A]_v`,
`[]<><<A>>_v` and `<>[][A]_v`. SANY rejects `<>A` and `[]A` on a bare action,
`[]<<A>>_v`, `<>[A]_v` and an action on either side of `~>`, and so does dive.
When both refused shapes are configured, TLC reports 2213 whatever the order
(`ActionThenEquivalence`), and both errors come before a false ASSUME
(`FalseAssume`) and before a `Next` that fails on the first state.

The default profile checks both shapes. `F <=> G` is lowered to
`(F /\ G) \/ (~F /\ ~G)` from the same nodes as the `=>` and `~` forms that
agree with TLC. An action atom is evaluated on each transition of the behavior
graph, including the closing transition of a lasso and never on a stuttering
step for `<<A>>_v`, by the product that already checks `[]<><<A>>_v` and
fairness (`crates/dive-liveness/src/product/semantics_tests.rs` compares it
with direct word truth). Each violation carries an independently validated
counterexample. Six default-profile entries in
`conformance/expected-divergences.toml` (`d048-*`) cover nine models: the six above,
`ActionThenEquivalence`, and the two `FalseAssume` models, where dive accepts
the formula and so reports the false ASSUME (2104, exit 10). TLC also stops
with 2214 on `~(\A i \in {} : []TRUE)` (`TfpNotEmptyForall` in the
`temporal-finite-prefix` corpus, entry `d048-negated-empty-forall`). That
property is `FALSE`, so dive stops at the first state with a validated
one-state bad prefix (2116, exit 12), as TLC does for `\E i \in {} : []TRUE`.

Under `--compat=tlc`, Core reports TLC's error class, code, message and exit
255 before any ASSUME and before the SYMMETRY refusal, at every worker count;
all 28 corpus models agree at 1 and 4 workers. `TfpNotEmptyForall` is a
registered compat gap: dive checks it as in the default profile. So is an atom
that TLC takes for a constant because only an operator argument reads a
variable, as `Sum2(LAMBDA a : a * x, {1, 5}) = 6` or `Ap(Op, 2) = 3` with a
configured `Op`: TLC evaluates it at start-up without a state and exits 151 or
255 (`crates/dive-api/tests/operator_arguments_everywhere.rs`). Conversion stops at the first
temporal-level `<=>`, so a later formula dive cannot plan does not hide it.
Under a bounded `\E` the 2213 location is the outermost enclosing `\E`, as
TLC names it. Temporal `CASE` and action-guarded temporal `IF` are refused by
name in both profiles, as before.
See [the user explanation](tlc-differences.md#d-048-temporal-formulas-tlc-refuses-at-start-up).

## D-049: Inductive-safety proofs

TLC answers a safety question only by enumerating every reachable state; a
success means the queue emptied, and the report gives the distinct and
generated counts and the depth. Core does the same. Neither has a verdict for
"proved without enumeration".

The symbolic strategies add one. `--prove-inductive` tries the conjunction of
the configured invariants, `--verify-predicate` a supplied predicate,
`--property-proof NAME` the named invariant or a closed predicate it computes,
`--strategy finite-induction` a certificate, and
`--strategy symbolic-path --k-induction K` a K-step induction. In a one-step
proof, the candidate includes every initial state, is preserved by each
admitted action and implies the requested safety obligations. A named
property proof covers the selected invariant. A path proof checks both its
bounded base and the K-step induction obligation. The resulting row reports
`proof: "inductive-safety"` (a path row reports `verdict: "inductive-safety"`
and `model_proved: true`), exit 0, and no `distinct`, `generated` or `depth`.
The claim covers the configured constants only.

An undischarged obligation is `proof: "inconclusive"` with
`failed_obligation`, exit 2: the state that breaks it may be unreachable, so
it is never reported as a violation. A reachable violation comes only from a
search and is validated independently like every counterexample. Transferred
predicates and signed obligations are rechecked or authenticated under the
local proof key before they count; an unauthenticated artifact is checked in
full.

An explicit proof request selects this verdict. `DIVE_COMPAT=tlc`
does not change it, because TLC has no counterpart; finite induction refuses
that profile and runs in the default profile only.
See [the user explanation](tlc-differences.md#d-049-inductive-safety-proofs)
and the [symbolic checking guide](user/symbolic.md#prove-safety-by-induction).

## D-050: One value per LET-bound draw

TLC evaluates a `LET` that `Init` or an action binds around the expression
using it at every use of the name. With `LET s == RandomElement({1, 2}) IN
x' = s + s` it draws twice and can assign 3 (corpus `let-random-reuse`,
#1479; fixture `RndLetRedraw` shows the same in `Init`). A `LET` inside the
expression is drawn once. An operator argument keeps its value within one
conjunct, but is drawn again under a bound variable and after a conjunct with
several successors.

Core's default profile evaluates the binding once per evaluation of the `LET`,
as TLA+ defines it. Two readings share that value when both are in one
conjunct and read the kept value itself. Every other second reading is refused
by name: one in another conjunct, in `ENABLED`, in the value of another `LET`
name that has its own conjunct, or in a recursive operator. A declaration that
an `INSTANCE` substitutes is such a name; where its draw reads no variable, its
primed readings share the value too. A name that draws
is one test where it stands as a conjunct, so a `\/` in its value generates a
state once, where TLC generates one for each true disjunct. A `LET` can also
name an action that draws, as in `LET A == x' = RandomElement(1..9) IN A /\
A`, which means `A`; TLC draws at each use. The default profile refuses by
name to use it again in one evaluation, in any conjunct or disjunct, as an
action or inside an expression such as `~A`, under a bound variable or after a
conjunct with several successors. Under `--compat=tlc` Core also refuses by
name the other places where TLC would evaluate it again: a second use in one
conjunct, a use under a bound variable, and a use after a conjunct with
several successors (`x' \in S`, a disjunction, `\E`, `[A]_v` or action
composition). Operator arguments follow the same rules, except that a second
use in one conjunct runs. A binding used once before any of these runs with
TLC's draws.
See [the user explanation](tlc-differences.md#d-050-one-value-per-let-bound-draw).

## D-061: General class at an initial invariant error

When an invariant fails to evaluate on an initial state, TLC reports the
error from its diagnostic second pass over `Init` (D-056). That pass gives
the values it builds a source, so a tuple, record or function method that
fails on such a value raises a `FingerprintException`, and TLC reports
`TLC_FINGERPRINT_EXCEPTION` (2147), exit 75, around the original error
(2102). Which values carry a source, and which receiver raises the error,
are TLC internals. Core reports the error with its general class,
`TLC_NESTED_EXPRESSION` (2103), with TLC's message and state (2102) and exit
75 (`dive_runtime::class::init_error`). The report keeps `tlc.verified`
false: 2103 is Core's class, not a claim about TLC's. In the default profile
the result is a plain evaluation error; under `--compat=tlc` a note says that
the class is not TLC's.

The harness compares a result whose TLC class is unproved with the golden like
any other. Another class, exit or count is a disagreement, unless the model's
entry in `conformance/expected-divergences.toml` pins the exact pair (here
`TLC_FINGERPRINT_EXCEPTION` against `TLC_NESTED_EXPRESSION`). The entries for the
three `init-error-order` models below also pin D-056's generated-count pair,
in both profiles.

| Model | TLC (class, generated) | Core (class, generated) |
|---|---|---|
| `IeoTupleErr` | 2147, 2 | 2103, 1 |
| `IeoTupleErr3` | 2147, 3 | 2103, 1 |
| `IeoScalarApply` | 2147, 3 | 2103, 1 |

An invariant that fails on a state `Next` reaches keeps the class of the
search's first error (2111, exit 76). Its claim is that every step of the
trace is valid and the invariant raises that error in the last state;
ordinary validation decides it for a state space of any size and any values.
The claim does not depend on the search's order. TLC's class does, because TLC
runs the step again before it reports. `Session::invariant_error_class`
replays that pass over at most 64 states with simple values. Where it proves
the class, `tlc.verified` is true; elsewhere it is false, in both profiles,
and the harness compares the class as above. An error of a constraint, an action
constraint, an action property or a `VIEW` follows the same rule, with the
plain claim of `dive_trace::ErrorPlace`: that check raises the error in the
last state, or for a `VIEW` on a state that `Next` generates from it.
`--compat=tlc` keeps its named refusal where the ordered replay of such an
error fails.

See [the user explanation](tlc-differences.md#d-061-general-class-at-an-initial-invariant-error).

## D-060: ENABLED of a subscripted action that leaves a primed variable free

`ENABLED <<A>>_v` (from `WF_v(A)`, `SF_v(A)` or a literal `ENABLED`) asks for
a successor that satisfies `A` and changes `v`. When `A` leaves a variable
that `v` reads without a primed value, TLC stops with "The action formula A
appearing in a WF_v(A) or SF_v(A) operator does not specify the primed value
of the variable h occurring in the state formula v.", whatever the placement
and whatever the subscript's shape. In an invariant or a property's state
predicate it comes inside `TLC_INVARIANT_EVALUATION_FAILED` (2111) with exit
76; in a constraint, an action constraint, `Init` or a `Next` guard, inside a
`RuntimeException` with exit 75; in fairness, as a general error with exit
255 from TLC's liveness pass. In TLA+ such a variable's primed value is
unconstrained: `A` holds for every choice of it, since its evaluation did not
read it, and the error is a TLC artifact.

The default profile decides the subscript test wherever `ENABLED` is
evaluated, when it is the last pending conjunct and `v` is such a variable or
a tuple with one as a component, followed through definitions, operators
applied to arguments, `LET` values, `LET` operators, `INSTANCE`
substitutions and labels (`vars`, `Id(h)`, `Sub(1)` with
`Sub(a) == <<h, a>>`, `LET v == h IN v`, `I!Y`), at most 64 steps deep: a
primed value different from the current one exists, so `v` changes and the
answer is TRUE. A variable of an instantiated module is looked up by its own
name: `ENABLED` binds its primed variables, so with `v <- x` the action's
`v' = 0` assigns `v`, and `v` is free only when the action leaves `v'`
unassigned (#2504). One walk, `dive_ir::subscript::step` with its `MAX_DEPTH`,
decides which constructs are followed. dive-eval's ENABLED search
(`dive_eval::next::Enab`, `FreePrimes::Decide`), used by the liveness
checker and the trace validator, resolves references in its environment.
Core's compiler (`subscript_vars`, giving `GNode::StepAngle`'s `free`, used
by its machine under `dive_core::Semantics::free_primes`) resolves them in
its own. Core follows no reference the validator does not, so it decides
only shapes the validator decides; where it resolves less (a constant bound
to a definition, an operator substitution), it refuses. A
`v` that only computes from a free variable (`h % 1`, `[a |-> h]`, a
`CHOOSE`), and a pending conjunct after the subscript test that reads it
(`<<B>>_h /\ h' = h`), is refused by name.

Fields that change against TLC in the default profile: where the rule
decides, the verdict, error class, exit code and counts, and for a violation
the violated property and the counterexample's length and ending, since dive
completes the check where TLC stops; where it refuses, the verdict
(`unsupported`), the error class and the exit code (3).

Under `--compat=tlc` (`FreePrimes::Refuse`), a literal `ENABLED` in a safety
check raises TLC's message with TLC's outer class and exit code. Fairness,
and an `ENABLED <<A>>_v` atom of a temporal property, are refused by name:
TLC raises the error during its liveness pass, at a state its evaluation
order picks, and reports the behavior up to that state, which dive's
liveness checker does not reproduce.

The receipts are `enabled-free-primes` `FreePrimes/Weak.cfg` and
`EnPred/PD.cfg` (decided in the default profile; a refusal and TLC's error
under `--compat=tlc`), and `FreePrimes/Constant.cfg`, `EnInv/InvMod.cfg` and
`EnInv/InvPend.cfg` (refused in the default profile). The action constraint
`EnInv`'s `ActC`, decided in the default profile, and the `LET` and operator
shapes are checked in `crates/dive-api/tests/core_free_primes.rs`, because
the harness records no golden for TLC's exit 75.
See
[the user explanation](tlc-differences.md#d-060-enabled-of-a-subscripted-action-that-leaves-a-primed-variable-free).

## D-070: EXCEPT at a model value

An untyped model value is unequal to every other value (ADR 0172), so as the
key of a tuple, a record or a function on an integer interval it is outside
the domain. Core and symbolic checking leave the value unchanged in the
default profile. The `except-model-key` corpus holds the TLC goldens,
evaluation errors. See
[the user explanation](tlc-differences.md#d-070-except-at-a-model-value).

## D-078: EXCEPT on an empty tuple

No key is in an empty domain, so `EXCEPT` leaves an empty function unchanged
at a key of any kind and does not evaluate the new value. dive stores every
empty function as `<<>>`, and Core and trace replay treat them alike in both
profiles. Symbolic checking refuses `<<>>` at a key such as a string. TLC
stops with exit 75 on `<<>>` and on a function built over an empty interval;
the harness records no golden for that class, so inline tests cover it. See
[the user explanation](tlc-differences.md#d-078-except-on-an-empty-tuple).

## D-086: A level read through an operator argument

TLC decides which definitions to evaluate at start-up with a level bound that
does not look at operator arguments, and evaluates them in an empty state of
level 1. dive has the same bound, but does not keep the value of a definition
that reads the level (`Effects::READS_LEVEL`). In `level-operator-argument`,
`LevelArgumentInvariant` differs from TLC, and the other two agree.

TLC keeps the same value for a definition that reads the level and is the
target of a configuration line, as `Lv` in `CONSTANT C <- Lv`: a use of `Lv` is
1, also in `Init`, while a use of `C` is the level of the state. dive reads both
at the level of the state in both profiles.
`crates/dive-api/tests/core_property_argument.rs` covers it. See
[the user explanation](tlc-differences.md#d-086-a-level-read-through-an-operator-argument).

## D-089: A variable named through a selector

TLC finds the variable an assignment names by following definitions and labels
on the whole operand. It does not follow a subexpression selector, so it
evaluates the primed selector before `x` has a value and stops with exit 75
(`In evaluation, the identifier x is either undefined or not an operator`).
dive's binder replaces a selector by the expression it names.

The harness records no golden for that stop, because TLC gives it no error
code of its own. `selected-variable` therefore holds the three forms where TLC
and dive agree, and `crates/dive-api/tests/selected_variable.rs` covers the
others. `crates/dive-cli/tests/instance_operators.rs` covers a tuple that an
instance defines, as in `UNCHANGED J!V`: TLC does not look for variables in it
and compares it in both states. dive compares `UNCHANGED P(x)!V` and
`UNCHANGED J!F(y)`, which have an argument, as TLC does. See [the user explanation](tlc-differences.md#d-089-a-variable-named-through-a-selector).

## D-071: A constant that is both substituted and a target

`ChainedConstant` of the `substitution-precedence` corpus has `H <- B` and
`B <- [ChainedZero] E`, with `B == 0 + 1`. TLC looks a substituted name up
once, so `H` has the body of `B` and `B` means `E`: dive reads `H = 1` and
`B = 4`. TLC precomputes zero-arity constant definitions, and precomputing `H`
stores the value 1 over the entry on `B`. A value entry
`B = [M] v` is read the same way: `H` has the body of `B`, and `B` means `v`,
where TLC can lose `v` to the same precomputation (`scoped-value-target`). A
literal body is the exception in both: TLC keeps `v` on the literal, so every
reader gets it. With a parameter on `B` there is no
precomputation and TLC agrees. See
[the user explanation](tlc-differences.md#d-071-a-constant-that-is-both-substituted-and-a-target).

## D-069: A self-referential substitution that never stops

With `Op == 1`, `B == Op + 1` and the cfg entry `Op <- B`, `B` calls itself
without end. Pinned TLC fails with a Java `StackOverflowError` (exit 255, or 75
when an invariant, `Init`, a `CONSTRAINT` or `VIEW` reaches it), which the
harness treats as a resource limit, so no golden records it. Core compiles `B`
as a recursive operator and stops at its depth limit: `unsupported`, exit 3, in
both profiles. A self-reference that stops, such as
`B(n) == IF n = 0 THEN 2 ELSE Op(n - 1)`, is checked and agrees with TLC
(`substitution-recursion` `GuardedSelfReference`). See
[the user explanation](tlc-differences.md#d-069-a-self-referential-substitution-that-never-stops).

## D-068: EXCEPT on a record at a tuple

A record is a function on strings and a string is the tuple of its
characters (ADR 0172), so a tuple of another length than each field name is
outside the record's domain and `EXCEPT` leaves the record unchanged.
`ExceptRecordTupleKey` in `except-record-tuple-key` holds the TLC golden,
an evaluation error. See
[the user explanation](tlc-differences.md#d-068-except-on-a-record-at-a-tuple).

## D-095: Standard operators of an instance with parameters

SANY puts the parameters of an instance before those of each definition it
brings, so `Len` in `A(x) == INSTANCE Y` has two. TLC calls the Java method for
`Len` with both arguments and stops. No standard operator depends on what an
instance substitutes, so lowering leaves the instance's arguments out and
records a refusal that the default profile lifts before the model is bound. See
[the user explanation](tlc-differences.md#d-095-standard-operators-of-an-instance-with-parameters).

## D-094: Nat and Int of an instance in a LET

`Naturals.tla` and `Integers.tla` define `Nat` and `Int` as `{ }`, and TLC puts
its own sets in their place when it loads the modules. It does not do so for the
copies an `INSTANCE` brings into a `LET`, and evaluates `{ }`. In the default
profile `Ir::with_let_number_sets` gives these copies the sets before the model
is bound, so Core, trace replay and the symbolic strategies read the same. A
configured `Nat <- S` does not apply to them, as it does not to `I!Nat` with `I`
at the top of a module. See
[the user explanation](tlc-differences.md#d-094-nat-and-int-of-an-instance-in-a-let).

## D-092: Text of a large kSubset

TLC keeps `FiniteSetsExt!kSubset` as a `KSubsetValue`, whose `toString` lists
the subsets only when there are fewer than 64. Core and the evaluator build an
ordinary set and always list them. Comparison, membership and cardinality are
those of the set in both. See
[the user explanation](tlc-differences.md#d-092-text-of-a-large-ksubset).

## D-090: Printed lines of a run that ends in a violation or an error

TLC reconstructs a counterexample by evaluating its steps again with the same
evaluator, so `Print` and `PrintT` write their lines again, and `TLCSet` sets
its registers again. Core rebuilds the states with printing off, and the
independent validator evaluates the arguments and discards the lines. A
register that `TLCSet` writes has no influence unless something reads it, so a
violation or an evaluation error in such a run is reported when the validator
accepts its trace. See
[the user explanation](tlc-differences.md#d-090-printed-lines-of-a-run-that-ends-in-a-violation-or-an-error).

## D-091: Folds over a UNION with overlapping members

TLC keeps a `UNION` unevaluated when a member is an interval or the members
come from a `SUBSET` or a `kSubset`. `FiniteSetsExt.foldSet` and
`Functions.foldFunctionOnSet` walk such a value with `UnionValue.elements()`,
which goes through one member after the other and gives an element again for
each member that holds it. A filter, `\`, `\cup`, `\X` or function over it does
the same. After TLC has compared, sized or fingerprinted the same value it walks
the evaluated set, so the result also depends on what happened before. Core and the
independent validator walk the elements of the set, each once, in normalized
order. Under `--compat=tlc` the validator refuses a fold over a lazy set whose
elements TLC would visit in another order. See
[the user explanation](tlc-differences.md#d-091-folds-over-a-union-with-overlapping-members).

## D-066: Symbolic checks print nothing

The symbolic strategies work on sets of states, so `Print` and `PrintT` have no
single evaluation to print from. They evaluate the message, return TLC's value
and print nothing, in both profiles. Verdicts and counts are unchanged. See
[the user explanation](tlc-differences.md#d-066-symbolic-checks-print-nothing).

## D-065: The violating successor of a wide next-state choice

`WideIntervalNext` of the `interval-streaming` corpus starts at `x = -1` and
steps to any of `0..1000000000`. The golden has two generated states and a
one-state trace. TLC prints a successor of an initial state by generating all
of its successors again (`Tool.getState`), and here only `State 1` comes out.
The pinned TLC prints both states when the interval is `0..3`. dive prints
both at any width, in both profiles. See
[the user explanation](tlc-differences.md#d-065-the-violating-successor-of-a-wide-next-state-choice).

## D-064: Apalache's Gen and Guess

`Apalache.tla` defines these two operators only as placeholders: Apalache
gives `Gen(n)` every data structure up to width `n`, and `Guess(S)` any
element of `S`. Their bodies are `{}` and a `CHOOSE`, so evaluating them can
report success for a spec with a violation. The default profile refuses a
model whose checked definitions reach either one. `--compat=tlc` keeps TLC's
result. See [the user explanation](tlc-differences.md#d-064-apalaches-gen-and-guess).

## D-063: Lexical EXCEPT binding

The `except-lexical-at` corpus pins TLC's initial violation and one-state
counterexample on `AtLet.cfg`. The default check completes with three
distinct states, four generated states and depth three, and the independent
validator rejects the TLC counterexample under the default profile. See
[lexical EXCEPT binding](tlc-differences.md#d-063-lexical-except-binding).

## D-062: Values TLA+ leaves unspecified

ADR 0172 is the procedure. A result that holds in every model of TLA+ (with
ZF foundation and the cfg's constants) is answered, even where TLC errors:
`{1} = 1` and `[a |-> 1, b |-> 1] = <<1>>` are `FALSE`, `TRUE \in {1, TRUE}`
is `TRUE`, and `\E x \in {TRUE, 1} : x = 1` is `TRUE` because quantifiers and
connectives are strong-Kleene. A result that depends on an identity TLA+ leaves
open (`TRUE = 1`, `1 = "a"`, `<<1>> = [a |-> 1]`) stops with the
`unspecified-value` evaluation error at the expression, naming both outcomes.
Connectives, `IF`, `=>` and quantifiers are strong-Kleene in invariants,
`ASSUME`, `Init` and `Next` alike: in an action, a test that assigns nothing
is decided this way in TLC's evaluation order, and a disjunct or `\E` binding
that holds continues as TLC's does. Tests that follow each other in a
conjunction are one test, whether the source lists or nests them. A result
that stays open is settled
under its *readings* (`dive_value::readings`, driven by
`Machine::settle_jointly` and its twin in `dive-eval`): the judgment is
evaluated again under each consistent way of deciding the open equalities it
meets, in the order it meets them, at most 10 per reading and 64 readings,
with no cache written. One value under every reading is the answer; two
values under two readings shown realizable are `unspecified-value` naming
both readings; one error under every reading is that error, the first
reading's, when every reading stops in one class (the same error kind and
TLC error class) though the messages differ, as when each prints its own
representative; anything else,
values mixed with errors, a reading that cannot decide or a bound reached,
is `unsupported: undecided-unspecified-dependence`. An expression that fails
under one of its readings, such as `IF 1 = "a" THEN 1 ELSE Head(<<>>)`, stops
the check wherever TLC evaluates it: a set, a connective or a quantifier around
it does not decide past it. Where a comparison around it rules that reading
out, as in `1 # "a" \/ (IF 2 = "a" THEN Head(<<>>) = 1 ELSE TRUE)`, nothing
fails and the value stands.

- *Consistency.* A reading is pruned only when it is provably inconsistent:
  union-find over its equalities, closed under extensionality (`TRUE = 1`
  forces `<<TRUE>> = <<1>>` and `{TRUE} = {1}`), against the values TLA+
  determines distinct and against foundation. For explicit values (scalars,
  finite sets and functions built from them) the check is complete, so a
  reading it accepts is realizable; one that reaches a value the check cannot
  see into (an infinite set, a symbolic value) is not pruned but is never
  shown realizable, so it never witnesses `unspecified-value` (ADR 0172, "The
  reading enumerator").
- *Congruence.* Under a reading each class of identified values is read
  through its least member. An operation that would observe which member
  stands for a class does not decide: `CHOOSE` over a set holding an
  identified value decides only when exactly one element satisfies the
  predicate; a library operator that reads a value's representation
  (outside Naturals, Integers, Sequences, FiniteSets, Bags and Strings, apart
  from `:>`) runs once for each way of writing every class by one of its
  members, at most 16, each run counting toward the bound of 64 readings,
  and decides only when every run gives the same value
  under the reading, or every run stops in one error class, which is then
  its result; operators with effects refuse; function application and
  `EXCEPT` look keys up by class.
- *Results.* A set or function that a library operator builds from values of
  different kinds, such as `SetToBag({<<1, 2>>, <<"a", 3>>})` or the sets of
  `ConnectedComponents`, is stored in dive's canonical order once its elements
  or arguments are certainly different, in the check and in trace validation
  alike. The order does not show in the result. TLC's comparison cannot sort
  them, and it stops. The same holds for such a value in a state and in a trace
  that is read. A liveness property of a model with such a state is refused, and
  so are `@@` and `AntiFunction` where their result has such arguments.
- *Order.* `CHOOSE`, `SetToSeq`, `FoldSet`, `FoldFunctionOnSet`,
  `FoldFunction`, `FoldSeq`, `FoldBag`, `AntiFunction` and `ToString` stop with an
  evaluation error, and `ToJson` is refused, where sorting the set or the
  function's domain needs a comparison of
  values of different kinds at any depth, as in `{<<1, 3>>, <<"a", 2>>}` or
  `{{1, "a"}, {3}}`; TLC stops there too. `CHOOSE` asks only for the elements
  that satisfy the predicate, so it answers when there is one, and
  `AntiFunction` only for the arguments that the function maps to one value.
  A model value with a type, such as `A_1`, is of another kind than any value
  TLC does not compare it with. TLC compares strings and record fields in the
  order of their first use in the module, and dive in the order of their
  characters. Where dive's order needs the comparison and another order of the
  names does not, as for `{[a |-> 1, b |-> 2], [a |-> "x", b |-> 1]}` with `b`
  before `a`, dive refuses the set by name: TLC may give the first element of
  that other order, and dive's own order would put `1` before `"x"`. It must be
  one order for the whole set, however deep the names are. A set for which the
  search for one takes too long is refused by name too. `e = e` does not hold where `e` stops
  this way: `Ch(Q) = Ch(Q)` is an error, as in TLC.
- *VIEW certificates.* The certificate that a `VIEW` keeps an invariant's
  value treats two functions whose keys differ as unequal only when each key
  of one is provably unequal to every key of the other: `[a |-> k] = <<k>>`
  depends on `"a" = 1`, so a `VIEW` that drops `k` is not certified for it,
  and the check runs on the concrete graph.
- *Two forms of one value.* A set holding values the kernel proves equal
  but dive writes apart (`""` and `<<>>`) keeps the least of them, so
  `Cardinality({"", <<>>}) = 1` is TRUE; dive previously answered FALSE.
  `ToString` and `ToJson` read both as the empty sequence, at any depth:
  `ToString("")` is `"<<>>"` and `ToJson("")` is `"[]"`, where TLC gives
  `"\"\""` twice. `IsFiniteSet("")` is TRUE, as for `<<>>`, where TLC reports
  an error. `Append("", v)` gives `<<v>>`, `DOMAIN ""` gives `{}` and
  `<<>> \in STRING` is TRUE. In a concatenation of a string and a tuple,
  an empty operand leaves the other unchanged. Where TLC reports an error,
  verdict, exit status, counts, depth and any trace follow the resulting
  model. The checker still needs a sequence on each side. This does not
  introduce character values. `Print`, `PrintT`, traces and files
  written keep the value as written. In the value order `<<>>` is where `""`
  is, before every other string, so `CHOOSE`, `SetToSeq` and `FoldFunction`
  give one result for `{"", "a"}` and `{<<>>, "a"}`. An equality left open
  is the same one for both forms: `("" = 1) = (<<>> = 1)` is TRUE.
- *Functions over an open domain.* `=` refuses when an operand is a set of
  functions over an unbuilt domain such as `{TRUE, 1}`, and `\in` refuses
  for a function over that domain in such a set: the trace validator cannot
  check these comparisons.
- *Another kind.* `x \in S`, where `x` is of another kind than every
  element of a set of functions, records, tuples or sequences, or of
  `SUBSET T`, is `FALSE` when `S` is empty (a product with an empty factor,
  `[a : {}]`, `[T -> {}]` for a nonempty `T`) and `unspecified-value`
  otherwise; `Seq(T)`, `SUBSET T` and `[{} -> T]` are never empty. A string,
  or a set holding a function or a string (foundation can separate it from
  an element), is left to the readings. Under a reading the test decides
  `x` against each element, at most 64; past an incomplete list (`Seq(T)`
  for a nonempty `T`, an infinite `SUBSET T`, a larger set) a free decision
  that `x` is not an element assumes `x` is no function (or no set), kept
  like the no-integer assumption, so the run is partial. Core's
  `reading_kind_member` and the validator's `tla_cmp::reading_kind_member`
  decide the same.
- *Empty parts.* A product with an empty factor, a record set with an empty
  field, and a function set with an empty range over a nonempty domain are
  `{}`, and `[{} -> T]` is `{<<>>}`, whatever the other parts are, also when
  they cannot be listed or their elements cannot be compared. Claims over such
  sets are then answered by the rules above where TLC stops with an error
  (`{1, "a"} = [({} \X {0, TRUE}) -> Nat]` is `FALSE`). A factor of a product
  that is not a set is TLC's error unless an empty one precedes it. The fields
  of a record set have no such order, so an empty one decides:
  `[z : 7, a : {}]` is `{}`, where TLC, which reads `z` first, stops.
  `--compat=tlc` keeps TLC's order. Tests: `empty-axis-enumeration`,
  `initial_axis_order_preserves_operand_errors`.
- *Library comparisons.* `Contains`, `IsPrefix` and `IsInjective` are
  strong-Kleene: a determined comparison that decides the result wins over
  an open one. An open comparison that decides it is settled under the
  readings; these three answer from equalities alone, so a reading runs
  them on their arguments as written. `RemoveFirst` and
  `LongestCommonPrefix` stop at the first open comparison, as their results
  depend on it. The bag operators and `@@` look a key up among a function's
  keys, which are surely distinct, so a surely equal key leaves every other
  comparison FALSE and their first open comparison already decides.
- *Leibniz.* `e = e` and `e # e`, for one expression below the action level
  without effects or configurable constants, are TRUE and FALSE without
  comparing: an `unspecified-value` in evaluating `e` does not stop them, and
  any other error does.
- *Integers.* `x \in Nat` or `Int` for an `x` that is no integer decides
  `x = 0`; the reading where that is false assumes `x` is no integer at all.
  It stands for readings it does not explore, so it can witness
  `unspecified-value` but never an agreement. A later equality between `x`
  and an integer is false in that reading.
- *Failed checks.* A reading whose consistency the kernel cannot check
  (a model value compared with an integer inside a set, a set too large to
  list, the step bound) is kept, never shown realizable: it cannot witness
  a difference, and differing from another it leaves the readings
  undecided. Only a proven inconsistency drops a reading.
- *Effects.* An operator with an effect in a branch of an `IF` whose
  condition TLA+ leaves open refuses with
  `unsupported: effect-in-unspecified-branch` before it runs: which effect
  happens would depend on the open condition.
- *Successors.* A guard settled this way continues once. A successor whose
  value is open stops with
  `unsupported: state identity depends on an unspecified value`, as
  `v' = IF TRUE = 1 THEN 1 ELSE 2` does.
- *Temporal subscripts* compare stored states by identity. In the default
  profile, a step between states storing `<<TRUE>>` and `<<1>>` changes `v`
  for `[A]_v`, `<<A>>_v`, `WF_v`, `SF_v` and `ENABLED <<A>>_v`, as TLC
  counts two states (Core's `SameState` node, `same_state_values` in the
  validator). Only comparing the two values counts as such a change; an
  `unspecified-value` in evaluating the subscript itself is settled like
  any other, so `<<A>>_(x = 1)` with `x' = x` is FALSE. The state-identity audit that would stop such a spec instead
  is opt-in under ADR 0172 rule 3 and not yet available.

A comparison
`Cardinality(S) op k` is decided when every size `S` may have gives the same
answer.
It keeps TLC's evaluation-error exit code and carries Core's general class,
`TLC_NESTED_EXPRESSION` (2103), with `tlc.verified` false; the harness excuses
the class only where the registry pins the exact pair, as for D-061. The canonical builder never builds a set whose identity
depends on such an equality. Such a literal stays unbuilt, also inside
another value (a set element, tuple item, record field, function value or
function-set domain): membership, `\A`/`\E`, field access, the set
operators (`\cup`, `\cap`, `\`, `UNION`, filters and maps, whose membership is
strong-Kleene) and the graph overrides read its elements as written, a graph with no nodes does not
enumerate its edges, and `|[S -> T]|` is 1 when
`|T| = 1` and 0 when `T` is empty, without `S`'s identity. Sizing,
enumerating or comparing it stops with `unspecified-value`, and so does a
state that would store it (Core's intern and the validator's state emission
demand the identity). When the kernel cannot decide, the result is
`unsupported: undecided-unspecified-dependence`.

Changed fields: the error class where TLC also errors (the ten
`comparison-receiver-primary` controls); verdict, counts and exit where TLC
answers by treating kinds as distinct (the controls listed under
[D-028](#d-028-canonical-finite-set-construction)). `graph-demand/SelfDemand`,
`EmptyDemand` and `product-operations/SingletonFunctionDomainHistory` keep
TLC's answers. `--compat=tlc` keeps TLC's comparisons. The shared case table
`conformance/semantics/eq3-cases.json` drives Core and the validator.

## D-059: Liveness under a VIEW whose steps into one class differ

Under a certified `VIEW`, the analysis labels each quotient edge by the
representative's own original step (`dive_liveness::analyze`, per edge when
`model.view` is set), so two steps from one class into another can differ on
an action atom. TLC keeps one truth value per pair of states it keeps, from
the first step it generates between them, so its answer can depend on the
order in which `Next`'s disjuncts generate successors. An accepting word is
lifted to actual states (`dive_liveness::analyze::view_lift`): each step
takes a successor of the current state that lands in the original step's
class and agrees with it on every action atom of every property, which the
certificate guarantees exists. The properties are named on the lifted word,
and its loop closes on the `VIEW` when it does not return to its first state
(ADR 0174). Counts are TLC's: both search the same kept states. The receipt
is `liveness-quotient-primary` `ViewTwinTargets/Forward.cfg`, registered in
both profiles; `Reverse.cfg` agrees with TLC. See
[the user explanation](tlc-differences.md#d-059-liveness-under-a-view-whose-steps-into-one-class-differ).

## D-058: Liveness under an uncertified VIEW

The `VIEW` certificate (`dive_liveness::view`) proves, after the search,
that every state of a `VIEW` class behaves like its representative for the
run's temporal properties. When it fails, Core refuses with
`temporal properties with a VIEW whose classes may differ: <reason>`
(`core_temporal::VIEW_TEMPORAL` and `VIEW_UNCERTIFIED`; without a temporal
property the refusal starts `a VIEW whose classes may differ:`). `dive_api::check` then runs the check
again with the configuration's `VIEW` removed, sharing the armed run budget
and with `max_states` set to `--max-states` or `VIEW_FALLBACK_STATES`
(1,000,000). A run that reaches a verdict replaces the refusal and records
the reason as `view_liveness.uncertified`, with `view_liveness.effective`
set to `concrete`. A refusal, a stop or an error keeps the original refusal,
extended with the bound. The concrete run is an ordinary temporal check, so its counts
are the concrete graph's and a violation is a concrete word that the trace
validator checks without the `VIEW`. The `VIEW` is TLC's reduction and
not part of the specification's meaning, so the concrete answer is the
canonical one; TLC's quotient answer is not reproduced in either profile.
Invariants (including the `[]P` parts of properties) and action properties
`[][A]_v` are checked by the search only on the states it keeps and the
steps out of them. Their predicates join the certificate's atoms
(`core_engine::view_safety_atoms`): as state and action atoms on the
liveness route, and on their own on the safety route, where a success
stands only when the certificate holds (`core_engine::uncertified_view_safety`). When a success
needs the certificate, the safety search captures its graph as the
liveness route does and the certificate reads its classes
(`core_engine::view_safety_capture`); with effects, sampling, distributed
workers, checkpoints or spilled storage, `core_view::certify_safety`
instead rebuilds the quotient by a breadth-first search with the bound
model's evaluator. The certificate holds for any choice of
representatives. The action atoms are decided on
every generated step, including one to a successor outside the model, as
the search checks them there too (`dive_liveness::view::certify_steps`).
With temporal properties as well, the liveness route's certificate covers
the action atoms in the same way, and the invariant atoms on every
generated state. A `PROPERTY`'s initial predicates are decided on each
initial class (`core_engine::view_initial_atoms`). The safety route
certifies every success under a `VIEW`, also with nothing configured to
check: the masked successors, matched one for one, show that `Next` raises
no error in any state of a class and, with deadlock checking, that every
state of a class has a successor exactly when its representative has.
Every state of a class has, at each dropped part, the kind (Boolean,
integer, string, model value, set) its representative has there; the
certificate checks this for the initial states and every matched step. On
dropped data it computes only integer arithmetic and comparisons on
integers (`\div` and `%` only by a known positive divisor), equality of
two values of one kind, membership in an enumerated set of that kind and
the Boolean operators on Booleans; under TLC's comparisons
(`--compat=tlc`), which refuse to compare `{1}` with `{"a"}`, equality
and membership of sets and functions are not computed, nor of a record,
tuple or function that holds one, whatever its other components give. Any other operator (function
application, `Head`, `Tail`, `SubSeq`, `^` and the like) is undecided, and
a junction or quantifier sets aside only an undecided operand evaluated to
the end as a Boolean. So an error only a merged state raises sends the run
to the concrete graph, which reports it. TLC's 32-bit overflow on dropped
data is not counted.
Otherwise the success is refused
the same way and checked on the concrete graph. A violation the search
finds is a real step and stands with TLC's counts. A `VIEW` that is an abstraction, such as `View == x % 2` over a counter
that grows forever, merges states whose steps differ, so the certificate
fails; its success then holds only when the concrete graph finishes within
the bound, and the run is otherwise refused by name, also with nothing
configured to check, since a merged state's step could raise an error.
Only a success is
certified: a run that ends otherwise under a `VIEW` reports what its
search found first, as TLC does, so its verdict can differ from the run
without the `VIEW` when a merged initial state, which the search never
checks, would raise an error. Checkpointed and
recovered runs refuse instead of falling back.
The receipts are the eight `Unsound.cfg` controls of
`view-liveness-certificate`, each registered as an expected divergence in
both profiles. See
[the user explanation](tlc-differences.md#d-058-liveness-under-a-view-that-merges-states-that-behave-differently).

## D-057: Stop requests in simulation

TLC's `TLCGet("diameter")` in `-simulate` returns the calling worker's
`SimulationWorker.getTraceCnt()`, the 1-based number of the trace it is
generating, and 0 off the workers, where the initial states are generated
and checked (`TLCGetSet.TLCGetStringValue`). `TLCSet("exit", TRUE)` calls
`Simulator.stop`, which interrupts the workers; the run then reports success.
`TLCGet("duration")` is the whole seconds since TLC started, wherever it is
read. Core's simulation numbers each trace by its id in the seeded sequence,
plus 1, which is TLC's value at 1 worker and the same at any worker count.
A stop request ends the run after the position that requested it, with the
trace number in a `stopped` reason (exit 5, the run-budget class), because the traces not sampled
were not checked. The compiler admits `TLCGet("duration")` only as an operand
of a comparison that is the condition of `TLCSet("exit", ...)`
(`Effects::duration_outside_exit`): both operands are always evaluated and
`TLCSet` returns `TRUE`, so the elapsed time decides only when the run stops.
Elsewhere it refuses by name. The trace validator reads the trace number
from the document's `trace_number`, also in `ENABLED` and the successor
constraints of a deadlock, rejects a number beyond the run's recorded trace
count, applies the same shape rule to `"duration"` on its own, and treats a
stop request as changing no step; the harness requires each word's number
to be its position in the run. The receipts are `StopDiameterInv`,
`StopDiameterNext`, `StopDiameterActionConstraint` and `StopDurationExit`
(`simulation-stops`),
which agree with TLC at 1 and 4 workers, and
`crates/dive-api/tests/simulate_stop_requests.rs`. See
[the user explanation](tlc-differences.md#d-057-stop-requests-in-simulation).

## D-056: Counts at an initial invariant error

When an invariant fails to evaluate on an initial state, TLC's first pass
stops at that state. TLC then sets its generated counter to 0 and generates
the initial states again with its diagnostic tool, checking every one, to
find the error's call stack (`ModelChecker.modelCheckImpl`, `doInit(cTool,
true)`). The diagnostic tool gives the values it builds a source, so a
tuple, record or function method that fails on such a value raises a
`FingerprintException` (2147). `DoInitFunctor.addElement` catches that in
its catch-all handler, records it and lets `getInitStates` continue, counting
each remaining state without inserting it. TLC's generated count is then the
number of initial states, while its distinct count is the first pass's. This
is TLC bookkeeping, so dive does not reproduce it: Core reports the counts
at the stop.

| Model | TLC (generated / distinct / queued) | Core |
|---|---|---|
| `init-error-order/specifications/IeoTupleErr/IeoTupleErr.cfg` (`s \in {<<>>, <<1>>}`, `s[1] = 1`) | 2 / 1 / 1 | 1 / 1 / 1 |
| `init-error-order/specifications/IeoTupleErr3/IeoTupleErr3.cfg` (`s \in {<<1>>, <<>>, <<2>>}`) | 3 / 1 / 1 | 1 / 1 / 1 |
| `init-error-order/specifications/IeoScalarApply/IeoScalarApply.cfg` (`<<1>>[s]`, `s \in {1, 0, 2}`) | 3 / 1 / 1 | 1 / 1 / 1 |

TLC and Core both generate `<<>>` and `0` first and report the error on the
same state; the distinct counts and queues agree. Core reports these errors
with its general class (D-061), and the harness scores each model with both
differences, in both profiles. `--compat=tlc` keeps Core's counts, a
documented gap: reproducing TLC's would mean generating the rest of `Init`
after the error, where a later generation error changes TLC's class as well.
See
[the user explanation](tlc-differences.md#d-056-counts-at-an-initial-invariant-error).

## D-055: Early stop on a safety-only property

TLC's tableau checker ends a temporal check with a finite trace (2116, exit
12) when the property's negation has no fairness obligation and its
bookkeeping records an accepting tableau node on a state it has already
expanded. When that happens depends on the order in which it records and
expands states, and it can come a state or a level later than the first
refuting prefix. This is TLC bookkeeping, so dive does not reproduce it.

With no behavior fairness and at least one property whose violation tableau
can complete on a finite prefix, Core searches each completed level up to
4096 distinct states, then each level at which the count has doubled, and
always the last level, for a path whose product with the tableau completes
the violation. TLC checks the disjunction of the violations, so one refuted
property ends the run whatever the others are. dive names the property its
path refutes, the first configured one when several have paths of that
length; TLC can name another. It takes the shortest such path once
`dive-trace`, on a freshly bound model, proves that no extension of it
satisfies the property; any other outcome leaves the run on its ordinary
lasso path. The run continues until every state at the depth of the path's
last state has been expanded and its successors checked, so a deadlock,
`Next` error, `Assert`, invariant or `[][A]_v` violation that TLC reaches
first is reported first, by the ordinary path. TLC can stop earlier, inside that
level, so dive's counts can be larger than TLC's on a model of any size
(`TfpSecondLevel`: 10 generated states, 7 in TLC). Core
then stops at that completed level, or at the end of the search if nothing is
left, and reports the path as a `bad-prefix` word: 2116, exit 12 under the
TLC convention, with the counters there. Up to 4096 distinct states the
verdict, property, error class, exit code and finite ending match TLC, unless
a safety error follows TLC's stop within the level (below), and the trace can
be shorter than the one TLC prints. On a model larger than 4096 states the
search runs only when the count doubles, so the stop can come at a later
level than TLC's, and a deadlock, `Next` error, `Assert`, invariant or
`[][A]_v` violation found in between is reported in place of the property.
It has its own verdict, error class, property and exit code, which are those
TLC gives that violation when it reports it (13 for `[][A]_v`):

| Model | TLC | Core (both profiles) |
|---|---|---|
| `temporal-finite-prefix/specifications/TfpSafetyTableau/TfpSafetyTableau.cfg` | finite trace x = 0, 1, 2, 0; 4 generated, 3 distinct, depth 3; exit 12 | `bad-prefix` x = 0, 1, 2; the same counts; exit 12 |

`TfpSafetyBounded` agrees with TLC: the trace x = 0, 1, 2 after 4 distinct
states. `TfpDeadSame`, `TfpErrSame`, `TfpAssertSame` and `TfpInvSameLvl`
put a deadlock, a `Next` error, an `Assert` and an invariant violation at the
prefix's level, and agree with TLC in the default profile (under
`--compat=tlc` the two later `Next` errors refuse by name, as for
[D-053](#d-053-a-later-next-error-under-a-temporal-property)). A safety
error that comes after TLC's stop within that level is also reported in
place of the property, with its own error class and property; which of
several errors in one level comes first is search order (no corpus model
shows it). `--compat=tlc` takes the same stop, since TLC also ends this
class with a finite trace; the trace-length difference is a documented gap
there. A property whose violation is `TRUE` outright, such as
`\E i \in {} : []TRUE`, stops at the first expanded state in both profiles,
as TLC does.

`--strategy symbolic` uses the same rule (`dive_liveness::analyze`) and exit
status. It searches the closed graph for the shortest refuting path, so it
finds it at any model size, and reports the counts of the level Core stops
at. It looks for one only after the whole safety search: a deadlock, an
invariant violation or a violated `[][A]_v` deeper than the prefix is
reported in place of the property, the last with exit 13. A property whose
violation is `TRUE` outright is decided before that search, once one initial
state is expanded without an error (#2517); which initial state that is can
differ from TLC's when another one deadlocks. A path the validator does not
prove refuting gives way to the lasso. `--strategy symbolic-path` applies the
same rule to the states within its bound, after the safety violations within
that bound for every property, and reports no counts. When either
splits one property into parts that it checks separately, such as
`x = 0 /\ [](x = 1 => [](x = 1)) /\ <>(x = 5)`, it applies the rule to each
part. When a state part and a `[]` part fail on different initial states, as in
`P == y = 1 /\ [](y = 0)` from `y \in 0..1`, TLC reports the initial state it
reads first and exits 13 or 12. Symbolic reports the `[]` part, exit 12, on
whichever state it fails (#2530). `--strategy compiled` follows symbolic in all
of this, except that it takes the state TLC reads first when no part of a
property needs the liveness search.

Before it takes a prefix of one of several properties, Core evaluates the
others on the initial states, as TLC does, and reports the error of one that
has no value there. It keeps the prefix where it does not report that error
([D-076](#d-076-two-faults-one-in-a-temporal-property)). See [the user
explanation](tlc-differences.md#d-055-early-stop-on-a-safety-only-property).

## D-053: A later Next error under a temporal property

A specification can have several evaluation errors. TLC's liveness search
reports the first in its own order: it checks the tableau's state predicates,
and the parts of fairness and properties, on states and rows before it expands
a later state, so a temporal error can come before a `Next` error. Which of
several real errors is reported first is search-order bookkeeping, so the
default profile does not reproduce it. When Core reaches a `Next` error under
a temporal property, on an initial state or later, it reports that error once
`dive-trace` validates the behavior and its `Next` error, with the temporal
properties as bystanders. The claim is that every step is valid and `Next`
raises the error in the last state; it does not depend on the search's order,
the number of states or their values. If validation fails, the check refuses by
name. An error of a temporal property on an initial state is still reported
first where Core can place it. `tlc.verified` is false where TLC may give the
`Next` error another class.
An incomplete successor (2109) takes the same route, and
so does an error of a constraint or of a step property `[][A]_v` on a step (`crates/dive-api/tests/step_property_beside_temporal.rs`).

The error named, its class and exit code, `error_site`, the behavior and the
counts at the stop can differ from TLC's report. Independent trace validation
is never waived:

| Model | TLC | Core (default) |
|---|---|---|
| `next-error-temporal/specifications/LaterTableauNextError/LaterTableauNextError.cfg` | 2179 from `<>(1 \div x = 1)` on the successor of `x = 3`; 1-state behavior; 2 generated, 2 distinct, 1 left, depth 2 | 2179 from `Next` at `x = 0`; 2-state behavior; 2 generated, 2 distinct, 0 left, depth 2 |

When `Q` fails an `Assert` on a sibling's successor, TLC reports that error
with exit 14 and dive reports `Next`'s division by zero with exit 255; such
cases are in `crates/dive-api/tests/temporal_next_certification.rs`.

An error of a state predicate or an action of a temporal property or a fairness
condition, met while the graph is labeled, is reported with a shortest path to
the state or step (`temporal-state` and `temporal-step` of
`dive_trace::ErrorPlace`). The validator evaluates the formulas on that path in
three-valued logic, with the failing part unknown, and accepts the claim only
if the value of "the fairness conditions imply the property" depends on the
part. Where it does not, Core tries the other states and steps of the graph in
breadth-first order, up to 1,000,000 steps of evaluation; TLC reports the
first error it meets. When no property needs a failing part anywhere and none is
violated, Core refuses. With a `VIEW` or `SYMMETRY` the result is the same: a
temporal property switches `SYMMETRY` off (D-005), and a part that fails keeps
Core from certifying the `VIEW`, so it searches the graph without it (D-058).
`--compat=tlc` refuses. `tlc.verified` is false, and the behavior can be one state
longer than TLC's, which checks a successor before it adds it.
The counts are those of the finished graph, and the class is the error's own where
TLC says `GENERAL`
(`crates/dive-api/tests/temporal_error_claim.rs`).

A deadlock or an invariant violation that the search finds is reported too when
a temporal property has no value on an initial state and Core cannot place that
error in TLC's order. TLC reports the property's error (exit 255) there. A note
names the property or the fairness condition, its error and the state, whenever
the report is about something else. The
`temporal-init-error-order` models `BigDead`, `OpArgs`, `Inst`, `LeadsTo` and
`WfImplies` show this (`crates/dive-api/tests/initial_temporal_error.rs`).

When one temporal property is violated and another has an error, TLC reports
the error (exit 255), and so does the default profile, in both orders of the
configuration. TLC stops at the violation (exit 13) only where a violated
`<>[]P` or `~[]<>P` of a state predicate comes first and a later `<>[]P`,
`<>[][A]_v` or `~[]<>P` has the error; the default profile reports the error
there too. When the violated property is found first, its behavior is confirmed
before another property is evaluated on it, and it stays the result (exit 13)
where TLC's error has no trace that `dive-trace` confirms, as for the right side
of `(n = 9) ~> ([f |-> n].g = 1)` when no behavior has `n = 9`, and where the
other property has a value on that behavior. A time or memory limit or Ctrl-C
during the evaluation leaves the violation too. The trace lists the properties
without an answer as `unevaluated`; `dive-trace` confirms the behavior and that
`properties` is complete for all others. `--compat=tlc` refuses the error by name
(`crates/dive-api/tests/temporal_violation_beside_error.rs`).

A property can be violated whatever the value of a part that fails. When no
property needs the part, or the search for a path that shows this passes its
bound, Core searches the graph again with each failing part false where the
formula asserts it and true where the formula negates it. An accepting word of
that search violates the property for every value of the part. `dive-trace`
bounds the truth of the property in the same way before it confirms the word.
The ending is a finite prefix (exit 12) where the prefix alone refutes the
property, and a lasso (exit 13) otherwise; TLC gives the violation or the error
(exit 255), by the shape of the formula. A `VIEW` is left out here too. A graph
with more than 1,000,000 labels and `--compat=tlc` refuse. `[]<>A \/ []<>B` in a
violation is read as `[]<>(A \/ B)` from the left in both profiles, as in TLC, so an error of
`B` in a state where `A` is true is not reported
(`crates/dive-api/tests/temporal_violation_whatever_part.rs`).

`dive simulate` searches a trace for a violation of each property in turn, so an
error in one does not end the search for another. A violation is the result (exit
13) with a note on the error, where TLC's simulator reports the one it meets
first. A trace with an error and no violation ends the run with a refusal by
name, and so does an error in a fairness condition. `--compat=tlc` ends at the
first error (`crates/dive-api/tests/simulate_beside_error.rs`).

`--compat=tlc` reports a later `Next` error only when no other error can come
first: the erroring state is the only state outside Init, and every temporal
formula, fairness included, evaluates to a Boolean on it and on every initial
state. Otherwise it refuses by name, so `LaterTableauNextError` refuses there
(a documented gap), and so does `PartialLaterLive`'s incomplete successor.
There a `Next` error or an incomplete successor on an initial state is reported
only on the first initial state, and only when every temporal formula evaluates
on all of them. `dive validate-trace` accepts TLC's
report for `LaterTableauNextError` through the `tableau-successor` ending.
See [the user explanation](tlc-differences.md#d-053-a-later-next-error-under-a-temporal-property).

## D-054: One JavaTime per run

TLC's `JavaTime` override returns the clock's milliseconds masked to 31 bits
each time it is evaluated, so a run's states can depend on when each
evaluation happened and no seed replays them. `TLC.tla` defines `JavaTime ==
CHOOSE n : n \in Nat`, a constant. dive fixes one value per run in both
profiles: the clock read once at start-up, or `--java-time N` (`0` to
`2147483647`). Every evaluation, worker and simulated trace sees it. The
report gives it as `options.java_time` with its source, and a trace document
of a specification that uses `JavaTime` records it as `java_time`, which
`dive validate-trace` replays. A checkpoint refuses a specification that uses
`JavaTime`. See [the user explanation](tlc-differences.md#d-054-one-javatime-per-run).

<a id="d-030-canonical-bag-fold-order"></a>

## D-031. Canonical bag fold order

With value exploration order, the Core evaluator and independent trace
evaluator apply `BagsExt!FoldBag` in normalized key order. Order-sensitive
callbacks can produce different values, effects, verdicts, counts, diagnostics
or traces. With TLC exploration order, both evaluators require a known order
for the input. [Example and profile behavior](tlc-differences.md#d-031-bag-fold-order).

## D-052: Negative and wide cfg integers

TLC's cfg reader has no negative literals. In `N = -1`, `-` is a model value
and `1` begins another constant entry, which has no `=`, so TLC rejects the
file with 5006 (`CFG_EXPECTED_SYMBOL`) and exit 151. `-1` is a well-defined
TLA+ integer and the meaning of the entry is not in doubt, so the default
profile reads `-` directly followed by decimal digits as that integer, in a
value or a set element, within the 32-bit range TLC's reader allows. A `-`
followed by a space or by anything but digits is still the model value `-`.
The readings differ only where `-` is directly followed by digits. TLC
rejects such a file, except where the digits then begin another entry, as
in `N = -1 = 2`: TLC accepts it with `N` the model value `-` and a constant
named `1`, which no module can declare, while the default profile rejects
it at the second `=`.

`--compat=tlc` reads the file exactly as TLC does and reports its 5006 error.
The symbolic strategies read cfg files in the profile of the check, so
under `DIVE_COMPAT=tlc` they refuse a file TLC rejects as an invalid
configuration. Tests: `crates/dive-config/tests/negative.rs` and
`negative_cfg_integers_follow_the_profile` in `crates/dive-cli/tests/cli.rs`.

TLC's reader also stores numerals as 32-bit `int`s: `N = 9007199254740993`
fails with a `NumberFormatException`, reported as `GENERAL` (1000), exit 255,
and `N = -9223372036854775809` fails with 5006 as above. The default profile
reads a decimal numeral of any size, with or without a directly attached `-`,
as the exact integer, which Core checks with unbounded integers (D-004). The
symbolic strategies refuse a configured integer outside their range by name.
`--compat=tlc` keeps TLC's errors, with TLC's class and exit status in the
report; the symbolic strategies under `DIVE_COMPAT=tlc` refuse the file as an
invalid configuration and give the reader's message. The corpus
`cfg-wide-integers` holds both cases with the pinned TLC's results, and
`crates/dive-config/tests/wide.rs` tests the reader.
See [the user explanation](tlc-differences.md#d-052-negative-and-wide-integers-in-cfg-files).

## D-067

**Symbolic checks do not apply `VIEW`.** TLC identifies states by the value of
the `VIEW` expression, so it expands one state per view and can report success
while a state it skipped violates an invariant. The symbolic strategies visit
every state, report counts of states rather than views, and name `VIEW` in the
row's `not_applied`. `dive check` reports such a violation in both profiles,
under `--compat=tlc` as a compat gap
([D-058](#d-058-liveness-under-an-uncertified-view)). TLC evaluates the view
on each state it fingerprints, those the constraints admit, and ends with an
error where it fails. A `symbolic`, `compiled` or `auto` check of one revision
evaluates a view that can fail as one more obligation, and refuses where it
has no value; `auto` then hands the model to Core. `symbolic` leaves out the
states `CONSTRAINT` or `ACTION_CONSTRAINT` excludes, as TLC does. State
variables and literals, in tuples, records and definitions without parameters,
cannot fail and are not evaluated. Proofs, path queries, occupancy search and
checks of several revisions refuse any other view. Under `--compat=tlc` they
refuse a configuration with `VIEW`. Corpus: `symbolic-alias` `ViewHides`;
tests: `crates/dive-api/tests/symbolic_alias.rs`. See [the user
explanation](tlc-differences.md#d-067-symbolic-checks-do-not-apply-view).

## D-072 SMT reports no verdict where an evaluation may fail

The transition form raises a partial operator's failure under a quantifier, set
map or function constructor when any element would fail, although TLC stops at
the element that decides the result. `--strategy smt` therefore reports
`inconclusive`, never an evaluation error, when such a failure can be reached,
including on models where TLC succeeds. The same holds for a set written with
members of different kinds that TLC never sorts, and for comparisons that TLC
settles by size or at an earlier position. Corpus: `symbolic-lowering`
`ShortExists`; tests: `scripts/symbolic/lowering-differential.py` lists each
such model. See
[the user explanation](tlc-differences.md#d-072-smt-reports-no-verdict-where-an-evaluation-may-fail).

## D-077 SMT decides formulas over infinite sets

TLC and Core stop with an evaluation error (exit 75, or 76 in an invariant
after the initial states) when `Init`, `Next` or a predicate makes them
enumerate `Nat` or `Int`; Core refuses some such constraints by name (exit 3).
In the default profile, `--strategy smt` states the formula to the solver and
enumerates nothing, so it can answer where they stop. On such a model the
verdict, exit status, error class, violated property and trace can differ from
TLC's, and so can the depth, which is the length of the counterexample. The
strategy reports no state counts. Under `--compat=tlc` it refuses every model.
Models that TLC checks without this error are outside the entry.

A violation or deadlock is reported only with a trace that independent replay
accepts. Where replay cannot decide the trace, the answer is `inconclusive`
(exit 3). `bounded-safe` covers behaviors of at most `--path-bound` steps, and
its row has `model_proved: false`.

Corpus: `symbolic-smt-unbounded`, whose goldens hold TLC's error for all three
models. `NatBounded` is `bounded-safe`, `NatViolation` is an
`invariant-violation` at depth 2 and `NatUndecided` is `inconclusive`.
`scripts/symbolic/smt-differential.py` pins TLC's error and each SMT answer.
Core gives TLC's error on these models, so `conformance/expected-divergences.toml`
has no entry for them. The harness writes no golden for a set that `Init` or
`Next` cannot enumerate, because the messages TLC prints there do not name the
error's class. Tests in `crates/dive-api/src/symbolic/strategy/smt.rs` cover the
replay of deadlocks over such steps. See
[the user explanation](tlc-differences.md#d-077-smt-decides-formulas-over-infinite-sets).

## D-083 A walked universal guard that one element makes FALSE

`\A m \in S : P(m)` is FALSE when `P` is FALSE at one element, whatever it
stands for at an element where it has no value. While a variable is still to
be assigned, TLC walks such a guard as a conjunction. It reads the first
element of `S`, then the others from last to first, and stops with an error if
it meets an element without a value before the FALSE one. Core reports TLC's
error. In both profiles `--strategy symbolic`, `compiled` and `symbolic-path`,
and `auto` where it selects one of them, take the elements in the order in
which the set lists them: a literal set as written, an interval from its lower
end. They take the guard as FALSE when they meet the FALSE element before any
without a value, even where TLC reads that one first: `\A m \in {1, 2, 0} :
~(2 \div m > 1)` is FALSE from 1, and TLC stops at 0. Only a guard whose body
is one `=`, `#`, `\in`, `\notin` or `\subseteq`, such as `2 \div m = 1`, is
read from the smallest element.
They answer for the rest of the model, with success when nothing else fails.
The verdict, exit status, error class, counts and depth can then differ from
TLC's.

A violation or deadlock found after such a guard is reported only when
independent replay confirms it. Replay reads the elements in TLC's order. When
it stops at one without a value, an explicit strategy refuses, says that it
found a counterexample it could not confirm, and names the error. `auto` runs
Core. A wrong trace can end in the same refusal, when a wrong state has no
value for an expression that replay reads. It is never reported as a
violation. Tests:
`crates/dive-api/tests/symbolic_replay_no_value.rs`.

The entry covers only a walked `\A` that an element with a value makes FALSE:
in an action, in `Init`, or in an action inside `ENABLED`, which TLC and dive
walk in an invariant too. When no element with a value decides the quantifier,
or one without a value comes before the FALSE one, the symbolic strategies
report TLC's error or refuse. A walked `\E` gives a step for each element,
so TLC and dive read them all. Once every variable is assigned, and in an
invariant outside `ENABLED`, TLC reads both quantifiers from first to last, as
dive does.

Corpus: `symbolic-quantifier-decided`, whose goldens hold TLC's results.
`Forall`, `Middle` and `Written` differ; the other models are controls. Core
agrees with TLC on all of them. `conformance/expected-divergences.toml`
registers the three in both profiles.
Tests:
`crates/dive-api/tests/symbolic_quantifier_decided.rs`. See
[the user explanation](tlc-differences.md#d-083-a-walked-universal-guard-that-one-element-makes-false).

## D-074 Initial function guard errors

For `Before.cfg`, `Direct.cfg`, `Finite.cfg` and `EagerUnion.cfg` in
`indexed-init-guard/specifications/PartialInit`, both profiles
report division by zero during initial state generation. TLC's diagnostic
pass reports `TLC_FINGERPRINT_EXCEPTION` (2147). Core reports
`TLC_NESTED_EXPRESSION` (2103) and leaves `tlc.verified` false. The only
registered difference is that class pair. The exit code is 75, with zero
states generated and depth zero. See `conformance/expected-divergences.toml`
and `crates/dive-api/tests/replaced_guard.rs`.

## D-082 Questions about sets too large to build

TLC compares a set with `{}`, counts it, quantifies over it or chooses from it
by building it, and stops with exit 75 (10 in an `ASSUME`) at 1,000,000
elements (`-maxSetSize`). In both profiles Core builds a set of up to 2^24
elements, or 2^28 numbers or other scalars that a filter or map keeps.
Past that it goes through the elements one at a time and keeps none. A
question is answered from part of the set only after 1,000,000 of its elements,
so a set that TLC can build is always evaluated whole, and an error of a
filter's predicate on any element is reported. `S \subseteq T` ends at the
first element outside `T`, as in TLC. `Big # {}` is TRUE after
1,000,000 elements, where TLC reports an error. The predicate is then not
evaluated on the later elements, so an error it would raise there is not
reported. Only a set of functions, records, tuples or subsets, an interval, or
a filter of one of these is treated this way; a large union, intersection or
difference is refused by name, except a `\cup` on the left of `\subseteq`. The counts are the same on every machine. The memory limit
(`--max-memory`, by default half of physical memory) never changes an answer: a
run that needs a larger set ends as `stopped`, exit 5. A set that must be built,
such as a state value, is refused by name.
Corpus: `large-set-questions` `LargeSetAssume`; tests:
`crates/dive-core/src/eval_large_tests.rs` and
`crates/dive-api/tests/startup_large_set.rs`. See
[the user explanation](tlc-differences.md#d-082-questions-about-sets-too-large-to-build).

## D-076: Two faults, one in a temporal property

A model can have two faults: a temporal property or a fairness condition that
has no value in some state, and a deadlock, a violated property or a failed
`ASSUME`. TLC evaluates
the constant parts of a property before any `ASSUME`, its state predicates on
the initial states, and the operands of `[]<>`, `<>[]` and fairness when it
expands each state, so it often reports the evaluation error first. Core and
symbolic checking can report the other fault. Both faults are in the model,
and which one a tool reports first follows its search order.

The divergence applies in both profiles. TLC reports the evaluation error of the
property or fairness condition, and dive reports one of these real faults:

- a deadlock, or a violation of an invariant or a property, with a trace that
  independent replay confirms;
- a failed `ASSUME` (exit 10). It has no trace. Evaluating the assumption
  confirms it.

It never covers a success, a refusal, an internal error (exit 4), or a fault
that this check does not confirm. Each of those, where TLC reports the
evaluation error, is a defect or an unsupported case under its own name.

| Model in `temporal-fault-order` | TLC | Core | Symbolic |
|---|---|---|---|
| `FaultDeadlock` | 2179 from `P` on `x = 0`, exit 255 | deadlock, exit 11 | the same as Core |
| `FaultInvariant` | 2179 from `P` on `x = 0`, exit 255 | `Inv` violated, exit 12 | the same as Core |
| `FaultProperty` | 2179 from `P` on `x = 1`, exit 255 | `V` violated, exit 13 | the same as Core |
| `FaultFairness` | 1000 from `SF_x(x' # x /\ Next)` on `x = 0`, exit 255 | `V` violated, exit 13 | the same as Core |
| `FaultInitialInvariant` | 1000 from `P` on `x = 0`, exit 255 | `Inv` violated, exit 12 | TLC's error and the violating state, exit 255 |
| `FaultAssumption` | 1000 from a constant part of `P`, exit 255 | `ASSUME` false, exit 10 | refused |

In `FaultFairness` the fairness condition is `SF_x(x' # x /\ Next)`. TLC decides
`ENABLED` of that action from left to right and reads `x'` before `Next` gives
it a value. With `Next /\ x' # x` TLC has no error. When no safety property is
violated, dive refuses the model by name (`ENABLED of an action that reads x'
before it gives x' a value`).

The two faults can be in one property. In `LaterTableauNextError` of
`next-error-temporal`, `<>(1 \div x = 1)` has no value on `x = 0`, and the
behavior that stays at `x = 3` violates it. TLC reports the first and exits 255.
`--strategy symbolic-path`, when its bound ends before `Next` fails on `x = 0`,
reports the second and exits 13.

TLC reads the predicates of a property on an initial state in the order of its
tableau construction. Symbolic checking does not follow that order. It reports
TLC's error there when every order meets it, and otherwise the other fault, as
for `<>(x = 0) \/ 1 \div x = 1` from `x = 0`. TLC exits 75 when it meets errors
on two initial states, and so does symbolic checking. Once one state has the error in every
order, dive reads the others in TLC's order, as for `(1 \div 0 = x) ~> (x = 0)`
from `x \in 0..1`, where TLC reads the left side first. In a formula with
several nested `[]`, `<>` and `~>`, TLC's order can differ from dive's, and one
of them then exits 75 and the other 255. The harness keeps no golden for
exit 75. With more than 65,536 initial states, and in a model with effects,
dive reports the other fault. It also reports the violation of an initial state
when `Init` reads strings, model values or records, because TLC's order of
those names decides which initial state comes first (D-010).
`crates/dive-api/tests/symbolic_startup.rs` covers TLC's error, exit 75 on two
states, and the other fault where the order decides. Core reports TLC's error
there only for `<>S`, with the violating state when an invariant also fails on an
initial state (`temporal-init-error-order`). When a property has no value on two
initial states, Core reports the first error with its state and exits 255. When
TLC's order of names decides the place of an initial violation, Core reports
the ending of its own search. `--compat=tlc` refuses both by name.
See [the user explanation](tlc-differences.md#d-076-two-faults-one-in-a-temporal-property).

## D-079: A function built inside a cached argument

TLC evaluates the function of an action `f[a]` lazily and enumerates the body
of a function it has not built yet. An operator argument is a cached lazy
value, so a comparison of the argument builds the function in place, and a
later application reads one Boolean:

```tla
Use(r) == r = r /\ r.a[1]
Next == Use([a |-> [k \in {1, 2} |-> k = k \/ x = x]]) /\ x' = 1 - x
```

Core enumerates the body whatever was read before. With TLC's lazy-value cache
off (`-Dtlc2.value.impl.LazyValue.off=true`), TLC gives Core's count. Following
the cache would mean tracking which values an earlier conjunct built, as in
D-047.

| Model | TLC generated | Core generated | Distinct | Depth |
|---|---:|---:|---:|---:|
| `selected-function-action/specifications/SelectedFunction/BuiltArgument.cfg` | 3 | 5 | 2 | 2 |

Only the generated count changes, in both profiles. See
[the user explanation](tlc-differences.md#d-079-a-function-built-inside-a-cached-argument).

## D-087: Temporal properties after the whole search

`symbolic` and `compiled` decide a temporal property on the graph of all
reached states, so they do not start before the search has ended without a
violation. TLC also checks the steps found so far. In
`temporal-after-search`, `Deadlock.cfg` ends with the temporal violation in TLC
(exit 12) and with the deadlock in these strategies (exit 11). `Alone.cfg` is
the same model without the deadlock check, where both report the property. A
model that passes has no violation of either kind. See
[the user explanation](tlc-differences.md#d-087-temporal-properties-after-the-whole-search).

## D-088: Actions held in a record or tuple

TLC builds the value of a record, tuple or function before it selects a part.
That fails where the part is an action that primes a variable with no value
yet, and the check stops with exit 255 (#2605).

Under `ENABLED`, the default profile looks for the expression that the
constructor holds there (`selected.rs` in the evaluator and `compile_select.rs`
in Core, as for D-080) and searches it as the action. The other parts of the
constructor are evaluated for their errors, except an action among them, which
nothing asks for. `EXCEPT` can put an action in an entry that the value has.
The rule holds in temporal properties, invariants and action properties.
`--compat=tlc` ends an invariant with TLC's error and refuses a temporal
property by name. The symbolic strategies refuse the formula in both profiles.
See
[the user explanation](tlc-differences.md#d-088-actions-held-in-a-record-or-tuple).

## D-080: EXCEPT of a function applied as an action

TLC keeps `[f EXCEPT ![i] = v]` as the unbuilt `f` with a pending update. When
it enumerates the body as an action it does not apply the update
(`Tool.getFcnContext`), so `[[k \in {1, 2} |-> TRUE] EXCEPT ![1] = FALSE][1]`
holds there and is `FALSE` everywhere else. TLC can then reach states that the
specification does not allow. Core and trace replay read the updated entry in
both profiles.

| Model | TLC generated | Core generated | Distinct | Depth |
|---|---:|---:|---:|---:|
| `selected-function-action/specifications/SelectedFunction/ExceptApplied.cfg` | 5 | 3 | 2 | 2 |

The registered model reaches the same states through its other disjunct.
Without that disjunct TLC finds 2 distinct states and Core 1. An update of
another index changes nothing: both enumerate the body. Tests:
`crates/dive-api/tests/core_selected_function.rs`,
`crates/dive-trace/tests/applied_except.rs`. See
[the user explanation](tlc-differences.md#d-080-except-of-a-function-applied-as-an-action).

## D-081 Primed arguments under ENABLED in a renamed instance

`ENABLED` binds the primed variables of its action. In a module instantiated
with `v <- x` those are the module's own, and the substitution applies only
to the unprimed `v`. An expression that the module passes to an operator of
its own that applies `ENABLED` to the parameter is part of that action, so its
`v'` is the same variable. TLC evaluates the argument in the context it was
passed in, which still maps `v` to `x`, and treats the two as unrelated
(#2535). `Renamed` and `SameName` in `instance-enabled-argument` differ only
in the renaming, and TLC's answers differ. The same happens when the module
passes its variable and the operator primes it, as in `Both(v)` with
`Both(p) == ENABLED (p' = 0 /\ v' = 1)` (#2723): `RenamedNamed` and
`SameNameNamed`.

TLC also keeps the value of a captured `v'`, in a `LET` value or an argument,
from the first value it tries for `v'` in such an instance, because its cache
compares the variables of the root module only (#2611). `ENABLED (v' \in 0..2 /\
v' # z)` with `z == v'` is then true. The default profile compares the
instance's own variables too and reads `z` again for each value, as Core does
for the closed actions of D-027. `Captured` in the same corpus shows it.

`WF_v(A)` and `SF_v(A)` contain `ENABLED <<A>>_v`, so they differ in the same
way:
with `Act(e) == v' \in 0..2 /\ w' \in 0..2 /\ v' # e`, `WF_v(Act(v'))` holds in dive and is violated in TLC.

The default profile brings each captured context inside the `ENABLED` when it
is entered (`dive_eval::enabled_scope`). When the substitutions around the
argument and around the `ENABLED` differ only in constants and in variables
mapped to the same name, its primed variables are the instance's own.
Otherwise the argument comes from another module level. An `ENABLED` whose
primed variables are all of one level is decided. With those of two levels the
search takes them as unrelated unknowns. If it finds no step, there is none
when two of them are one variable either. If it finds a step that gives such
two one value, the `ENABLED` is true either way. Otherwise it is refused by
name. So are action composition inside such an `ENABLED` and a configuration
that binds a name to a definition that reads variables. The rule applies to every
specification with an `INSTANCE` that binds a variable to anything but the
variable of the same name: another variable, a constant or an expression
(#2845). The liveness checker and the trace
validator use the same evaluator. A claimed deadlock is no `ENABLED`: the
validator looks for a step of the root module's variables. Core's compiled
invariants, guards and constraints answer an `ENABLED` in a renamed instance
that is closed in its module and reads variables mapped to different root
variables (D-027). They refuse the rest, and all of them in the TLC profile.

The symbolic strategies answer an `ENABLED`, `WF` or `SF` when each primed
variable stays an unknown of its own once the instance is written out, as in
the invariant `I!Can(x' = x)` with `Can(A) == ENABLED A`. In a temporal property
they refuse a question with a part from outside the instance that reads the next
state. If every part that reads it is written in the instance, or in one entered
from it, they also answer where writing the instance out would merge two
unknowns or turn one into an expression: they then give the instance variables
of its own. They refuse everything else by name, also where Core finds that both
readings give one answer. With `--compat=tlc` they answer such a question in a
temporal property only when it gives no name to anything that reads the next
state, and it either reads no name given outside it, or is given nothing that
reads the next state and primes only names or only variables. `Both(v)` above
primes both and is refused. A question that primes a name is also refused when a
`LET` around it names a state value, as in
`LET s == v IN ENABLED (p' = 0 /\ s' = 1)`, and so is an action that `ENABLED`
reads through a `LET` value.

`--compat=tlc` keeps TLC's answer or refuses: the planner and the trace validator
bind the `LET` values of a state formula under `[]<>` as they do those of a
temporal formula. Where such a value is an action, Core answers only if the
instance binds its variables to different variables, no name is primed, no
argument reads the next state, and the `ENABLED` itself primes none of the
variables that the value primes. It refuses the others by name. Inside a `LET`
that names a state value, it also refuses an `ENABLED` that primes any name once
its definitions, arguments, passed operators and nested instances are followed.
See
[the user explanation](tlc-differences.md#d-081-primed-arguments-under-enabled-in-a-renamed-instance).
