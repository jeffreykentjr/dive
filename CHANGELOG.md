# Changelog

Notable user-facing changes are recorded here. Pre-release development entries
are in git history.

## Unreleased

- `dive validate-trace` accepts an action-property violation under a `VIEW` whose last state fails an invariant when an earlier state of the trace has the same `VIEW` value: the search does not check invariants on a state whose `VIEW` value it has already recorded. It rejected the trace, which `dive check` reports and TLC agrees with. When no earlier state shares the `VIEW` value, it reports the trace as undecided instead of invalid.
- `dive check --strategy symbolic --property-proof NAME` now checks every other configured invariant on the set it proved for `NAME`. It reported `inductive-safety` for `NAME` while another invariant could fail, where `dive check` reports the violation. An invariant the set implies is listed in `implied_invariants`; one it does not, or whose reading refuses, is listed in `unchecked_invariants` with its reason, and the run ends `unsupported` (exit code 3). See [Prove one invariant](docs/user/symbolic.md#prove-one-invariant).
- `dive check` proves a temporal property's `VIEW` certificate in a few evaluations when the `VIEW` reads a large function-valued variable whole or one argument of it. A `VIEW` over a 16,000-entry function took 17 seconds and now takes under a tenth of a second; the set of models it certifies is unchanged.
- `dive check` reports a violation under a certified `VIEW` when a property's `<<A>>_v` reads data the `VIEW` drops in `v` but `A` is false on those steps, with a loop that closes on the `VIEW`. It refused with a temporal validation failure.
- `dive check` no longer reports success for an action property `[][A]_v` under a `VIEW` that drops data `A` reads. With no other temporal property, the search checked `A` only on the steps out of the states the `VIEW` keeps, as TLC does, so `[][c' # 0]_vars` held although the step out of `c = 2` violates it. Such a success is now checked on the full state space, in both profiles, with `view_liveness` naming the action property; a violation found under the `VIEW` is reported as before ([D-058](docs/tlc-differences.md#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)).
- `dive check` no longer reports success for an action property `[][A]_v` under a `VIEW` that drops data `A` reads. With no other temporal property, the search checked `A` only on the steps out of the states the `VIEW` keeps, as TLC does, so `[][c' # 0]_vars` held although the step out of `c = 2` violates it. Such a success now stands only when dive proves that `A` reads no data the `VIEW` drops; otherwise it is checked on the full state space, in both profiles, with `view_liveness` giving the reason (with `--checkpoint` or `--recover` it is refused by name). A violation found under the `VIEW` is reported as before ([D-058](docs/tlc-differences.md#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)).
- `dive check` checks a temporal property on the full state space when it cannot prove that the configuration's `VIEW` keeps the property's answer, in both profiles, and reports `view_liveness` as `{"effective": "concrete", "uncertified": <reason>}`. It refused with `temporal properties with a VIEW whose classes may differ`. TLC checks only the states its `VIEW` keeps and can miss or invent a violation there; the counts are now the full state space's ([D-058](docs/tlc-differences.md#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)). When the full state space does not finish within the run's budget or `--max-states` (1,000,000 distinct states by default), the check still refuses by name.
- `dive check` checks a temporal property under a `VIEW` when two steps from one class into another differ on a temporal action, such as whether a fairness action `A` is taken, by giving each step its own truth values. It refused with `two steps between the same VIEW classes differ in a temporal action`. A property that holds is reported with TLC's counts, and a violation with a counterexample of actual steps, each agreeing with the step it stands for. TLC labels two classes by the first step it generates between them, so `liveness-quotient-primary` `ViewTwinTargets/Forward.cfg` is a violation where TLC reports success ([D-059](docs/tlc-differences.md#d-059-liveness-under-a-view-whose-steps-into-one-class-differ)). See [temporal properties with a VIEW](docs/user/temporal.md#temporal-properties-with-a-view).
- `dive check --action-composition=tlc`, and its `-Dtlc2.tool.impl.Tool.cdot=true` spelling, run `A \cdot B` with its TLA+ meaning, as the default profile does, and report `options.action_composition` as `tla` with `options.action_composition_requested` as `tlc`. They refused with `--action-composition=tlc under the core engine`. TLC's intermediate states are not counted as generated. `--compat=tlc --action-composition=tla` also checks temporal properties now; it refused with `evaluation options other than the profile defaults`. The Examples `FiniteMonotonic/MCCRDT` and `MCReplicatedLog` now hold `Convergence` in the TLC profile with TLC's distinct states and depth. See [compat gaps](docs/tlc-differences.md#compat-gaps).
- `dive check --compat=tlc` checks a temporal property with `SYMMETRY` on the unreduced state space, as the default profile does, and reports `options.symmetry_liveness` as `unreduced`. It refused with `SYMMETRY <name>`, because the profile asked for TLC's symmetry-reduced liveness checking, which can miss or invent violations. The counts are those of TLC run without `SYMMETRY`. An explicit `--symmetry-liveness=tlc` still refuses by name. The Examples `KeyValueStore/MCKVsnap` now holds `Termination` in the TLC profile. See [compat gaps](docs/tlc-differences.md#compat-gaps).
- `dive simulate` runs specs that stop themselves, such as the Examples `SmokeEWD998`'s `StopAfter` constraint. `TLCGet("diameter")` is the trace's number in the seeded run, `TLCSet("exit", TRUE)` stops the run and reports `stopped` (exit 5) with the trace number, and `TLCGet("duration")` is read where it only chooses when to stop, the condition of `TLCSet("exit", ...)`. They refused with `native finite mode TLCGet/TLCSet host access`. `SmokeEWD998` now reports the validated initial-state violation of `TDSpec` (2108) that TLC's `-simulate` does not check ([D-036](docs/tlc-differences.md#d-036-simulation-checks-implied-initial-properties), [D-057](docs/tlc-differences.md#d-057-stop-requests-in-simulation)).
- `dive check --compat=tlc` runs `x' \in S` over a lazily represented set, such as `[a : S] \cup [a : T]` or one built in an operator, `LET` or start-up value, by enumerating the normalized set, as the default profile does. It refused when TLC's enumeration could repeat an element or list them out of order, because which one TLC walks depends on the set object's history; the states generated can now be lower than TLC's there. SlidingPuzzles, MCLeastCircularSubstring and MCBinarySearch now agree with TLC in the TLC profile. See [compat gaps](docs/tlc-differences.md#compat-gaps).
- `dive validate-trace` and `dive check`'s independent validation evaluate an `Init` that assigns a variable inside an operator argument, such as `Set(LAMBDA v : x = v)` with `Set(P(_)) == P(1)`, or a named or `LET` operator passed the same way. They rejected every word with `independent Init source evaluation fails: TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`, so the violation was reported as unsupported.
- `dive check --strategy ...` exits with Core's code for each outcome, under the same `--exit-codes native|tlc` convention, which the strategies now accept: 12 for an invariant violation (10 native), 11 for a deadlock, 3 for a refusal or an inconclusive proof, 4 for an internal error and 5 for a stop or interrupt. They exited 1, 1, 2, 3 and 4. `dive_api::symbolic::ExitStatus` gives the same codes to library callers. See [exit codes](docs/user/symbolic.md#exit-codes).
- The symbolic strategies read a state-dependent function application such as `IF x < 2 THEN f[x] = 0 ELSE TRUE`, where `x` can take a value outside `DOMAIN f`, as `dive check` does: an index value outside the domain refuses only where TLC would apply the function there in a checked state. They refused the whole read with `index outside finite function domain`. An unguarded read at a reached index outside the domain is still refused by that name. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The symbolic search, `auto`, rechecks, `--prove-inductive`, named induction and `--property-proof` answer a model whose `CHOOSE` has no witness, or whose partial operator fails, only in states they never reach or reason about, as `--strategy symbolic-path` already did. They refused it wherever the operator could fail in a legal state. A reached state that hits the operator is still refused by its name, and `auto` hands that model to Core, which reports the evaluation error. `--strategy compiled` refuses a model with such an operator with `compiled search with a partial operator that can fail:` and its reason, and `auto` takes the diagram search. See [reached states](docs/user/symbolic.md#partial-operators-in-reached-states).
- `--strategy symbolic-path` answers a model whose `CHOOSE` has no witness, or whose partial operator fails, only in states no execution reaches, such as a choice of the one lit flag where no execution turns every flag off. It refused the model with `CHOOSE with no element satisfying its predicate` or the operator's reason. A state on a checked layer or in the induction chain that reaches the failure is still refused by that name. See [bounded paths](docs/user/symbolic.md#bounded-paths-and-k-induction).
- `dive check` reports a temporal property that every behavior violates, such as the constant-FALSE `\E i \in {} : []TRUE`, as TLC does: it stops at the first expanded state and reports the violation (2116) with a one-state `bad-prefix` counterexample and TLC's counts there, exit 12 under the TLC exit convention. It explored the whole graph and reported a lasso, exit 13, with different counts. The same holds for forms such as `~<>TRUE` and `[](\E i \in {} : <>TRUE)`, and alongside properties that are only invariants or actions. A fair specification or several temporal properties keep the lasso. See [final checking](docs/user/temporal.md#final-checking-in-the-tlc-profile).
- `dive check` stops a safety-only temporal property, such as `[](x = 1 => [](x = 1))`, once the explored graph holds a prefix that no behavior can extend to satisfy it and the states at that prefix's depth have been expanded, so a deadlock or invariant violation there is still reported first, and reports that shortest prefix as a `bad-prefix` counterexample (2116, exit 12 under the TLC exit convention) once the trace validator refutes it. It explored the whole graph and reported a lasso, exit 13. TLC also ends with a finite trace, but at its own bookkeeping point, so the trace length and, on large models, the counts can differ ([D-055](docs/divergences.md#d-055-early-stop-on-a-safety-only-property)), in both profiles. See [final checking](docs/user/temporal.md#final-checking-in-the-tlc-profile).
- `dive check` reports an empty bounded `\A` property, such as `\A i \in 1..0 : []<>(x = i)`, as TLC's start-up tautology with verdict `evaluation-error`, as for other tautologies. It was labelled `model-error`.
- The symbolic strategies evaluate `CHOOSE x \in S : P` over integers, Booleans, strings or model values, such as APCat's `CHOOSE d \in {"left", "right"} : d /= direction`, as the least member in `dive check`'s value order that satisfies `P`. They refused it with `quantifier Choose`. A state with no witness is refused unless the assignment's path condition rules it out, and so is a choice between names under `DIVE_COMPAT=tlc`. See [symbolic checking](docs/user/symbolic.md#what-is-refused-by-name).
- `dive check` reports a `--time-limit` that runs out while checking a temporal property sets up its native source rows during graph capture as the time stop it is: `stopped`, exit 5 in both exit conventions, with the actual capture statistics. It reported a resource limit (`DIVE-L0034`, "native source-row allocation or evaluation resources") or, less often, an internal error ("non-budget capture stop").
- `dive check` reports an error while evaluating an invariant on a state that holds a function, sequence or record of functions, such as `f[x]` with `x` outside `DOMAIN f`, as TLC does: error 2111, exit 76, with a counterexample the independent trace validator checks. Core found the error but ended `unsupported` with `ordered prefix requires bounded complete scalar states or invariant record fields`. A state holding a set or a big integer still refuses by name. See [named invariant errors](docs/user/reports-and-errors.md#named-invariant-errors).
- `dive check` reports TLC's start-up error for a temporal property that is a tautology, such as `([]<>Bad) => TRUE`: `TLC_LIVE_FORMULA_TAUTOLOGY` (2253), exit 77 under the TLC exit convention, before any `ASSUME`, `Init` or invariant is evaluated, as TLC does. Core found the tautology but refused with `a temporal validation failure (core): its report is not implemented on Core`. A property whose conversion prints or fails, and `--lncheck final --lasso short`, still refuse by name.
- A `dive check` counterexample for an invariant that fails to evaluate, where TLC's later diagnostic replay decides another class such as `TLC_NESTED_EXPRESSION` (2103, exit 75), now ends with the named `invariant-error` ending and validates with `dive validate-trace`. It ended with an anonymous `GENERAL` error that the validator rejected. When a fresh replay of the word reproduces TLC's class, the report marks it verified; otherwise the class stays unverified with a note, and a word the validator cannot check is withheld.
- A `dive check` counterexample for an invariant that fails to evaluate, where TLC's later diagnostic replay decides another class such as `TLC_NESTED_EXPRESSION` (2103, exit 75), now ends with the named `invariant-error` ending and validates with `dive validate-trace`. It ended with an anonymous `GENERAL` error that the validator rejected. The class stays unverified; a word the validator cannot check is withheld, with the reason in the notes.
- `dive check` computes `Cardinality` of a set of functions, records, tuples or subsets from the sizes of its operands, without building the set. `Cardinality([1..64 -> BOOLEAN])` aborted the process after a 4 GB allocation; it is now exactly 2^64 in the default profile. Under `--compat=tlc` sizes up to 2^31 - 1 are computed the same way and larger ones refuse by name.
- The symbolic strategies apply a function to an index that depends on the state, such as APMissionariesAndCannibals' `who_is_on_bank[bank_of_boat]` or `load[boat]`, by reading `f[k]` under each value `k` the index can take. They refused it with `symbolic function index or binder element`. An index that can leave the domain is refused with `index outside finite function domain`. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic export names the syntax or semantic error behind a refused module, with its file, line and code, as `dive check` does: for `(0 - N) * 2 \div 2`, the precedence conflict between `*` and `\div` (`DIVE-S0012`). It reported only `semantic analysis: []`.
- `dive check` runs an action that is a `LET` operator applied with constant arguments, such as `LET Step(d) == x' = x + d IN Step(1) \/ Step(2)`, which TLC splits into one action per application. Core refused such a model with `a role inside a LET or LAMBDA`. The operator's body reads the bound variables, `LET` values and other `LET` operators around it as TLC does.
- `dive check` accepts an interval whose ends lie past about ±2^60, such as `x \in 0..(2^64)`, `Cardinality(1..10^40)` or `C..C+2` for a configured `C = 9223372036854775808`. It refused them with `an interval bound outside the core's 61-bit range`. Membership, `Cardinality`, and equality or subset with another interval, `Nat` or `Int` are decided from the ends without enumerating the interval, for intervals of small integers too, so `Cardinality(0..2^59)` and `(0..2^40) = (0..2^40)` no longer refuse with `materializing a set of more than 2^24 elements`. Over an interval of more than 2^31 - 1 elements, dive's enumeration limit, `{y \in S : P}` refuses by name and `CHOOSE` tries at most 2^31 - 1 candidates before refusing, instead of running without bound. `--compat=tlc` keeps TLC's overflow errors.
- `Cardinality` of a set of 2^63 or more elements is exact. It returned 2^63 - 1, so `Cardinality(1..2^63) = 2^63 - 1` held and the independent trace validator rejected a correct counterexample.
- Semantic analysis, lowering and the symbolic export's binding run on a stack large enough for the deepest expression the parser accepts, so a long chain of infix `/\` (about 1000 to 2048 levels) no longer overflows the stack of `dive analyze`, `dive check --strategy symbolic` or a library caller's thread. A deeper tree is still refused with `DIVE-S0040`.
- `dive check` binds a model whose modules instance one another in a deep chain while extending a module that declares a constant, such as `Top -> M1 -> ... -> M30` each with `EXTENDS Base`. Start-up time and memory grew about threefold per level, and 30 levels ran out of memory; they now grow linearly.
- `dive check` decides membership in a set of functions whose range is a filter of `Nat` or `Int`, such as `c \in [S -> {n \in Nat : n <= 5}]`, in invariants and actions, testing each value against the filter as TLC does. It refused such an invariant with `attempted to enumerate an infinite set`, although the same test in an `ASSUME` was decided.
- The symbolic strategies read `!.f` on a record in an `EXCEPT` path, as in `[can EXCEPT !.black = @ + 1, !.white = @ - 2]`, for each record alternative. They refused it with `EXCEPT through a nonfunction`. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies accept `EXCEPT` with several clauses, such as DieHarder's `[contents EXCEPT ![j] = @ - amount, ![k] = @ + amount]`, applying them in order as `[[f EXCEPT !p = a] EXCEPT !q = b]` does. They refused it with `multiple EXCEPT clauses`. See the [symbolic preview](docs/developer/symbolic-preview.md).
- The symbolic strategies read constant sets whose members are sets, such as APSpanTree's `Edges == {{"n1", "n2"}, {"n2", "n3"}}` and APCigaretteSmokers' `{Ingredients \ {i} : i \in Ingredients}`, from the model or a configured value. A bound element is the set itself, and `{m, n} \in Edges` tests a set against the family. They refused these as `expected a ground model value`, `set of nonscalars` or `set map of compound values`. A member set that depends on the state is refused by name. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The symbolic strategies apply a `LET` operator with parameters, such as CRDT's `LET Max(a, b) == IF a > b THEN a ELSE b IN ...`, in its own frame as a top-level operator. They refused it with `non-value or recursive LET`. One that reads a name of the enclosing frame is refused as `captured local`, and a recursive one is still refused. See the [symbolic preview](docs/developer/symbolic-preview.md).
- The symbolic strategies apply a `LET` operator with parameters, such as CRDT's `LET Max(a, b) == IF a > b THEN a ELSE b IN ...`, in its own frame as a top-level operator. They refused it with `non-value or recursive LET`. One that reads a name of the enclosing frame is refused as `captured local`, one that reads the `@` of an enclosing `EXCEPT` update as `@ outside the frame of its EXCEPT update`, and a recursive one is still refused. See the [symbolic preview](docs/developer/symbolic-preview.md).
- The symbolic strategies decide `f \in [S -> Nat]` and `f \in [S -> Int]`, such as APSpanTree's `dist \in [Nodes -> Nat]`, by evaluating `S` and deciding each value, as they decide `x \in Nat`. They refused these as `IR standard operator NaturalsNat` or `NaturalsInt`. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The symbolic strategies now accept guards that join tests over the current state with `/\`, `=>`, `<=>` and bounded `\A`, also as an arm of a state-level disjunction, as in the German protocol's `curCmd = "ReqE" \/ (curCmd = "ReqS" /\ exGntd = TRUE)` and `\A j \in NODE : cache[j] # "E" /\ chan2[j] # "GntE"`, applications of a Boolean state function such as `active[i]`, and disjunctions of three or more arms such as EWD840's `~ active[i] \/ color[i] = "black" \/ tcolor = "black"`. They refused them as `unsupported action guard: Junction`, `Quant`, `Implies` or `FcnApply`. TLC follows such a guard along one path, so the counts match Core's. See the [symbolic preview](docs/developer/symbolic-preview.md).
- The symbolic strategies now evaluate `A <=> B`, and accept `A <=> B` and `A => B` as action guards, as in `curCmd = "ReqE" => shrSet = {}`, with TLC's counts. They refused `<=>` with `IR expression Equiv` and an implication guard with `unsupported action guard: Implies`. An implication whose conclusion TLC would walk as an action, such as a disjunction or an assignment, is still refused by name. See the [symbolic preview](docs/developer/symbolic-preview.md).
- `dive validate-trace` accepts TLC's action-property counterexample into a state it had already recorded, when an invariant that reads `TLCGet("level")` is false, errors or is not a Boolean there at the trace's level. TLC does not check invariants on a recorded state; the validator now proves by breadth-first search that the state was recorded at an earlier level and that the invariants held there, and still rejects a trace whose last state is new at that level. See [trace validation](docs/user/traces.md).
- The symbolic strategies read a constant that every instance substitutes by the same closed constant-level expression, such as `Buffer == INSTANCE RingBuffer WITH Values <- Int` in the Disruptor examples, as that expression. They refused every role under it with `unsupported captured role`. `x \in Int` and `x \in Nat` are decided for integer values, and enumerating either set is refused by name. See the [symbolic preview](docs/developer/symbolic-preview.md).
- `dive check --strategy symbolic` and the other bit-level symbolic strategies now accept `x \in [S -> T]` in `Init` for a constant domain and a set of scalars, such as `c \in [Node -> 0..M-1]`. They refused it with `Init choice over a non-atomic set`. Each function is one initial witness, as in TLC and Core. A codomain of sets, records or functions is refused with `Init choice over a function set with a non-atomic codomain`. See [symbolic checking](docs/user/symbolic.md).
- The symbolic strategies now accept a type invariant whose bound reads a variable bounded before it, such as `n \in 0..N /\ m \in 0..n` or nbacg_guer01's `nRcvdYes \in [Proc -> 0..(nSntYes + nSntYesF)]`. They refused it with `unbound state read in Init or layout`. The layout holds the bound's values for every value of the earlier variables, and the type invariant is still checked as an invariant. Intervals whose ends depend on the state, such as `0..n`, are now evaluated in invariants and actions instead of refused. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The bit-level symbolic strategies (`symbolic`, `symbolic-path` and the others built on them) now evaluate unary minus and `\div`, which they refused as `IR standard operator NaturalsNeg` and `NaturalsDiv`. They give `dive check`'s values: exact past 64 bits in the default profile, floor division for a divisor of either sign, and under `DIVE_COMPAT=tlc` TLC's 32-bit results, including its `Naturals` division. A divisor that can be zero is refused as `division by zero`. See [symbolic checking](docs/user/symbolic.md).
- The bit-level symbolic strategies (`symbolic`, `symbolic-path` and the others built on them) now evaluate unary minus and `\div`, which they refused as `IR standard operator NaturalsNeg` and `NaturalsDiv`. They give `dive check`'s values: exact past 64 bits in the default profile, floor division for a divisor of either sign, and under `DIVE_COMPAT=tlc` TLC's 32-bit results, including its `Naturals` division. A divisor that can be zero is refused as `division by zero`. An `Integers` comparison such as `x < 2` now works as an action guard, as the `Naturals` one did; it was refused as `nondeterministic standard action guard`. See [symbolic checking](docs/user/symbolic.md).
- The symbolic strategies now read `DOMAIN`: a function's domain, a record's field names, and `1..Len(s)` of a tuple or sequence in each state, so `ToSet(s) == {s[i] : i \in DOMAIN s}` over a sequence that depends on the state is answered, as in ReadersWriters. They refused it with `unsupported builtin Domain`. `SelectSeq` over such a sequence is answered with a test that does not read the state. A set map or filter now reads its body only for the members its domain holds. `DOMAIN` of a value that is not a function and a `SelectSeq` test that reads the state are refused by name. See the [symbolic guide](docs/user/symbolic.md).
- `--strategy symbolic-path` without a layout invariant now lays out a variable or function cell of sequences as a length and one field per position, so FIFO channels such as LamportMutex's `network` stay small as their queues grow. It refused them with `inferred layout exceeds 256 alternatives at one field`. A partial operator such as `Head` is refused by name only when a reached state takes the bad branch. In an action, that state's own invariant violation is still reported first. See the [symbolic guide](docs/user/symbolic.md#bounded-paths-and-k-induction).
- The bit-level symbolic strategies now accept a `\A` or `\E` guard in an action whose body is not a single comparison, such as `\A q \in Proc \ {p} : beats(p, q)` in LamportMutex. They refused it with `unsupported action guard: Quant`, or with `choice without assignment in action guard` for `\E`. They now walk it as TLC does, so the generated counts match. A state-level disjunction behind an operator, such as `beats(p, q)`, is now split into its arms as it is when written in place, and a disjunct may be a comparison like `<` or a conjunction of guards. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies now read a partial operator (`Head`, `Tail`, `SubSeq`, `%`, record field selection, function application) only where TLC does: after the conjuncts to its left, inside the enclosing `IF` branch, after the premise of `=>` and under its binding. They refused it wherever any alternative was bad, even behind a guard such as `s # <<>>`. An error TLC can reach is still refused by name. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read `Append`, `Len`, `Head`, `Tail`, `SubSeq`, `\o` and `SelectSeq` on sequences the layout bounds, where they refused them as `IR standard operator Sequences*`. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read tuples of scalars, `S \X T` and `t[i]`, where they refused them as `IR expression Tuple` and `IR expression Cartesian`. A tuple compared with a function or record is refused by name. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read records whose fields are functions or sets, such as the Disruptor ring buffer `[slots : [0..3 -> V], readers : [0..3 -> SUBSET R]]`, with `r.f`, `[r EXCEPT !.slots[i] = v]`, equality and membership. Such a record is the function on its field names, so it equals `[f \in {"readers", "slots"} |-> ...]`, and counterexamples write it as a record. They refused it with `record fields must have finite scalar values`. A set of such records, a function applied to one and a comparison with a record of scalars are refused by name. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read `EXCEPT` with several clauses, each applied to the result of the ones before it, and `!.f` on a record, as in `[can EXCEPT !.black = @ + 1, !.white = @ - 2]`. They refused these as `multiple EXCEPT clauses` and `EXCEPT through a nonfunction`. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read records whose fields are functions or sets, such as the Disruptor ring buffer `[slots : [0..3 -> V], readers : [0..3 -> SUBSET R]]`, with `r.f`, `[r EXCEPT !.slots[i] = v]`, equality and membership. Such a record is the function on its field names, so it equals `[f \in {"readers", "slots"} |-> ...]`, and counterexamples write it as a record. A record with a Boolean field, such as CigaretteSmokers' `[smoking |-> {r} \cup dealer = Ingredients]`, is read too. They refused both with `record fields must have finite scalar values`. A set of such records, a function applied to one and a comparison with a record of scalars are refused by name. See the [symbolic guide](docs/user/symbolic.md).
- `TLC!JavaTime` now works. It refused by name. A run fixes one value for all of its evaluations, workers and simulated traces: the clock read once at start-up, or the new `--java-time N` of `dive check`, `dive simulate`, `dive dfid` and `dive validate-trace`. Reports give it as `options.java_time`, and a trace document of a specification that uses it records `java_time`, which `dive validate-trace` replays. TLC reads the clock at every evaluation, a difference registered as [D-054](docs/tlc-differences.md#d-054-one-javatime-per-run).
- `dive check` checks temporal properties of a model with a `VIEW`, in both profiles, when Core proves after the search that every class of the `VIEW` behaves like the state it keeps: the data the `VIEW` drops is never decided on, each step leads to one class, and the temporal atoms agree. The verdict and counts are TLC's; `ewd998/EWD998ChanID` now checks this way. It refused every such model. A violation found on the classes is reported with a counterexample whose loop closes on the `VIEW` (`"closure": "view"`), which `dive validate-trace` checks independently. See [temporal checking](docs/user/temporal.md#temporal-properties-with-a-view).
- `dive check --compat=tlc` refuses, by name, a `LET`-bound `RandomElement`, `Print` or other effect that `Init` or an action uses twice in one conjunct, under a quantifier or after a conjunct with several successors, and an operator argument with an effect used in the last two places. TLC evaluates such a binding again at each use, and Core read it once, so a violation TLC finds could be missed. The default profile keeps one value per binding, registered as [D-050](docs/tlc-differences.md#d-050-one-value-per-let-bound-draw).
- The symbolic strategies (`symbolic`, `symbolic-path` and the others that export the model) now accept `CONSTANT C <- D` when `D` is a pure, constant-level, zero-arity definition, as in the Apalache-style configurations of the Examples (`Peers <- PeersVal`). They refused every such binding by name. `C` gets the value Core gives it, and counterexamples are replayed against the original configuration. Scoped bindings, constant operators and impure or state-level targets are still refused by name. See [what is refused](docs/user/symbolic.md#what-is-refused-by-name).
- `dive check --strategy symbolic` and the other bit-level symbolic strategies now accept `x' \in S` in `Next`, binding `x'` to each member of `S` as `\E p \in S : x' = p` does, with TLC's counts. They refused it with `primed state read before assignment`. A lazy set that may hold duplicates is refused by name, as in `Init`. See the [symbolic preview](docs/developer/symbolic-preview.md).
- The symbolic strategies run in the profile of the invocation. They bound every model and replayed every counterexample in TLC's profile, whatever the profile was. Now the default profile reads the cfg file, evaluates constants and replays counterexamples as a default-profile Core check does, and `DIVE_COMPAT=tlc` does all three as TLC does, including the value of `D` in `CONSTANT C <- D`. Under `DIVE_COMPAT=tlc`, `--property-proof` refuses every projected integer counter by name, and the whole-values model refuses numerals beyond 2^31 - 1. In `dive-api`, `symbolic::export` and `export_file` take the profile, the bound document (format `dive-symbolic-input-v3`) records it, and `Replay::DefaultSeeded` is now `Replay::Seeded`. The symbolic worker examples and the Python checker read `DIVE_COMPAT` by `dive check`'s rule: exactly `tlc` or `dive`, anything else a usage error. See [symbolic checking](docs/user/symbolic.md).
- Every symbolic report row names the profile it ran in, as `"profile": "dive"` or `"profile": "tlc"`, as Core's JSON report does in `options.profile`.
- Every integer dive writes into JSON is exact: one beyond 2^53 in magnitude is `{"int": "<digits>"}`, and smaller ones stay JSON numbers, which every JSON reader holds exactly. This covers traces, `dive check --output json` (the counterexample's `states[i].values` and its trace, which rounded values past 64 bits to floats before), the labeled graph, `ALIAS` renderings, `dive simulate` documents and start-up draws, symbolic documents and symbolic witnesses. `dive simulate --trace-format json` keeps TLC's bare numbers. Readers still take bare integers up to 64 bits, so dive 0.2 traces validate unchanged. A symbolic file with a bare integer beyond 64 bits is refused by name instead of being read as a float. See [trace validation](docs/user/traces.md) and [checking](docs/user/checking.md).
- In the default profile the bit-level symbolic strategies (`symbolic`, `symbolic-path` and the others built on them) hold every integer of magnitude below 2^4096 exactly, where they refused anything outside TLC's 32 bits. A literal or result beyond that is refused as `integer outside the symbolic engine's range`, and an interval end outside 61 bits is refused as Core refuses it; `DIVE_COMPAT=tlc` keeps the 32-bit refusal. See [symbolic checking](docs/user/symbolic.md).
- `.cfg` files can give negative integers, as in `NULL = -1`. TLC rejects such a file (5006, exit 151), and `--compat=tlc` still does. See [D-052](docs/tlc-differences.md#d-052-negative-integers-in-cfg-files).
- `dive check --strategy symbolic` and the other bit-level symbolic strategies now accept an action assignment whose value leaves the finite layout only where the action's guard is false, such as `count < 2 /\ count' = count + 1` with `count \in 0..2`. They refused it with `scalar assignment outside finite layout`, although TLC and Core never take that step. An assignment that leaves the layout where its guard holds is still refused. See the [symbolic preview](docs/developer/symbolic-preview.md).
- `dive check --strategy symbolic` and the other bit-level symbolic strategies now accept `IF` and `CASE` whose arms are actions, such as `IF x < 3 THEN x' = x + 1 ELSE x' = 0`. They refused them with `unsupported action guard: If` (or `Case`). Each state takes the first arm whose condition holds, as in TLC and Core. A `CASE` without `OTHER` whose conditions can all be false is refused with `CASE with no conditions true`. See [symbolic checking](docs/user/symbolic.md).
- The symbolic strategies read `BOOLEAN` as the set `{FALSE, TRUE}` in invariants, `Init`, `Next` and type invariants, where they refused it as `unsupported nullary builtin Boolean`. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read `BOOLEAN` as the set `{FALSE, TRUE}` in invariants, `Init`, `Next` and type invariants, where they refused it as `unsupported nullary builtin Boolean`. A Boolean state variable can also guard an action on its own (`b /\ x' = e`). See the [symbolic guide](docs/user/symbolic.md).
- `.cfg` files can give negative integers, as in `NULL = -1`. TLC rejects such a file (5006, exit 151), and `--compat=tlc` still does. See [D-052](docs/tlc-differences.md#d-052-negative-and-wide-integers-in-cfg-files).
- `.cfg` files can give integers of any size, as in `N = 9007199254740993`, and Core checks them exactly. TLC's reader stops at 32 bits (`GENERAL`, exit 255), and `--compat=tlc` still does, now naming `GENERAL` in the JSON `tlc` object and exiting 255, as TLC does, rather than 151. The symbolic strategies refuse a configured integer outside their range by name, and under `DIVE_COMPAT=tlc` name the reader's error instead of a bare "invalid configuration". See [D-052](docs/tlc-differences.md#d-052-negative-and-wide-integers-in-cfg-files).
- The symbolic strategies check an `Init` with more than 100,000 initial states when it gives each variable its own `x \in S` or `x = e`, such as `a \in 0..19 /\ b \in 0..19 /\ ...`. They refused it as `Init exceeds 100000 expanded witnesses`; it is now built as one predicate, with the counts Core reports. Other `Init` shapes keep the limit. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- `dive check --compat=tlc` now reports TLC's start-up error for the two temporal formula shapes TLC cannot check, where it checked them: a `<=>` with a temporal side (2213, `TLC_LIVE_CANNOT_HANDLE_FORMULA`) and `<><<A>>_v` (2214, `TLC_LIVE_WRONG_FORMULA_FORMAT`), both with exit 255 and before any ASSUME. The default profile keeps checking both with their TLA+ meaning, registered as [D-048](docs/tlc-differences.md#d-048-temporal-formulas-tlc-refuses-at-start-up).
- A multi-worker temporal `dive check` report gives the reason its serial phases use one thread: `core.temporal_workers.reason` in JSON, a `Reason:` line under the human header. The field is an optional addition to report schema 4. See [temporal checking](docs/user/temporal.md).
- `--sequential` now applies to temporal checks. With more than one worker requested, a temporal `dive check` ignored the flag and reported the requested width; it now builds the behavior graph inline and reports `used: 1`, `sequential: true` and the reason, as a safety check does.
- `dive check` draws `Randomization!RandomSubset` and `RandomSetOfSubsets` in `Init` and `Next`, where it refused them by name. `--seed` replays the run, and `--compat=tlc` gives TLC's draws and counts for a fixed `-seed` and `-fp`. A counterexample lists what each step drew, so `dive validate-trace` confirms it. See [D-002](docs/tlc-differences.md#d-002-randomness-is-always-replayable).
- `dive validate-trace` now confirms a deadlock of a specification whose `Next` draws with `RandomElement` or `RandomSubset`, where it answered `unsupported`. A `dive check` deadlock lists what `Next` drew on the last state under `ending_draws`, one list per action, an optional addition to the trace format; the validator confirms the deadlock for those results and trusts none of them. See [counterexample traces](docs/user/traces.md).
- `dive validate-trace` no longer accepts a false deadlock when a random operator reaches `Next` only through a configuration substitution, such as `CONSTANT Pick <- Real` with `Real(T) == RandomElement(T)`. Such a trace validated whatever it recorded; the draw is now replayed like one written in the module. The same holds for a replaced standard operator such as `Cardinality <- Rc`. See [counterexample traces](docs/user/traces.md).
- Releases now include an `aarch64-apple-darwin` archive for Apple silicon Macs on macOS 11 or later, with `dive`, `tlc` and a SHA-256 checksum file like the Linux archives. See [install](docs/user/install.md#macos-release-archive).
- `dive check --strategy auto`, when it selects Core, now runs exactly the Core check the same command runs without `--strategy auto`. It used to switch to `--store exact --output json`, so a human-readable check printed JSON and the store changed silently. See the [symbolic preview](docs/developer/symbolic-preview.md#choose-a-strategy-automatically).
- The symbolic strategies now check roles that a module takes from another through `INSTANCE M` or `WITH x <- x`, when every instance renames each constant and variable to the root symbol of the same name or to one root constant. They refused these as `unsupported captured role`. Instances with other substitutions, or with different values for one declaration, still refuse by name. See the [symbolic preview](docs/developer/symbolic-preview.md).
- `dive-api` has a `symbolic` module: `symbolic::export` and `export_file` build the typed input document of the symbolic preview (`SymbolicInput`), and `symbolic::finite` holds the finite-induction reports. It is part of the 0.3 preview and may change. See the [symbolic preview](docs/developer/symbolic-preview.md).

### Changed

- **Breaking:** `dive check --strategy ...` exits with Core's code for each outcome, under the same `--exit-codes native|tlc` convention, which the strategies now accept. Scripts that read the old codes must change. `dive_api::symbolic::ExitStatus` gives the same codes to library callers. See [exit codes](docs/user/symbolic.md#exit-codes).

  | Outcome | Old | New |
  | --- | --- | --- |
  | Invariant violation | 1 | 12 (10 with `--exit-codes native`) |
  | Deadlock | 1 | 11 |
  | Refused or inconclusive | 2 | 3 |
  | Internal error | 3 | 4 |
  | Stopped or interrupted | 4 | 5 |
  | Usage error | 2 | 2 |

### Fixed

- `dive check` uses a value the configuration gives a definition of a standard module, such as `CONSTANT Nat = {0, 1}` or `CONSTANT Int = {0, 1}`, wherever the definition is used, as TLC does, in both profiles and through `INSTANCE ... WITH`. It ignored the value and checked against the standard set, so it could report success where TLC reports a violation.
- Under a temporal property, a successor of a later state that leaves a variable unassigned (2109, exit 75) is now reported by default once `dive validate-trace` confirms the behavior, as a later `Next` error is ([D-053](docs/tlc-differences.md#d-053-a-later-next-error-under-a-temporal-property)); it was refused by name. Under `--compat=tlc` it is reported only when the state it comes from is the only state outside Init and every temporal formula evaluates everywhere, and refused by name otherwise.
- Simulation validates its violation again when an invariant reads `TLCGet("level")`, as in EWD687a_anim and EWD840_anim. In TLC's simulator the level is the state's position in the behavior, but the validator required a breadth-first level proof and refused once that search passed 100000 states.
- Simulation validates its violation again when an invariant reads `TLCGet("level")`, as in EWD687a_anim and EWD840_anim. Simulation's trace documents now carry `"search": "simulation"`, and the validator reads each state's position as its level, as TLC's simulator does. It had required a breadth-first level proof and refused once that search passed 100000 states. A document without the field still needs the proof.
- Simulation validates its violation again when an invariant reads `TLCGet("level")`, as in EWD687a_anim and EWD840_anim. Simulation's trace documents now carry `"search": "simulation"`, and the validator reads each state's position as its level, as TLC's simulator does. It had required a breadth-first level proof and refused once that search passed 100000 states. A document without the field still needs the proof. A simulation deadlock whose `Next` reads `TLCGet("level")` is decided at its position with or without a `CONSTRAINT`; without one, `dive simulate` had rejected its own correct deadlock as an internal error. The harness and `dive validate-trace --inputs` refute a model check's counterexample that claims the simulation search, since the run, not the document, decides how levels are read.
- When a temporal property `<>S` has an `S` that fails on an initial state, `dive check` reports the error as TLC does, `GENERAL` (exit 255) with the Init counts, in both profiles. It reported a deadlock, a later invariant violation, a liveness violation or success instead, or refused by name. Errors on several initial states, and a temporal state predicate that fails on an initial state in another shape (`~>`, an operator with arguments, an `INSTANCE`d property, `WF_x(A) => <>P`), are refused by name instead of reported with a deadlock or violation. The report's `error_witness` is a new trace format version 9 ending, which `dive-trace` confirms on a freshly bound model before the error is reported. See [errors on an initial state](docs/user/temporal.md#errors-on-an-initial-state).
- `dive validate-trace` confirms dive's own `incomplete-state` trace (exit 75) under a temporal property when the incomplete successor comes from the first initial state and every temporal formula evaluates on the initial states, as it already did for a `Next` error there. It answered `unsupported`. See [partial candidates](docs/user/traces.md#partial-candidates).
- Under a temporal property, `dive check` refuses by name a successor of an initial state that leaves a variable unassigned when a temporal state predicate may fail on the initial states first, as TLC reports that error instead. It reported the incomplete successor (exit 75) in both profiles. See [errors on a source row](docs/user/temporal.md#errors-on-a-source-row).
- `dive simulate` and `dive validate-trace` now validate a trace of a module that extends `Randomization` when an action assigns an instance's variable through a substitution, such as `z' = T` with `INSTANCE Inner WITH z <- x`. Validation failed with an internal evaluator error saying `x` is undefined.
- `dive check` refuses by name (`unsupported`, exit 3) wherever a model needs it to enumerate a set larger than its limit of 2^31−1 elements, in both profiles. In the default profile, reaching the limit while evaluating an `ASSUME` was reported as a failed assumption (exit 10). See [where dive is more limited](docs/tlc-differences.md#where-dive-is-currently-more-limited-than-tlc).
- Under `--compat=tlc`, `dive check --output json` names TLC's class of a rejected `.cfg` file in its top-level `tlc` object, as it does for a rejected spec, for example `CFG_EXPECTED_SYMBOL` (5006) for `CONSTANT N = -1` under `--compat=tlc`. The object was missing, so the class appeared only in the diagnostic.
- `dive check` now builds the behavior graph for a temporal property when the module defines a `RandomElement`, `RandomSubset` or other random helper that no role of the model uses. It refused graph capture whenever any definition reached a random operator; a helper reachable from `Init`, `Next`, a property, a constraint or another configured role still refuses by name.
- `dive check --strategy auto --type-invariant NAME` uses `NAME` for the finite layout and runs Core without it when no finite strategy admits the model. It went to Core with the option and stopped with ``unknown option `--type-invariant` ``. The options only another strategy reads, such as `--trace` or `--max-orbits`, are refused by name (exit 2) instead of reaching Core. See the [symbolic guide](docs/user/symbolic.md#choose-a-strategy-automatically).
- `dive check` no longer aborts with a stack overflow on a `\A` conjunct over a large set in `Next`, such as `\A i \in 1..20000 : i \in S`. A body that only tests is now checked one element after another, at any size. A body with `\/` or `\E` runs to about 100,000 elements or more, and refuses by name past that instead of crashing. TLC runs out of Java stack on both. See [large domains](docs/user/checking.md#large-domains).
- `dive check` no longer aborts with a stack overflow on a `\A` conjunct over a large set in `Next`, such as `\A i \in 1..20000 : i \in S`. A body that only tests is now checked one element after another, at any size. A body with `\/` or `\E` runs to at least 400,000 elements, and refuses by name past that instead of crashing. Checks, simulation, DFID and their workers now run on 1 GiB stacks, reserved as address space and used only as they grow. TLC runs out of Java stack on both. See [large domains](docs/user/checking.md#large-domains).
- `dive simulate` now plans weak and strong fairness over an action that reads bound variables or calls an operator with pure arguments, such as `WF_vars(\E i \in S : A(i))`, when a configuration redirect such as `CONSTANT C <- D` targets a definition that draws or prints. It refused with DIVE-L0020. It also accepts a read of an `INSTANCE` declaration whose substituted expressions are pure. An argument or substituted expression that draws, or a `LET` read, in such an action still refuses.
- `dive validate-trace` confirms a drawing deadlock whose `Next` draws a different result at one place for each value of an `\E` variable, or at each depth of a `RECURSIVE` operator, where it answered `unsupported`. Draws inside set constructors and functions, under bound variables that read primed variables, and behind a configuration substitution or `INSTANCE` still need one result per place. See [trace validation](docs/user/traces.md).
- A zero-arity definition that draws, such as `D == RandomElement({1, 2}) = 1`, now has one value computed at start-up wherever an action uses it, as in TLC. `dive check` and `dive validate-trace` drew it again where an action used it as a conjunct, but read the start-up value under `~` or in an expression, so `D` and `~D` could both be false and a forged deadlock validated.
- In the default profile, `dive check` refuses by name an interval `a..b` whose ends are outside the core's 61-bit integer range, such as `(2^62)..(2^62 + 2)`, where it stopped with the evaluation error `expected an integer`. See [D-004](docs/tlc-differences.md#d-004-integers-are-unbounded).
- `dive check --strategy finite-induction` takes its profile by the same rule as the other strategies. It refused every `DIVE_COMPAT` value but `dive` as the TLC profile, including an empty or misspelled one. Now an empty `DIVE_COMPAT` is the default profile, `tlc` is refused as before, and any other value is a usage error (exit 2). See the [symbolic guide](docs/user/symbolic.md).
- `dive check` reads `--compat=P`, `--compat P` and `DIVE_COMPAT=P` by one rule for Core and every `--strategy`: `P` is `tlc` or `dive`, the flag wins over the environment, and any other value is a usage error (exit 2). Core took `--compat none` and silently ran an unknown `DIVE_COMPAT` such as `TLC` in the default profile, and the symbolic strategies refused `--compat`. See [checking](docs/user/checking.md).
- Ctrl-C, `SIGTERM` or `SIGHUP` now stops a Core `dive check` with a `stopped` report (resource `cancelled`, exit 5), as a spent `--time-limit` does; it ended the process with no report. A second signal ends it at once. `--strategy auto` falling back to Core reports the same way. See [checking](docs/user/checking.md).
- `dive_api::symbolic::select` returns a `SelectError` whose `status` tells a refusal (`Unsupported`) from a budget or cancel stop (`Stopped`) and an internal error (`Error`). It reported every failure as `Unsupported`, which this replaces in the 0.3 preview API.
- Every `dive check --strategy` reports a module that SANY rejects as `dive check` does: Core's report with the diagnostics, exit 150. The finite strategies refused it as `unsupported` with exit 2, and a syntax error came with an empty diagnostic list. See [exit codes](docs/user/symbolic.md#exit-codes).
- `dive check --strategy compiled --max-memory SIZE` now stops with `compiled state bitset exceeds available memory` (exit 4) when the packed membership bitset needs more than half of `SIZE`, as the [symbolic guide](docs/user/symbolic.md#budgets) says. It allocated the bitset whatever the budget.
- `dive check` no longer reports success when an invariant fails on a successor that a `CONSTRAINT` or `ACTION_CONSTRAINT` excludes and that equals a state already reached, if the invariant reads `TLCGet("level")`. dive skipped such a successor as already checked; TLC checks it at its new level and reports the violation. dive now does the same. See [checking](docs/user/checking.md).
- `dive check --strategy auto --time-limit D` keeps the whole invocation within `D`. When auto fell back to Core after a finite attempt, Core started the full limit again. See the [symbolic guide](docs/user/symbolic.md#choose-a-strategy-automatically).
- `dive check --strategy auto --output json` prints the report and exit code of plain `dive check --output json` when auto falls back to Core. For an evaluation error, an assertion or an incomplete state it printed an auto `error` row with exit 3. See the [symbolic guide](docs/user/symbolic.md#choose-a-strategy-automatically).
- A `dive check --time-limit` that ran out just as Core recorded the state a check stopped on could report the invariant violation or evaluation error without its counterexample. It now reports `stopped`, as for any other expiry. See [checking](docs/user/checking.md).
- A check that reads integer `TLCGet` registers, which the `ASSUME`s wrote, only in `Init` now reports its result instead of refusing, once the independent validator accepts the counterexample, as it does for an `Init` with one candidate and an invariant or deadlock ending. Core still refuses a run that writes registers, reads a string key other than `"level"` or reads a register outside `Init`, and does not end in success, and any register run whose counterexample the validator does not accept.
- `dive check --strategy symbolic-path` now checks deadlock when the configuration does not say `CHECK_DEADLOCK FALSE`, as every other check does. It ignored deadlock and could report `bounded-safe`, or `inductive-safety` with `model_proved: true`, for a model that deadlocks. A reachable deadlock is now reported with `verdict: "deadlock"` and a validated trace, and the k-induction step also requires the states it reaches to have a successor. See [bounded paths](docs/user/symbolic.md#bounded-paths-and-k-induction).
- `Json!ToJson` evaluated while checking, as in `Init`, an action or an invariant, now gives TLC's JSON text instead of a refusal. A function whose domain holds two elements with the same JSON key, such as `M` and `"M"`, now refuses by name at start-up too, where dive wrote the key twice. See [modules](docs/user/modules.md#pure-json-conversion).
- The Rust `CheckRequest` accepts a cooperative cancellation flag. Core checks it during search and counterexample reconstruction, and the symbolic strategies pass their own stop signal to the Core searches used to find witnesses. A check stopped during reconstruction reports progress and no counterexample. See [checking](docs/user/checking.md).
- Rust compiled checks publish `--trace` only after accepting a validated finding. A stopped check preserves the trace destination. See the [compiled strategy guide](docs/developer/symbolic-preview.md#compile-a-finite-safety-check).
- A configured `SYMMETRY` declaration using `Permutations(S)` now reports the generator work limit before allocating an oversized set of maps.
- `dive validate-trace` confirms a deadlock whose `Next` reads `TLCGet("level")`, at any depth. A later deadlock of this kind was `unsupported`, and before that judged `invalid` even when `dive check` reported it honestly. The validator checks the level by its own breadth-first search through the trace's length, for deadlock, invariant, action-property, invariant-error and `Next`-error endings, so a path longer than the shortest one is `invalid`. It used to accept such a path for an invariant, for example a repeated state that makes a `TLCGet("level")` guard true where TLC never takes it. See [trace validation](docs/user/traces.md).
- A `SYMMETRY` group is no longer capped at 4,096 maps: any group whose maps fit in the run's memory budget is used, so `Permutations` of seven to ten values now checks. A group too large for the budget is refused by name before its maps are built. See [checking](docs/user/checking.md).
- `dive check --strategy symbolic` no longer reports success for a specification that compares values of different kinds, such as an integer record field with a string (`r.i = "on"`), a set with an integer, or a variable whose type invariant mixes `{0, "a"}`. Core and TLC stop such a check with an evaluation error. The whole-values model, which takes over when the bit-level model refuses a record layout, treated the comparison as false. It now refuses with `incomparable finite values`, as the bit-level model does. See the [symbolic preview](docs/developer/symbolic-preview.md).
- A temporal check whose first state fails while evaluating `Next` or a fairness condition now reports the same result at any `--workers` count, and that result is TLC's. See [errors on a source row](docs/user/temporal.md#errors-on-a-source-row).
  - With more than one worker, dive refused (exit 3) five `fairness-primary` models that one worker reports as GENERAL 1000, exit 255, with a validated trace.
  - With one worker, dive refused a model whose `Next` divides by zero or fails an `Assert` while its fairness condition would also fail. Every worker count now reports the `Next` error (2179, exit 255; 2132, exit 14).
  - `dive validate-trace` confirms such a first-state `Next` error under the temporal configuration, where it refused before.
  - When a state predicate of a property fails, or is not a Boolean, on an initial state, TLC reports that first. dive reported the `Next` error; it now refuses by name at every worker count.
  - With several initial states, a `Next` error under a temporal property is reported only on the first one. On a later one dive refuses by name: TLC finishes the earlier states first and may report a temporal error from their rows.
- When `Next` fails on a later state under a temporal property, dive reports that error once `dive validate-trace` confirms the behavior, and refuses by name otherwise. TLC may report another error of the specification first, with another class, exit code, behavior and counts ([D-053](docs/tlc-differences.md#d-053-a-later-next-error-under-a-temporal-property)). Under `--compat=tlc` the error is reported only when no other error can come first, and refused by name otherwise. `dive validate-trace` accepts TLC's report for a `<>Q` property through the new `tableau-successor` ending. See [errors on a source row](docs/user/temporal.md#errors-on-a-source-row).

### Performance

- The in-process symbolic checker clusters forward relations once per check. `--strategy symbolic --workers N` allows up to N threads for each bit-level image. The default is one thread.
- Fairness checks with `--workers` above 1 now answer `ENABLED` from a state's recorded successors, as one-worker checks already did. ElevatorLivenessLarge and ElevatorLivenessMedium were slower with 4 or 8 workers than with 1 in 0.2.0 for this reason.

## 0.3.0

<!-- Skeleton for the 0.3.0 release. At release, move the Unreleased entries
above into this section, drop the "preview" wording of the dive-api symbolic
entry, and fill every TBD comment from docs/developer/release-0.3-gains.md
(release-standing rows only). check-release-docs.py fails while a TBD remains. -->

### Highlights

- Symbolic checking is part of dive. `dive check --strategy auto`, `symbolic`, `compiled`, `occupancy`, `finite-induction` and `symbolic-path` run in the `dive` process from `cargo install dive-cli --locked`, the Linux and macOS release archives and the Rust API (`dive_api::symbolic`), with nothing else to install. They count reachable states exactly, prove safety by induction, recheck edited models, prove one invariant with `--property-proof`, and answer bounded path queries. Every counterexample is replayed by the independent trace validator. See [symbolic checking](docs/user/symbolic.md).
- A new verdict, `inductive-safety`, reports safety proved without enumerating states. TLC has no counterpart; see [inductive-safety proofs](docs/tlc-differences.md#d-049-inductive-safety-proofs).
- KVS: <!-- TBD: largest KVS row, distinct states and wall time, from the gains ledger -->
- Transaction commit: <!-- TBD: TCommit managers proved and time, from the gains ledger -->
- EmergencyCall: <!-- TBD: full-Init distinct states and time, from the gains ledger -->

### Performance

<!-- TBD: one row per release-standing headline of docs/developer/release-0.3-gains.md, with its record link. -->

| Model | Before | After | Threads | Record |
|---|---|---|---|---|
| KVS Large | <!-- TBD --> | <!-- TBD --> | <!-- TBD --> | <!-- TBD --> |
| TCommit, 160 managers | <!-- TBD --> | <!-- TBD --> | <!-- TBD --> | <!-- TBD --> |
| EmergencyCall full Init | <!-- TBD --> | <!-- TBD --> | <!-- TBD --> | <!-- TBD --> |

### Changed

- The symbolic strategies need no separate worker, compiler or toolchain, and `--strategy compiled` no longer compiles code at run time.
- `--strategy auto`, when it selects Core, runs Core with the requested store and output format and reports Core's result.
- Signed predicates and receipts are bound to the dive release that made them; after an upgrade they are checked in full once. See [proof key](docs/user/symbolic.md#proof-key).

## 0.2.1

A maintenance release of 0.2.0. Checking behaviour, reports and performance are unchanged.

### Fixed

- `cargo install dive-cli --locked` and the release archives now build with `serde_json` 1.0.157 instead of 1.0.151. This picks up the fixes for [RUSTSEC-2026-0649](https://rustsec.org/advisories/RUSTSEC-2026-0649.html) (a `RawValue` read from a map skipped JSON validation), [RUSTSEC-2026-0650](https://rustsec.org/advisories/RUSTSEC-2026-0650.html) (parsing a deeply nested `Value` could overflow the stack) and [RUSTSEC-2026-0659](https://rustsec.org/advisories/RUSTSEC-2026-0659.html) (a `bool` map key could produce an error message that is not valid UTF-8).

### Changed

- The repository is now [jeffreykentjr/dive](https://github.com/jeffreykentjr/dive). The crates.io pages, crate READMEs and release download URLs point there; links to the previous location redirect.
- The licence names Jeffrey Kent as the copyright holder. The terms are unchanged.

## 0.2.0

### Highlights

- Fairness checking is much faster. ElevatorLivenessLarge now finishes in about 2.1 s at one worker, down from 449 s in 0.1.0 (TLC takes 1,882 s), and the four- through seven-floor Elevator models produce validated counterexamples where 0.1.0 refused or ran out of time.
- Single-worker checks are faster on the speed-comparison corpus of 169 models. The geomean dive/TLC time ratio is 0.170x, down from 0.195x in 0.1.0, and no model is slower than TLC: MCKVsnap went from 1.20x to 0.71x and AllocatorImplementation from 1.17x to 0.53x.
- EmergencyCall F3 at eight workers now runs as fast as TLC (0.96x, down from 1.60x) with 7% of TLC's peak memory.
- `dive simulate` now checks temporal properties on each trace. EWD840 with its `PROPERTIES` takes 2.9 s for 40,000 traces, 3.6x faster than TLC at one worker and 5.4x faster at eight. The new `--workers`, `--trace-dir`, `RandomElement` and unbounded-set sampling are covered below.
- Large models use less memory: −69% for temporal graphs, −42% for resident safety frontiers and −41% for the exact-store index. Some models got dramatically faster: CCF MCabs takes 0.11 s instead of 44.6 s, and the failure detector takes 4.7 s instead of 453 s. LuPastry with 16 identifiers, which 0.1.0 refused, checks in 0.48 s.
- ZooKeeper's Zab model with conditional diagnostics now uses every worker: the four-server configuration takes 52 s at 32 workers, down from 613 s on one worker, against 134 s for TLC.

### Performance

All measurements use the installed `dive check` or `dive simulate`. Each record lists its inputs, host and commands. The corpus geomean, the two slowest 0.1.0 models and ElevatorLivenessLarge were measured on the release candidate; every other row comes from the record of the change that made it. The [full table](docs/developer/performance.md#020-improvements) lists every default-path change with its record, including the trade-offs where a change costs a little time to save memory.

| Model | Before | After | Workers | Record |
|---|---|---|---|---|
| ElevatorLivenessLarge (fairness) | 449.30 s in 0.1.0 (TLC 1,879.76 s) | 2.15 s (TLC 1,881.88 s) | 1 | [0.1.0 corpus timing run](conformance/reports/perf/2026-11-18-r2-procedure-08a14fba.json), [0.2.0 corpus timing run](conformance/reports/perf/2026-11-27-r2-procedure-5bb88063.json) |
| Five-floor Elevator, validated counterexample | 149.59 s | 36.83 s | 1 | [Streett workspace](conformance/reports/perf/2026-11-22-streett-workspace.json) |
| CCF MCabs, exact store | 44.58 s | 0.109 s | 1 | [frame narrowing](conformance/reports/perf/2026-11-21-ccf-core-frame-narrowing.json) |
| Failure detector (detector_chan96) safety, N=3 | 452.96 s, 203 MiB | 4.70 s, 36 MiB | 1 | [guarded message subsets](conformance/reports/perf/2026-11-21-guarded-message-subsets.json) |
| Speed-comparison corpus, geomean dive/TLC | 0.1949x, two models above 1x | 0.1698x, none above 1x | 1 | [before](conformance/reports/perf/2026-11-18-r2-procedure-08a14fba.json), [after](conformance/reports/perf/2026-11-27-r2-procedure-5bb88063.json) |
| MCKVsnap and AllocatorImplementation, dive/TLC | 1.198x and 1.166x | 0.708x and 0.527x | 1 | [before](conformance/reports/perf/2026-11-18-r2-procedure-08a14fba.json), [after](conformance/reports/perf/2026-11-27-r2-procedure-5bb88063.json) |
| EmergencyCall F3, dive/TLC time | 1.60x (c7i.metal-24xl) | 0.96x, 403 MiB vs TLC 5.6 GiB (c7i.4xlarge) | 8 | [before](conformance/reports/perf/2026-11-20-emergencycall-reference.json), [after](conformance/reports/perf/2026-11-21-allocator-fixed-large-baselines.json) |
| `dive simulate` EWD840 with `PROPERTIES`, 40,000 traces | 21.40 s (first implementation, unreleased) | 2.92 s (TLC 10.40 s) | 1 | [simulation throughput](conformance/reports/perf/2026-11-21-simulation-throughput-f685076b.json) |
| Flint two-barrier, `--compat=tlc` | 102.16 s, 538 MiB | 83.49 s, 370 MiB | 8 | [label guards](conformance/reports/perf/2026-11-22-core-label-guards.json) |
| Temporal graph memory, c1cs 2M-state prefix | 2.44 GiB | 0.75 GiB | 8 | [edge ordinals](conformance/reports/perf/2026-11-20-temporal-edge-ordinals.json) |
| BPConProof 1M-state prefix, peak memory | 1.12 GiB | 0.46 GiB, and 4.64 s → 2.68 s | 8 | [high-fanout waves](conformance/reports/perf/2026-11-20-high-fanout-waves.json) |
| Trace validation, TCommit with 4,096 managers | 403.35 s | 0.04 s | 1 | [table pair validation](conformance/reports/perf/2026-11-21-table-pair-validation.json) |
| ZooKeeper Zab four-server, `--compat=tlc` | 612.76 s (ran on 1 worker) | 51.74 s (TLC 133.97 s) | 32 | [ZooKeeper reference](conformance/reports/perf/2026-11-20-zookeeper-reference.json) |

### Breaking

- JSON reports from every command now carry `schema_version: 4` (`dive_api::REPORT_SCHEMA_VERSION`). Schema 4 removes four metrics that were always zero: `core.metrics.store.memory.construction_history_view_bytes` and `core.metrics.candidate_storage.{origin_index_bytes, peak_origin_index_bytes, origin_index_bytes_limit_per_worker}`. To migrate, accept version 4 and stop requiring those fields. Trace documents add versions 7 (`bad-prefix`) and 8 (`terminal`); a reader of versions 1 to 6 reads older documents unchanged and must accept the new versions to read 0.2.0 output. See [report compatibility](docs/user/reports-and-errors.md#report-compatibility).
- Core checkpoint archives use format `DIVECC02`. A `DIVECC01` archive is refused with `DIVE-S0400`; recreate it with the current executable.
- `dive_trace::TraceDoc` and `Trace` gain `witnesses` and `concrete_closure` fields, and `dive_sim::Trace` and `Report` gain `temporal`. Code that builds these structs field by field must set them.

- Rust API: `SimulateRequest` is `#[non_exhaustive]`. Build it from `Default::default()` and assign fields; struct expressions no longer compile outside dive.
- Distributed workers must run the same dive build as the coordinator.

### Changed defaults

- `dive simulate` keeps and validates the deciding trace plus the first 10 other traces. `--keep-traces all` keeps every trace.
- `dive simulate` no longer stops at 1,000,000 initial or retained states or 10,000,000 generated states. The time and memory budgets now apply instead.
- `dive simulate` samples sets it cannot enumerate, such as `x \in Nat`, using stated seeded distributions. Each drawn member is checked by trace validation. `--sample-unbounded off` and `--compat=tlc` keep TLC's evaluation error 1000. See [unbounded sets](docs/user/simulation.md#unbounded-sets).
- `dive simulate` does not report `<>[]P` as violated on a trace that satisfies it, which TLC's `-simulate` can do. See [D-043](docs/tlc-differences.md#d-043-eventually-always-properties-on-sampled-traces).
- Some temporal checks with `--workers` above 1 now build the behavior graph with one worker. This applies to models with effects or run-time names, such as `SpanTreeRandom.cfg` and `MCKVsnap.cfg`, which were refused before. It also applies to captures with a wide initial frontier and short actions, which run faster this way. `options.workers.reason` and the report header say why.
- The CLI allocator is mimalloc 3.7.0. It fixes slow 16 GiB arena setup on large Linux searches. See [large Linux heaps](docs/user/storage-recovery.md#large-linux-heaps).

### Added

- `dive check --strategy bounded-path --path-bound K` checks safety through K explicit `Next` transitions and replays each witness independently.
- Ordinary Core checks [strong fairness and groups of fairness alternatives](docs/user/temporal.md#fairness) without expanding every alternative, including the four- to seven-floor Elevator counterexamples.
- Temporal state-label refusals name the property, source expression and evaluation error. Core also reports [temporal analysis time](docs/user/temporal.md) by phase.
- `dive simulate --workers N` runs in parallel and reports exactly what one worker reports. `--traces unlimited`, `--keep-traces`, `--max-report-bytes`, `--max-generated` and `--constructive-init` control the run. See [simulation](docs/user/simulation.md#workers-trace-counts-and-what-the-report-keeps).
- `dive simulate` checks temporal `PROPERTY`s on each trace and reports a validated lasso, stuttering or bad-prefix counterexample. `--liveness-extend` and `--liveness-budget` control this check. See [temporal properties](docs/user/simulation.md#temporal-properties).
- `dive simulate` supports `RandomElement`, `RandomSubset` and `RandomSetOfSubsets`, accepts `SYMMETRY`, `VIEW` and `ALIAS`, and labels each step with its action.
- `dive simulate --trace-dir DIR` writes each trace to its own file, in dive or TLC `-dumpTrace` layouts. Traces are validated and written one state at a time, so a two-million-state trace peaks at about 1 GB instead of 8.5 GB.
- Trace documents gain the version-7 `bad-prefix` ending, and `--sample` validation accepts configured temporal properties. See [bad prefixes](docs/user/traces.md#bad-prefixes).
- Independent trace validation scales to large status tables and longer periodic words. It validates the 251-floor Elevator witness and the KIP-996 fair election witness.
- Core can check message-subset actions above the old powerset limit, bounded existential actions near the constant-folding limit, finite record message types, wide integer powersets, and finite predecessor function equations such as the LuPastry+ routing table.
- The bundled [FramedFunctions module](docs/user/modules.md#enumerating-functions-with-fixed-coordinates) generates finite function updates on their writable coordinates.
- Multi-worker Core safety checks run specifications with conditional diagnostics and preserve the printed order. Exact searches can report [orbit sizes and labeled-state counts](docs/user/checking.md#count-labeled-states-under-symmetry) under symmetry.
- Core supports inclusive subsequence predicate searches and `Quantify` in temporal predicates. Scalar CFG assignments can close input-dependent definitions used through a module instance.
- Rust embedders can recheck edited safety invariants and temporal properties on a completed Core check. See the [Rust API guide](docs/user/rust-api.md).
- The user guides build as an mdBook. A new [install](docs/user/install.md) page covers crates.io, Linux release archives and source builds.

### Experimental

These options are opt-in and may change.

- `dive check --lncheck cold-fair` searches for a fair word from the first admitted Init state.
- `dive check --lncheck periodic-all` finds a violation of any configured temporal property on a completed BFS level.
- `dive check --partitioned-fingerprints` supports parallel disk membership beyond four billion entries. See the [storage guide](docs/user/disk-seen-safety.md#multi-worker-fingerprint-membership).
- Core safety searches can store [independently compressed frontier chunks](docs/user/storage-recovery.md#independently-stored-frontier-values) on disk.
- `dive check --periodic-min-states N` sets the first size threshold for [scheduled liveness checks](docs/user/temporal.md).
- `dive validate-trace --repair` searches short paths through an edited source to [repair a saved temporal counterexample](docs/user/temporal.md#repair-a-saved-counterexample-after-an-edit), and validates the replacement independently.
- Projected fairness labels keep earlier source rows when a later source needs ordinary evaluation.

### Fixed

- Under `dive simulate`, [`TLCGet("config")`](docs/user/simulation.md#the-runs-configuration-record) reports `mode |-> "simulate"` (`"generate"` with `--generate`) with TLC's `traces`, `depth`, `aril` and `sched` fields, where it reported `"bfs"`.
- `dive simulate` binds the model as `dive check` does, so a large constant `CHOOSE` such as `EWD998ChanID`'s seven-node ring no longer costs seconds before sampling starts.
- Trace validation replays action composition (`A \cdot B`) whose operands use `EXCEPT`, function constructors or `LET`, so `dive simulate` validates its kept traces of `FiniteMonotonic/MCCRDT` and `MCReplicatedLog`.
- `dive check` applies the Examples Hanoi `Bits.class` override to state-dependent `Bits!And` calls, and `dive simulate` runs models that use it.
- An unsupported Core option such as `--chaos` gets its named refusal even when the process starts above its memory ceiling.
- Independent trace validation certifies `Next` errors, partial successors and deadlocks when replaying a direct diagnostic action reaches no output. See [error endpoints](docs/user/traces.md#error-endpoints).
- If the operating system refuses the worker team at startup, the calling thread completes a multi-worker safety search.
- Core grows the in-memory fingerprint table one shard at a time and bounds parallel candidate batches, so the eight-worker KVS Large check finishes within 24 GiB.
- `dive simulate` releases each trace's states once its report entry is written: bosco at 1,000 traces of depth 100 peaks at 0.36 GB instead of 4.0 GB, with byte-identical reports.
- `dive simulate` marks a trace that stops early at a state with no admitted successor (deadlock checking off, where TLC's simulator also ends the trace) with the new version-8 `terminal` ending. Validation regenerates every successor of the last state and accepts the word only if none is admitted and every excluded successor satisfies the invariants and action properties; a sampled `deadlock` gets the same check. Previously such a trace was labelled `behavior`, as if cut short at the depth.
- [D-047](docs/tlc-differences.md#d-047-forced-boolean-formals): an operator argument used as an action is expanded even when an earlier conjunct already evaluated it, so dive can count identical successors that TLC skips.

### Not in this release

Symbolic proofs (`--strategy symbolic`, `finite-induction`, `occupancy`, `compiled`) are not part of the installed 0.2.0 product. They ship in 0.3, working from the release archives, `cargo install` and Sail.

## 0.1.0

The first release.

### Compatibility

- Library users: `dive_api::TemporalMode` no longer has a `FinalShort`
  variant, which Core never implemented, and is `#[non_exhaustive]`. The CLI
  is unchanged: `--lncheck final --lasso short` (and `dive tlc -lncheck final`)
  still refuses temporal properties by name with exit 3, and a model without
  temporal properties is checked exactly as without the flags.
- JSON reports from every command carry `schema_version: 3`. Pre-release
  builds wrote schema 2; schema 3 replaces the single
  `options.temporal_bounds.atom_cells` limit with the separate
  `cell_limits.graph_labels`, `cell_limits.attribution_rows` and
  `cell_limits.word_truth` limits. Readers that pinned schema 2 must move to 3.
- Counterexample documents use `"format": "dive-trace"` with a version that
  depends on how the trace ends: 1 for the ordinary endings, 2 for an error
  while evaluating a named invariant, 3 for a Next step that leaves variables
  unassigned, 4 for an error while checking a generated candidate state, 5 for
  an error in a temporal property's source row and 6 for an error while
  evaluating VIEW. Readers accept all six and reject unknown versions. See
  [trace validation](docs/user/traces.md).
- Library users: the public result, error and kind enums of `dive-api`,
  `dive-runtime`, `dive-trace`, `dive-sema` and `dive-ir` are
  `#[non_exhaustive]`, so a `match` on them needs a wildcard arm. Later
  releases can add variants without a breaking change.

### Added

- Native TLA+ parsing and semantic analysis, supported PlusCal translation,
  and explicit-state model checking with no JVM.
- One checking engine, Core, behind `dive check`, `dive simulate`, `dive dfid`
  and the `dive tlc` shim.
- Safety and temporal checking, including weak and strong fairness, with
  symmetry, VIEW, CONSTRAINT and ACTION_CONSTRAINT support.
- Counterexamples independently validated against their specifications by
  `dive-trace`, which shares no search code with the checker.
- Schema-3 JSON operation reports, per-command help without input files, a
  one-line description of each command in `dive --help`, and `--version`
  naming the release tag or, for an untagged build, the commit.
- Distributed safety checking across worker processes (`dive check
  --distributed-worker`, `dive worker`) over authenticated TCP on Linux and
  macOS, with the same results as a local run and named failures; see the
  [distributed safety guide](docs/user/distributed-safety.md).
- Exact state storage (`--store exact`) for safety and temporal checks. The
  behavior graph keeps complete state identities, so states whose 64-bit
  fingerprints collide stay distinct. The human temporal report names the
  store, and a fingerprint run says that no collision probability was computed.
- Run budgets (`--time-limit`, `--max-memory`) that end a run as `stopped`
  (exit 5) with the phase and limit named. The opt-in `--max-states` and
  `--max-depth` ceilings apply to safety and temporal checks; a temporal
  capture stopped by a ceiling reports no counterexample and no holding
  result. There is no default time limit;
  `--max-memory` defaults to half of physical memory.
- Seeded simulation (`dive simulate`) that reports its seed, so `--seed`
  replays the run, and depth-first iterative deepening (`dive dfid`).
- Embedded standard modules, TLAPS and CommunityModules, with local modules
  and explicit search paths taking precedence; ordinary imports need no extra
  library flags.
- Experimental: `dive debug`, a Debug Adapter Protocol adapter over stdio or
  loopback TCP for Core safety checking in both profiles, with source and
  exception breakpoints, forward steps and bounded scalar inspection; see
  [debugging](docs/user/debugging.md).
- Linux x86_64 and aarch64 archives with checksums, both command entrypoints,
  and the bundled libraries' license and provenance notices.
- Published on crates.io: `cargo install dive-cli --locked` installs the
  `dive` and `tlc` commands, and `dive-api` with its library crates is
  available to Rust callers ([Rust API guide](docs/user/rust-api.md)).

### Results on the tlaplus/Examples corpus

- Of the 176 in-scope models with a TLC result, Core agrees with TLC on 162,
  matches a registered difference on 7 and refuses 7 by name, with no
  disagreements. Seven public real-world specification repositories also show
  no disagreements.
- At one worker, end to end including TLC's JVM start-up, Core takes about a
  fifth of TLC's time on the geometric mean (0.195x over 169 models), and no
  model takes more than twice TLC's time. The
  [measurement procedure](docs/developer/performance.md#r2-measurement-procedure)
  runs one checker at a time on quiet machines.

### Differences from TLC

- The default profile uses canonical TLA+ semantics where TLC's behavior is
  an implementation artifact: unbounded integers, canonical CHOOSE and print
  order, canonical exploration order, and mathematical comparisons of values
  TLC rejects. Each difference is registered in
  [docs/divergences.md](docs/divergences.md) and described in
  [docs/tlc-differences.md](docs/tlc-differences.md).
- `--compat=tlc` selects the inexpensive TLC-compatible switches; exact
  reproduction of TLC implementation artifacts is not promised, and its known
  gaps are listed in docs/tlc-differences.md.

### Limits

- Unimplemented requests refuse by name (verdict `unsupported`, exit 3);
  budget stops are reported as stops, never as success.
- Not in the first release: checkpoint and recovery breadth,
  TLC coverage and logical costs, spec I/O beyond explicit grants, simulation
  with a temporal PROPERTY, VIEW with liveness, distributed temporal checking,
  and LSP.
- EWD998ChanID imports resolve, but checking refuses it by name because it
  combines VIEW with a liveness property.

### Known issues

- With temporal properties, extra workers may not help and can make a check
  slower: on some models a check at 8 workers took up to twice as long as at
  1 worker, and the report does not say why. Results are the same at every
  worker count. Use `--workers 1` for specifications with temporal properties
  until this is fixed.
