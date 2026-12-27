# Changelog

Notable user-facing changes are recorded here. Pre-release development entries
are in git history.

## Unreleased

- `dive check` reads `TLCGet("level")` in each state when a definition reaches it only through an operator argument, as in `ApplyTo(F(_), k) == F(k)` with `F` reading the level. It evaluated the definition once, at level 0, and could report success for a violated invariant ([D-086](docs/tlc-differences.md#d-086-a-level-read-through-an-operator-argument)).
- The symbolic strategies refuse a configured constant whose definition reads `TLCGet("level")`, as in `CONSTANT C <- D` with `D == TLCGet("level") > 0`. They read it once, as if the level were always 0, and could report success for a violated invariant.
- `--strategy symbolic` could report that a temporal property holds when no type invariant declares the layout and a fairness action takes a variable to a value that no reached state has. Such a step no longer counts as taken.
- The symbolic strategies evaluate `ENABLED` in `Init` in the initial state being built. A test after an assignment, as in `ENABLED (x' = 1 /\ x = 1)`, read the successor's value, so `--strategy symbolic` and `compiled` admitted initial states that TLC rejects.
- `dive validate-trace` and the symbolic strategies replay an `EXCEPT` on an empty function at a key of any kind, such as `[r EXCEPT !.a = 5]` with `r = [s \in {} |-> 0]`. A violation found after such a step ended with exit 4 and no trace.
- `dive validate-trace` and the symbolic strategies replay a violation that depends on `IsFiniteSet` of a product, a function set, a union or a difference built from a literal such as `{0, TRUE}`, whose elements TLA+ does not compare. Such a finding ended with exit 4 and no trace.

- `dive check` and `dive validate-trace` decide `WF`, `SF` and `ENABLED <<A>>_v` correctly in an instantiated module when `INSTANCE` renames a variable of `v`, as in `INSTANCE Abs WITH v <- x`. In the default profile, `dive check` could report success for a violated property or a violation for a property that holds, and `dive validate-trace` could accept a wrong counterexample.
- `--strategy symbolic` reports a temporal property that is a tautology, such as `([]<>P) => TRUE`, before it checks an `ASSUME` or an initial state, with exit 77. It reported a false `ASSUME` or a violated initial invariant first. With `--compat=tlc` it also reports the temporal formulas TLC refuses at start-up.

- `--strategy symbolic-path` checks symmetric models with a configured finite layout and replays violations with the original process names.
- Trace replay can confirm an ordered Next error after an earlier successor in the same action, including a symbolic `CHOOSE` with no witness.
- Symbolic, compiled and bounded path checks report confirmed action assertion failures with exit 14 and an independently validated trace.
- Direct symbolic temporal claims can use configured replacements for guards, targets and actions.

- Symbolic fairness checking can read a scalar assignment that leaves other variables free.

- Symbolic fairness checking can verify an abstract Boolean update mapped to a concrete state predicate.


- Symbolic `--recheck` reports confirmed evaluation errors for the edited model and preserves the first counterexample file.
- Symbolic checks can read a finite set from a tuple or an appended sequence position, including a Cartesian product.
- Symbolic checks can read sets from integer functions whose domain varies by state, including `[i \in {x} |-> {i}][x]`.

- Core and the symbolic strategies treat `""` and `<<>>` as the same empty sequence in `Append`, `DOMAIN`, concatenation and direct `STRING` membership.
- The symbolic strategies read a guard that applies a function defined at the top level, such as `CanServe[e, c]`, and count a lookup in a function computed at start-up as one test.
- Core reports errors in other entries of a function over a finite interval when a lookup directly guards an incomplete initial state.
- Symbolic searches short-circuit disjunctions on either side of an equality or inequality in an action guard, including through a `LET` definition.

- Symbolic checks can read an action guard when the field initially has just one possible Boolean value.

- Core keeps standard integer comparisons passed as arguments when splitting actions such as `Step(<)`.
- Symbolic invariants can prove finiteness and counts of zero or one for local products with literal factors and finite function spaces.
- Symbolic checks evaluate SetToSeqs, SetToBag and BagUnion on provably empty sets.

- Symbolic checks can use a local literal with mixed elements for an exact membership match or a provably empty Cartesian product in a default invariant.

- Symbolic checks can prove `TRUE \in {1, TRUE}` and similar direct tuple memberships by default while still checking every element for errors.
- In symbolic invariants, the default profile counts a record and a tuple of different domain sizes as distinct members of a two-element set literal.
- Symbolic, path and compiled checks can report a confirmed evaluation error when counting two incomparable literal elements in an invariant.
- Symbolic and compiled searches can report a confirmed error reached on an inferred layout, including an out-of-bounds function or sequence read.
- Compiled search reports a confirmed evaluation error with its TLC exit status. A canceled check leaves the trace destination untouched.
- Symbolic checks can use sets of pairs such as `{<<1, TRUE>>, <<2, 3>>}` when different first components decide inequality.
- Symbolic and bounded path checks can report a reached comparison between incompatible scalar kinds. A skipped comparison or membership in an empty set no longer forces a refusal.
- Symbolic, path and compiled checks can decide connectivity from an empty or singleton node set, while still checking the graph’s edge expressions.
- Symbolic, path and compiled checks can decide `ENABLED <<B>>_h` in an invariant when `B` leaves `h'` free. The TLC profile can replay and report TLC's error instead.
- Symbolic and compiled searches can report a confirmed error reached on an inferred layout, including an out-of-bounds function or sequence read.
- Compiled search reports a confirmed evaluation error with its TLC exit status. A canceled check leaves the trace destination untouched.
- Symbolic and bounded path searches report a confirmed evaluation error with its TLC exit status and a replayed trace when available. Unconfirmed failures keep their named refusal.
- Symbolic, bounded path and compiled searches report a failed `ASSUME` in a pure behavior model with its TLC error class and exit 10.
- Symbolic, bounded path and compiled searches follow a recursive action whose argument depends on the state, such as `Reset(x)` with `Reset(k) == IF k = 0 THEN x' = 0 ELSE Reset(k - 1)`. They refused it unless the number of values in the layout was a power of two.
- Symbolic search can check a recursive descent when only unreachable states take the recursive branch past its nesting limit.

- Symbolic checks can pass integer comparisons to operator parameters, for example `Ordered(<, Keys)`.

- Compiled checks can evaluate a model that names only constants and assumptions. The symbolic reports for these models now include the seed for replay in Core.

- Long symbolic checks print progress to standard error every 30 seconds.

- A stopped or refused symbolic search reports the last sampled depth, admitted states and decision nodes.

- A stopped or refused symbolic path check keeps completed bounds from the current layout.

- Symbolic checks accept a Toolbox configuration that names a specification through a definition such as `ModelSpec == Spec`.
- Use `--output human` with a named symbolic strategy to read the result and validated behavior in the terminal.

- Symbolic traces identify matching actions and their bound arguments on concrete steps.
- Bounded symbolic checks can return multiple independently replayed counterexamples. Use `--max-error N` and optionally `--view NAME` to distinguish paths by their observations.

- Use `dive check --strategy symbolic-path --path-bound N --simulate` to sample one validated path. Replay it with `--seed` and the reported number.
- Symbolic checks evaluate each `CONSTRAINT` only on states that satisfy the ones before it, as TLC does. `CONSTRAINT x # 0` followed by a constraint that divides by `x` was refused.

- `dive check --strategy symbolic-path --example-trace FILE` saves a validated execution even when the bounded check succeeds.

- `dive check` and `dive validate-trace` can follow a recursive action such as `Step(n) == x' = n \/ Step(n + 1)` beyond the old 256-call limit. Core counts repeated assignments in nested disjunctions.
- `dive check` can report a violation in the first successors of a recursive action such as `Step(n) == x' = n \/ Step(n + 1)`. It refused the model before checking any successor.
- Bounded symbolic paths can infer missing variable bounds when a configured `TypeInvariant` omits part of the state.
- Bounded path comparisons recognize the registered results for projected empty products in AppendMember, BaseValidIntervals and ReceiverAfterProjection.

- The conformance harness recognizes the two registered [D-062](docs/divergences.md#registry) literal membership results from bounded symbolic paths.


- The symbolic strategies check `Graphs!IsStronglyConnected` on finite directed graphs, including an empty Cartesian product of edges.
- Symbolic search can check a refinement property that combines initial, step and temporal conditions.

- A single `--strategy symbolic` safety check with `SYMMETRY` can search one state per class for four to six interchangeable indices with one or two bits each. Counterexamples retain the original labels.
- Symbolic searches can infer a layout from a complete assignment even when a later test in `Init` rules out every initial state.
- Bounded symbolic paths check incompatible Cartesian product components only where the selected profile needs their comparison.
- Symbolic induction accepts `--candidate` and `--property`. A failed proof can show the independently checked state or action step that breaks the obligation.
- Inferred symbolic layouts can store a message record in a slot that starts with an integer such as `0`.

- Symbolic searches can test a function on `1..n` for membership in a finite set of tuples, including a Cartesian product.
- Symbolic searches can take the union, intersection or difference of a finite powerset and another set of sets.
- Symbolic search can infer a set assignment to a temporary variable initialized with an untyped model value.

- Symbolic filters and quantifiers can range over records with fields such as `voters : SUBSET Voters`.
- A guard such as `Cardinality(votes) <= 2` can keep a symbolic message within the limit on set choices even for a large group of voters.

- A symbolic message set can declare a field as `SUBSET Voters` without listing every possible quorum.
- Symbolic checks can use a message with a set field as the index of an `EXCEPT` update.
- Symbolic checks can look up a function by a message record with set fields such as votes.
- Symbolic tuples and `Append` can store messages that carry sets, including a record of the votes observed so far.
- Symbolic message sets accept positional function fields such as `table : [1..2 -> 0..2]`.
- When a symbolic message includes a changing set such as the current votes, it keeps the members present when sent.
- A symbolic action can test all pairs of sent messages, as in `\A m, n \in msgs : m.src = n.src => m.votes = n.votes`, for 24 or more possible messages. It stopped at 100,000 expanded action witnesses, and `--strategy auto` spent that work before it ran Core.
- Symbolic checks can send, collect and filter messages whose fields include a set chosen from a finite family of quorums.
- A symbolic or compiled search can read a variable ranging over a finite family of sets and assign a set computed from the current state.
- `dive test FILE.tla BEFORE ACTION ASSERTION` checks a named action from every prepared state. It reports a deadlock or a false postcondition with a validated trace.

- `dive validate-trace --eval NAME` shows the value of a named expression in each state after validation. Repeat `--eval` to inspect several definitions together.

- Symbolic, compiled and symbolic-path searches report zero states and depth zero when `Init` has no solutions.
- Symbolic, compiled and symbolic-path searches report zero states and depth zero when `Init` has no solutions, also with `--refine-domains`.

- The symbolic strategies can compare function sets with nonempty finite domains and ranges, including a range such as `Nat` given a finite value by the configuration.

- `dive check` reports warning 2279 for `SYMMETRY` with liveness and explains why the check uses the full state space.
- `dive check` keeps warnings about constant invariants when an `ASSUME` is false or fails during evaluation.
- A symbolic search checks the configured values of `VIEW` components. It could report division by zero in a definition that the configuration had replaced.
- Constant-invariant warnings precede the liveness warning in both text and JSON, even if an assumption stops the check.
- `dive check` keeps a large named filter lazy when passed to a split action such as `Step(Big)`. Its action label can show the name of the set without listing its elements.
- The symbolic strategies use values assigned to definitions from an `INSTANCE` even when their original bodies read substituted variables.

- The symbolic strategies check calls such as `I!F(x)` on named instances of modules that declare no constants or variables.

- `--strategy smt` accepts a single `C <- D` binding for closed powers, concatenated tuples and recursive integer calculations with integer comparisons.
- Symbolic searches can skip an invalid Boolean operand in an `IF` arm of an assignment when a state constraint excludes every row that would evaluate it.
- `--strategy compiled` can check a model with an assignment outside the layout when no expanded state takes that step, even if the destination cannot fit an inferred layout.
- `--strategy compiled` counts symmetry orbits when model values appear inside set keys and scalar fields.
- `--strategy compiled` checks partial operators such as `CHOOSE` when it reaches a state that evaluates them. An undefined expression in an unreachable state no longer prevents the search.
- `--strategy compiled` accepts more than 512 action witnesses when they repeat at most 512 distinct guarded updates. Each enabled witness counts toward `generated`.
- Symbolic searches accept a function in a named record as a guard in `Next`, including a record defined in a `LET`.
- Symbolic and compiled searches follow the enabled branches of an inline function applied in a `Next` guard, including a function selected from a record.
- A counterexample replays when a guard selects one function of a record and computing another fails. TLC leaves the other function uncomputed.
- `dive check` could report success, a false violation or a wrong state count when an operator argument containing a prime was used in a `LET` value, a `RECURSIVE` operator or a nested recursive definition. For example, `Op(x')` with `Op(p) == LET v == p + 1 IN x' \in 0..2 /\ v = 3` never took the step. Such an argument is now read against the successor being built where it is used, including inside `ENABLED`. Releases 0.2.0 and 0.2.1 are affected.

- `dive check` could report success, a false violation or a wrong state count when `Init` used `ENABLED` through an operator, a `LET` value or a recursive definition. For example, `~Q(x)` with `Q(p) == ENABLED (x' = 1 /\ p = 1)` removed every initial state. `ENABLED` in `Init` now reads the initial state being built, and it also works when written directly or used through an `INSTANCE`. Releases 0.2.0 and 0.2.1 are affected.

- Symbolic and compiled searches test a Boolean guard once after the last assignment in `Next`. They could refuse a disjunction when both arms held.

- A Boolean operator argument or `LET` value in a symbolic action can short-circuit before a recursive call, even during binding.
- Symbolic and compiled searches follow a recursive implication in `Init` only while its premise holds.
- A symbolic counterexample replays when `Init` assigns a variable in the conclusion of an implication. `--strategy auto` could stop with an internal error on such a violation.

- Transition lowering preserves the choices of configured action guards and accepts finite function entries with nonsequence keys.
- Symbolic checks can skip an invalid Boolean operand when no legal state needs its value.
- Symbolic and compiled searches can copy a sequence from a lookup when
  the assigning action excludes every non-sequence result.
- A compiled check interrupted while syncing a trace now removes the temporary file and preserves the requested destination.
- Symbolic checks can test whether a finite set belongs to a powerset
  over natural numbers, sequences or records containing sequences.

- Symbolic and compiled searches count each true alternative of a constant disjunction or bounded existential in `Init` until the last variable is assigned. They test an indexed replacement such as `K[1]` once in `Init`.
- The symbolic strategies count witnesses of a replaced existential or indexed guard in `Next` and detect a division by zero in a later witness.
- Symbolic, compiled and bounded checks could report success when a primed argument such as `x'` in `Op(x')`, or a `LET` value that contains a prime, was read inside `ENABLED`. They used the value from the enclosing step; it now refers to the successor that `ENABLED` looks for, as in TLC.
- Symbolic checks can update a record with `EXCEPT` when a guard rules out an initial integer or model value.
- The SMT strategy checks quantified integer predicates and actions. Trace replay independently checks linear comparisons over one integer witness.
- The SMT strategy answers `inconclusive` (exit 3) where independent replay cannot decide the solver's counterexample, such as a deadlock of `x' \in Nat /\ x' < x` or a last state where a `CONSTRAINT` divides by zero. The second case exited 4.

- Symbolic search accepts a Boolean field of a literal record as an action guard, such as `[a |-> TRUE, b |-> 2].a`.

- `--run-dir DIR` writes each counterexample of a symbolic strategy as a TLA+ module, TLC `-tool` output, ITF and the trace `dive validate-trace` reads.
- Symbolic checks report undefined configuration names as model errors (exit 151). Start-up diagnostics from Core respect `--exit-codes native`.
- Occupancy proofs can check a table with more than 65,536 concrete action instances, including the million-manager Transaction Commit model.
- Compiled search supports a layout with no state bits, such as a variable that can only hold the empty set, when no symmetry is configured.
- Symbolic searches can skip comparisons between unlike literal elements when an empty factor leaves no initial tuple or record to enumerate.
- Whole-value symbolic searches can read a primed variable already assigned on the current action branch.
- When a property proof cannot read the declared bounds and its inferred bounds keep growing, the refusal names the variables that still exceed their bounds.
- Property proofs check membership in `Nat` and `Int` even when the variable has a single possible value. They also accept the empty sequence as an initial value.
- Core and independent replay now recognize an empty initial choice before a later non-set in a product or record domain.

- The symbolic strategies read a guard that applies a function defined at the top level, such as `CanServe[e, c]`, and count a lookup in a function computed at start-up as one test.
- Core and the symbolic strategies can check a closed `ENABLED` action in an instance whose variables have distinct root names. Each candidate now supplies its own primed values to lazy arguments and local definitions.

- Symbolic checks accept local and anonymous `SelectSeq` tests, including tests passed through an operator parameter.

- Symbolic checks can compare integer maps with changing domains and test whether they belong to a function set.
- Symbolic checks can remove multiple log entries selected by a changing counter.
- A symbolic update such as `[k \in DOMAIN f \ {id} |-> f[k]]` can remove an integer key and preserve the indices that remain.
- An `EXCEPT` update on a symbolic map with changing integer keys now skips the replacement expression for absent keys.
- A symbolic check can choose between two integer maps with different keys, including a reset to the empty map.
- A symbolic map that stays fixed for the first steps can start growing when a later step enables an update.
- Symbolic searches can store a sequence at a changing integer key and
  read that snapshot after the source sequence changes.

- Symbolic checks can infer storage for an integer map with gaps, preserving absent keys as the domain changes.
- Symbolic checks can read functions built with `:>` and `@@` when an integer key depends on the state, including a log that grows one entry at a time.
- Symbolic checks support functions on `1..n` when `n` varies with the state, including maps that grow by one position per step.
- Symbolic searches can infer a growing or shrinking sequence layout when a variable starts as a function on `1..n` and a step assigns a tuple.
- Symbolic checks can build tuples from functions on `1..n`, including rows read from a matrix.
- Symbolic checks accept a tuple assignment to a fixed function when the domain is exactly the tuple's positions.
- Symbolic, compiled and bounded checks could report success after assigning a nonempty tuple, a nonempty record or a number to a function with an empty domain. They now check each such assignment.
- The symbolic strategies can find the first or last matching sequence position with `SelectInSeq` and `SelectLastInSeq`, including when the predicate depends on state.
- Symbolic checks can evaluate `SortSeq` with a comparison operator that depends on the state. A failing comparison is checked only where the sort calls it.
- Core reports errors in other entries of a function over a finite interval when a lookup directly guards an incomplete initial state.
- The symbolic strategies check `SequencesExt!Contains` in guards and invariants, including when the standard operator overrides a local definition.
- Bounded SMT searches accept `--transition-filter` and `--invariant-filter`. The result records which branches and invariant checks the search omitted.

- A named invariant error can now be independently validated when the state contains a small explicit set of integers. The existing limits on nesting and total nodes still apply.
- Symbolic searches short-circuit disjunctions on either side of an equality or inequality in an action guard, including through a `LET` definition.

- `--strategy symbolic` recognizes tuple and record bounds in a configured invariant such as `TypeOK` under `SYMMETRY`, even without `--type-invariant`.
- Core and the symbolic strategies read binary, octal and hexadecimal module literals such as `\h1F`. A true `ASSUME` containing one could previously fail before the search began.
- Symbolic checks can report a violated invariant when a variable changes from a pair of strings to a singleton containing a set.
- Symbolic path, SMT and terminal reports now include a versioned `format`. Path and SMT rows also name their input files and report elapsed seconds. The path receipt format stays at v2.
- Symbolic search accepts local Boolean action guards and counts the branches of a `LET` or an operator argument where it is used.

- A direct membership test can match a typed model value in a set literal before a later element of another type. The symbolic strategies still check every element for evaluation errors.
- The symbolic strategies can compare typed model values such as `A_1` and `A_2`. A comparison across types is refused by name.
- Core can follow a recursive action with a fixed integer argument to its final assignment. The compiled strategy can now report the deadlock in `Countdown`.
- When you request several workers, `--strategy symbolic` reports `"workers_used": 1` on whole-value searches and proofs. `--strategy auto` reports the same when it chooses symbolic or occupancy.
- The `dive-symbolic` Rust API checks a revision afresh when an action constraint is present or removed. It refuses unsupported proof and refinement requests that could miss an invariant violation on a rejected step.
- Core counts each true alternative of a guard replaced by `K <- G` while variables remain unassigned. For a function lookup such as `K[1]`, only `Next` counts the alternatives.
- `--init NAME` and `--next NAME` check other initial and next-state predicates than the configuration names, for `dive check` and the symbolic strategies, and `dive validate-trace` replays with them. Both together replace a `SPECIFICATION`, except one with fairness under a `PROPERTY`, which is refused.
- Symbolic search skips `ACTION_CONSTRAINT` checks on disabled steps and after an earlier constraint excludes the successor. It could refuse a model because of a division by zero that TLC never evaluated.
- `--strategy symbolic-path --compat=tlc` refuses a non-tuple membership test on an empty Cartesian product read through `EXCEPT` or `:>`. It could report success where TLC stops with an error.
- `dive check` leaves a tuple or a function on an integer interval unchanged when `EXCEPT` uses an untyped model value as the key. It could report an evaluation error.
- With a larger memory budget, `--strategy symbolic` can keep more search layers and avoid repeating the search to reconstruct a late counterexample.
- `dive validate-trace` accepts Core counterexamples where an `EXCEPT` update uses an untyped model value as a record key. It also accepts a tuple key whose length differs from every field name in the default profile.
- `--strategy smt` now checks actions that pass local `LET` operators or `LAMBDA` expressions through other operators.
- `dive check` keeps a large named, inline, or configured filter lazy when passed to a split action such as `Step(Big)`. Its action label can show the name or source location of the set without listing its elements.
- Interrupted symbolic checks now wait briefly for their workers to release memory and stop.
- Symbolic checks can finish recursive predicates whose base case uses short-circuit disjunction, conjunction or implication.
- Symbolic search accepts local Boolean action guards and counts the branches of a `LET` or an operator argument where it is used.
- Symbolic and compiled searches test a repeated assignment in `Init` even when the model stores a record.
- Symbolic searches of filtered record layouts can use arithmetic on fields, quantified tuple patterns and single-variable frames.

- `dive check` keeps a large named, inline, or configured filter lazy when passed to a split action such as `Step(Big)`. This includes a pure inline filter capturing only scalar parameters when the action has several branches. Each action label can show the name or source location of the set without listing its elements.
- Symbolic searches and bounded paths can now infer small layouts even when unreachable combinations of fields would generate too many values.
- A module-scoped entry that also reaches an unused parameterized `INSTANCE` copy no longer refuses the model.
- `--strategy smt` checks the kind of a value tested for membership in a record set or Cartesian product even when the set is empty. It could report success where TLC reports an evaluation error.
- A module-scoped value on a definition is kept when a substitution such as `K <- Op` also targets it.
- Symbolic search accepts a Boolean field of a literal record as an action guard, such as `[a |-> TRUE, b |-> 2].a`.

- `dive check` no longer runs out of memory on a very large constant set that an action names and never enumerates, such as `f \in {g \in [1..9 -> 1..9] : TRUE}`. Building a constant tuple or record containing the filter also leaves it lazy. Core tests membership through [fixed fields and indices](docs/user/checking.md) without enumerating the filter. Some other uses of such a set still run out of memory.
- The symbolic strategies evaluate `UNION`, and tuple patterns such as `\E <<a, b>> \in S` in quantifiers, maps, filters, functions and `CHOOSE`. `--strategy symbolic-path` and `compiled` refused them.
- A module-scoped cfg entry reaches a definition through nested `INSTANCE`s, and `H <- [M] Nat` names the standard set beside a cfg value for `Nat`, as in TLC. `K <- Any` can name a user definition when the built-in operator is absent. A collision with the built-in `Any` is refused by name.
- When module-scoped cfg entries sit on both an `INSTANCE` copy of an operator and its original, the copy takes the nearer one, as TLC does; `dive check` could use the original's substitution instead.
- With `H <- Len` beside `Len <- [Sequences] E`, `H` is the built-in `Len`, as in TLC; `dive check` gave it `E`.
- The symbolic strategies apply a cfg substitution for a standard operator, such as `Len <- M1`, where `WITH` names that operator.
- The symbolic strategies read a configured value for `Nat` or `Int`, as in `Nat = {0, 1, 2}`. They refused it as `IR standard operator NaturalsNat`.
- `--strategy symbolic --const-init NAME` checks every value the operator `NAME` allows for the constants the configuration leaves unassigned. It names the values for the shortest trace found and leaves `shortest` false if a member has a liveness violation or could not finish.
- `dive check` counts one successor for a constant definition used as an action through `LET`, such as `LET m == G IN m` with `G == TRUE \/ TRUE`, as TLC does. It generated one for each disjunct.
- `--property-proof` keeps symmetry reduction off when checking for an earlier failure. A real violation could disappear in that search and leave the proof without a trace.
- A `--property-proof` of a violated invariant reports the failure `dive check` reports: another invariant, a deadlock or an evaluation error that comes first, with its trace and exit code. It reported the proved invariant. If a time or memory budget stops the search for the first failure, it reports the validated violation it found, with `core_search_stopped`.
- A global cfg entry on a standard operator also reaches it where it is passed as an operator or named in `WITH`, when another `INSTANCE` copy of the operator is in use.
- A global cfg substitution for a Java-implemented operator, such as `Len <- M1`, no longer applies to another `INSTANCE` copy of it, such as `I!Len`, as in TLC.
- A module-scoped value for a Java-implemented operator, such as `Nat = [M] {4}`, is ignored, as TLC ignores it; `dive check` used it. A module-scoped substitution for one reaches every copy, the same way on every run.
- With a global value such as `Nat = {0, 1}` and a module-scoped entry for the same Java-implemented operator, `dive check --compat=tlc` uses the global value, as TLC does; its state count varied between runs.
- With `H <- B` beside `B <- [M] E`, `H` has the body of `B`, as in TLC; it was given `E`. The symbolic strategies check such a configuration instead of refusing it. Where `B` is a constant without parameters, TLC also loses the entry on `B` and dive keeps it ([D-071](docs/tlc-differences.md#d-071-a-constant-that-is-both-substituted-and-a-target)).
- The symbolic strategies evaluate `RECURSIVE` operators, also over sets and numbers that depend on the state. They refused them. Recursive functions and recursive `LET` are still refused. `--strategy compiled` answers `unsupported` when Core cannot replay its finding, such as a deadlock through a recursive action.
- The symbolic strategies read `CASE` as a value, and labels. They refused these as `IR expression Case` and `IR expression Label`.
- The symbolic strategies accept a field of a `LET` or bound value as an action guard; they refused it as `unsupported action guard: RecordSelect`.
- `--strategy symbolic` reads a guard that TLC follows along several paths: a disjunction with a quantified arm, and `A => B` with a `B` that branches. It refused both.
- `--strategy symbolic` and `compiled` count generated states as TLC does for guards with unused `LET` definitions that name a variable and for guards that pass an operator whose body skips a state read.
- The symbolic strategies store a record chosen as one value, such as `\E r \in S : f' = [f EXCEPT ![c] = r]`, in a function of records; they refused it as a function domain mismatch.
- `--strategy symbolic` reads a `SPECIFICATION` that reaches `Init /\ [][Next]_v` through definition names, such as `LiveSpec == Spec /\ WF_v(Next)`. It refused it.
- `--strategy symbolic-path` reports `success` for a model whose `CONSTRAINT` excludes every initial state, as TLC does. It reported `executions-too-short`.
- `ENABLED` of an action with a bounded `CHOOSE` as a guard is computed, as in TLC. It stopped with "unbounded CHOOSE".
- The symbolic strategies read a `CHOOSE` used as an action guard as one Boolean. They read it as `\E`, and could report success for a model that deadlocks.
- `--strategy finite-induction` reports a reachable deadlock as `deadlock` with a validated trace (exit 11). It ended `unsupported`.
- `--strategy finite-induction` accepts a `SPECIFICATION` and `ASSUME`, and `--strategy occupancy` accepts `ASSUME`. A false or unevaluable assumption ends the check with `assumption-failure`. Both were refused.
- `--strategy symbolic` and `symbolic-path` report a reachable state that breaks the invariant which gives the layout, with a validated trace. They refused it as an assignment outside the finite layout. A value that changes kind, such as a set where the invariant allows numbers, is still refused.
- The symbolic strategies check a configuration with an invariant that is the constant `TRUE`, printing TLC's warning on standard error; they refused it. A constant invariant with another value is reported as `dive check` reports it.
- A large symbolic check that collected garbage over and over now keeps more of it and of the computed results, within `--max-memory`, instead of computing them again. TransactionCommit with 256 resource managers runs about eight times faster and MCKVS with 6 keys about three times faster, and they hold up to several gigabytes more. A check with fewer than eight collections is unchanged.
- The symbolic strategies evaluate `UNCHANGED` where an action is read as a value, as in an `ACTION_CONSTRAINT`. They refused it.
- `--strategy compiled` checks layouts of 33 to 63 bits without index symmetry, keeping the states it reaches in a hash set bounded by half of `--max-memory`. It refused them with `wide compiled states require proved index symmetry`.
- `dive check --strategy` accepts `--library-path` and `--module-path`, as `dive check` does. It rejected them, so a specification with modules in another directory could not be checked. `dive_api::symbolic::Revision` carries the directories.
- `--strategy symbolic` checks temporal properties with `WF`, `SF` and `ENABLED`; it refused them. A violation exits 13 with a validated lasso or stuttering trace. See the [symbolic guide](docs/user/symbolic.md).
- `--strategy symbolic` and `symbolic-path` check a specification used as a property, such as `PROPERTY Abs!Spec` without fairness: its initial predicate on the initial states and its steps as an action property. They refused it.
- `dive check --strategy` accepts `-deadlock`, which turns off deadlock checking as in `dive check`. It rejected the flag.
- `--strategy symbolic` and `symbolic-path` check action properties, `PROPERTY [][A]_v`, and `PROPERTY []P`; they refused every `PROPERTY`. A violation exits 13 with a validated trace ending on the violating step. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies decide inclusion in `Nat`, `Int` and sets built on them, as in `{x} \subseteq Nat`, and membership in a product such as `Nat \X Nat`. They refused these as `IR standard operator NaturalsNat`.
- The symbolic strategies accept a constant operator replaced by a definition (`Op <- D` for `CONSTANT Op(_)`). They refused it.
- `--strategy finite-induction` accepts a `SPECIFICATION` and `ASSUME`, and `--strategy occupancy` accepts `ASSUME`. A false or unevaluable assumption ends the check with `assumption-failure`. Both were refused.
- `dive check` refuses an action or property that reaches itself without end, instead of overflowing its stack or hanging, and checks a guarded `LET RECURSIVE` value without parameters.
- A cfg substitution that makes a definition call itself, such as `Op <- B` with `B(n) == IF n = 0 THEN 2 ELSE Op(n - 1)`, is checked as a recursive operator; `dive check` aborted with a stack overflow. Recursion deeper than Core's limit is refused, as for a `RECURSIVE` operator.
- With `H <- B` beside `B <- [M] E`, `H` has the body of `B`, as in TLC; it was given `E`. The symbolic strategies check such a configuration instead of refusing it. Where `B` is a constant without parameters, TLC also loses the entry on `B` and dive keeps it ([D-071](docs/tlc-differences.md#d-071-a-constant-that-is-both-substituted-and-a-target)).
- The symbolic strategies check a model whose configuration sets `VIEW`, which they refused. They visit every state, so a violation that the view hides from TLC is reported, and the row names `VIEW` in `not_applied`. TLC ends with an error where a view fails, so `symbolic`, `compiled` and `auto` checks of one revision evaluate a view that can fail on every state and do not report success where it has no value. Proofs and path queries admit only state variables and literals in tuples and records. `--compat=tlc` is still refused. See [D-067](docs/tlc-differences.md#d-067-symbolic-checks-do-not-apply-view).
- `--strategy symbolic` evaluates a `VIEW` only on the states the constraints admit, as TLC does. It refused a model whose view fails only on a state that `CONSTRAINT` or `ACTION_CONSTRAINT` excludes, which TLC checks successfully.
- With `K <- Nat` or `K <- Int` beside a cfg value for `Nat` or `Int`, `K` is the standard set, as in TLC; `dive check` gave `K` the value and could report success for a model with a violation.
- The symbolic strategies accept `Op <- TRUE` and `Op <- FALSE` for an operator with parameters, which they refused as `operator or layout body replaced by a value`.
- The symbolic strategies check a model whose configuration sets `ALIAS`, which they refused. An alias changes how TLC prints a counterexample and nothing it checks, so the rows hold the states themselves and name `ALIAS` in `not_applied`.
- `dive check --strategy symbolic` applies `ACTION_CONSTRAINT` when it searches one revision exhaustively, and so does `--strategy symbolic-path`: rejected successors are counted and their invariants checked, as TLC does. It refused the configuration.
- A cfg substitution that makes a definition call itself, such as `Op <- B` with `B(n) == IF n = 0 THEN 2 ELSE Op(n - 1)`, is checked as a recursive operator; `dive check` aborted with a stack overflow. Recursion deeper than Core's limit is refused, as for a `RECURSIVE` operator.
- The symbolic strategies accept a configuration's operator substitutions, `Op <- Other`, and module-scoped ones, `Op <- [Module] Other`, which they refused. Operator constants with parameters, `Op(a) = v`, are still refused by name.
- `dive check --strategy smt` checks invariants and deadlock up to `--path-bound N` steps, or with `--prove-inductive` proves the invariants inductive, using an SMT solver outside dive: `sail` on `PATH`, or a Z3-compatible binary given by `--solver`. Integers are unbounded. See the [symbolic guide](docs/user/symbolic.md#smt-solving).
- `Bits!And` from a named instance, or from a `LOCAL INSTANCE` inside another module, has its TLA+ body, as in TLC. The local `Bits.class` replaced it, which could give a wrong verdict either way.
- The symbolic strategies check models that use `INSTANCE` with any expression or operator substitution, such as `WITH sum <- x + y, Plus <- +`. They accepted only renamings and closed constants. Bound expressions may bind names, as in `CHOOSE`, and operators may be bound to a `LAMBDA`. An instance that binds a name to its own parameter is still refused.
- A module-scoped cfg substitution such as `Op <- [M] S` also applies to uses of `Op` reached through `LOCAL INSTANCE`, as in TLC; `dive check` ignored it there.
- `dive check` reports TLC's evaluation error for `IsFiniteSet` of a number, Boolean, non-empty string or model value; it reported success. In the default profile `""` is `<<>>`, so `IsFiniteSet("")` is `TRUE`.
- The symbolic strategies read `^`, which they refused as `IR standard operator NaturalsExpt`. A reached state with a negative exponent or `0^0` is refused by name. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies enumerate `x' \in` a union, intersection or difference of sets of the state, `SUBSET S` and a function set. They refused these.
- `--property-proof` reports a violation of the proved property when another configured invariant fails earlier on the same behavior. It reported it as unsupported.
- `--strategy symbolic --workers N` no longer gets slower than one thread on large models. The image threads shared a computed cache sized for one and recomputed each other's results; the cache now grows with the threads, up to four times the size and within the node budget of `--max-memory`. Results are unchanged. A large threaded run holds up to about a gigabyte more memory.
- `--strategy symbolic --refine-domains` keeps the layers it has explored when it learns new set members and continues from them, instead of starting again from `Init`. Results are unchanged.
- The symbolic strategies read `:>`, `@@`, `Assert`, `Print` and `PrintT`, which they refused as `IR standard operator`. A reached state with a failing `Assert` is refused by name, and nothing is printed ([D-066](docs/tlc-differences.md#d-066-symbolic-checks-print-nothing)). See the [symbolic guide](docs/user/symbolic.md).
- `dive check --strategy symbolic` applies `ACTION_CONSTRAINT` when it searches one revision exhaustively: rejected successors are counted and their invariants checked, as TLC does. It refused the configuration.
- The symbolic strategies check models that use `INSTANCE` with any expression or operator substitution, such as `WITH sum <- x + y, Plus <- +`. They accepted only renamings and closed constants. An instance that binds a name to its own parameter is still refused.
- The symbolic strategies read `SetToSeq` of a set of integers, Booleans, strings or model values. They refused it as `IR standard operator SequencesExtSetToSeq`.
- The symbolic strategies check a specification with several initial predicates, such as `Init /\ Positive /\ [][Next]_v`, taking their conjunction as TLC does. They refused it. A refusal for a stateful operator now names the operator.
- When a cfg gives an operator both a global value or substitution and a module-scoped one, such as `Len <- M1` and `Len <- [Sequences] M2`, `dive check` uses the global one, as TLC does; it used the scoped one and reported different states.
- Named induction applies functions, tuples and sequences at indexes that depend on the state, such as `tab[x]`, instead of reporting `symbolic function index or binder element`.
- The symbolic strategies read `IsFiniteSet`, as TLC answers it. They refused it as `IR standard operator FiniteSetsIsFiniteSet`. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies accept `EXCEPT` at a set, record or `<<>>` key outside a function's domain that they refused, and under `--compat=tlc` no longer report success for a tuple key that TLC cannot compare with the domain.
- The symbolic strategies read set maps and functions over several bound variables, as in `{e : a \in A, b \in B}` and `[a, b \in S |-> e]`. They refused them as `expected a single bound variable`.
- The `symbolic`, `symbolic-path` and `auto` strategies check a model with no behavior, whose configuration names no `INIT`, `NEXT`, `SPECIFICATION`, invariant or property: they evaluate its assumptions and report no states, or `assumption-failure` with exit code 10, as TLC does. They refused such models.
- The symbolic strategies leave a tuple or record unchanged under `EXCEPT` at an untyped model value, and under `--compat=tlc` report `unsupported` where TLC stops with an error ([D-070](docs/tlc-differences.md#d-070-except-at-a-model-value)).
- The symbolic strategies decide membership in a difference from `Nat` or `Int`, as in `ASSUME N \in Nat \ {0}`. They refused it as `IR standard operator NaturalsNat`.
- The symbolic strategies read the folds of `FiniteSetsExt`, `Functions` and `SequencesExt`, and `Quantify`, which they refused as `IR standard operator`. See the [symbolic guide](docs/user/symbolic.md). `FoldFunctionOnSet` also reads a tuple.
- The symbolic strategies decide membership in `Seq(S)`, as in `queue \in Seq(Msg)`. They refused it as `IR standard operator SequencesSeq`.
- A symbolic counterexample that independent trace validation rejects is an internal error (exit 4) from every strategy, where `symbolic`, `symbolic-path` and `auto` reported it as unsupported (exit 3). `--property-proof` still reports it as unsupported.
- The symbolic strategies decide membership in `Seq(S)`, as in `queue \in Seq(Msg)`, also through a definition or `LET` (`Msgs == Seq(Msg)`), a union or a set of records. They refused it as `IR standard operator SequencesSeq`.
- `--strategy symbolic-path` checks a configuration that names no invariant, for deadlock and evaluation errors, and accepts `CHECK_DEADLOCK TRUE`. It refused both.
- `--strategy symbolic`, `symbolic-path` and `compiled` enumerate `x \in SUBSET S` in `Init` for a set `S` of scalars. They refused it as `Init choice over a non-atomic set`.
- In the default profile, `ToString` and `ToJson` give one text for `""` and `<<>>`, which TLA+ makes one value: `ToString("")` is `"<<>>"`. An assumption such as `"" = <<>> => ToString("") = ToString(<<>>)` failed. `--compat=tlc` is unchanged. See [D-062](docs/tlc-differences.md#d-062-values-tla-leaves-unspecified).
- The symbolic strategies read `CHOOSE` over records, tuples and sets, in Core's order, instead of refusing it as members of more than one scalar kind.
- `Contains`, `IsPrefix` and `IsInjective` report `unspecified-value` where the answer depends on an equality TLA+ leaves open, and answer where every way of deciding it agrees; they refused with `undecided-unspecified-dependence`. The trace validator compares `@@` keys as `dive check` does.
- The symbolic strategies read `r["a"]` as the field of a record instead of refusing it.
- `dive validate-trace` no longer confirms a Next error with deciding code 2103 where TLC may report 2147, the fingerprint failure of a function or tuple.
- The symbolic strategies call the pinned Hanoi `Bits.class` override, as `dive check` and TLC do. They evaluated the placeholder TLA+ body of `Bits!And`, so `symbolic`, `compiled`, `auto` and `symbolic-path` could report success on a model that violates an invariant, or a counterexample that failed validation.
- `dive check` refuses a model that uses Apalache's `Gen` or `Guess` by name. It evaluated the placeholder definitions in `Apalache.tla`, such as `Gen(n) == {}`, and could report success for a spec with a violation. `--compat=tlc` keeps TLC's result. See [D-064](docs/tlc-differences.md#d-064-apalaches-gen-and-guess).
- The symbolic strategies answer comparisons of tuples of different lengths, which are unequal whatever they hold, and in the default profile `"" = <<>>`, which is TRUE.
- `--strategy symbolic --refine-domains` is faster on models that learn many set members, such as PaxosLease: each layer tests the unions of the members not yet learned instead of each member. Results are unchanged.
- `dive check` reports TLC's evaluation error for a tuple pattern over a non-tuple, such as `\A <<v>> \in {0, 1} : TRUE`; it could stop with `internal error: a stale handle was read while compiling`. `UNION` of a number, string or Boolean in a comparison now reports an evaluation error; `dive check` did not terminate.
- The symbolic strategies leave a sequence, tuple or record unchanged under `EXCEPT` at an integer index or field name outside its domain, and update a tuple or sequence held as a whole value.
- `--strategy symbolic-path` builds the relation of a model whose layout it has to grow much faster when many assignments can leave the layout: it keeps their sources apart instead of building their union. Results are unchanged.
- `--strategy compiled` also checks a model whose type invariant gives no finite layout over a layout inferred from `Init`, growing it as the search leaves it. It refused with `expected a configured finite layout invariant named TypeInvariant`. `SYMMETRY` over an inferred layout is still refused.
- `--property-proof` reports a reachable deadlock as `verdict: "deadlock"` with a validated trace (exit code 11) instead of an inconclusive proof, and reports deadlock as `proved` when the only stuck states of the proved set are unreachable. When an invariant it could not prove fails or errors first, it reports that failure, as TLC does.
- When the type invariant gives no finite layout (`x \in Nat`, a variable it does not declare, or none at all), `--strategy symbolic` and `--property-proof` infer one from `Init` instead of refusing. `symbolic-path` grows an inferred layout as far as the path bound, so a bounded counter no longer ends in `cannot certify inferred finite layout`.
- `--strategy symbolic` bounds a variable the type invariant omits from a constant equality or membership in `Init`, such as `s = UNION {A, B}`. The released EmergencyCall solution configurations were refused for this.
- The symbolic strategies leave a record unchanged under `EXCEPT` at a tuple that is no field name, as TLA+ and Core do; TLC stops with an error ([D-068](docs/tlc-differences.md#d-068-except-on-a-record-at-a-tuple)).
- Under `SYMMETRY`, the symbolic strategies report orbit counts when model values occur inside set members or set-valued function indexes, such as `x \subseteq {{s} : s \in S}`. `symbolic` and `compiled` reported the unreduced `distinct` and `generated` counts with a success verdict; `compiled` now refuses these models by name. A symmetric `Next` whose witnesses group differently under a renaming is no longer refused as `asymmetric action witnesses`. A variable over a set of sets can be assigned a member of it, and a whole-values quantifier with a tuple pattern is refused instead of binding the member itself.
- The symbolic strategies read an operator argument that can fail, such as `Pick(f[x])`, where the body uses it, as TLC reads it.
- Under `SYMMETRY`, the symbolic strategies no longer refuse an `EXCEPT` at an index held in a variable, such as `f' = [f EXCEPT ![x] = 2]`, as `asymmetric action witnesses`, or a union with a set member held in a variable, such as `x' = x \cup {y}`, as `set assignment outside finite layout`. Both checks also compared the unused codes of the variable, which no state holds. Some other symmetric actions refused the same way, such as `q' = <<a, 3 - q[2]>>` over `P \X {1, 2}`, are now counted.
- The symbolic strategies stop a quantifier over integers or Booleans at the binding that decides it, in TLC's order, so a partial operator in a later binding no longer refuses the model.
- The symbolic strategies read a second primed assignment of a variable, or `UNCHANGED` of an assigned one, as a test of its value, as TLC does, instead of refusing it.
- `--property-proof` no longer lists an invariant as implied when its definition can fail on the proved set and `Next` read it first; it is unchecked and the run is `unsupported`. It reported `inductive-safety` and exit code 0 where `dive check` stops with an evaluation error on a state a `CONSTRAINT` excludes.
- Named induction reads each candidate conjunct where the ones before it hold, and actions from the states the candidate admits, so a partial operator that fails only elsewhere no longer refuses a valid proof.
- The symbolic strategies no longer report success for `EXCEPT` on a function with a key of another kind than its domain, such as `!["a"]` on a function over integers, where TLC and `dive check` stop with an error.
- `--strategy occupancy --write-predicate` writes a support file only when it is inductive; otherwise the row carries `predicate_not_written`. `--strategy finite-induction` keeps exit code 12 and one verdict row when `--trace` cannot be written, and `--verify-predicate` reports a resource limit as `stopped` (exit code 5) instead of an inconclusive proof.
- `--strategy symbolic-path --k-induction` exits 3 when the induction step does not close (`induction-inconclusive`); it exited 0, so a script read an unproved model as passed. `executions-too-short` exits 0, as Core's bounded path does.
- Every symbolic strategy and library call has a default memory budget and ends `stopped` with exit 5 instead of running out of memory. Only `auto` had one. `--max-memory auto` is accepted. The default is half of physical memory, or of the control group's limit where that is lower. `dive check` without a strategy keeps its default, half of physical memory.
- `--strategy auto` runs Core with what is left of the budget when the finite strategy it picked then refuses or runs out of decision-diagram nodes, and names the reason. It also keeps its finite strategies under `DIVE_COMPAT=dive`, `--compat=dive` and `--max-memory auto`, which sent it to Core.
- `--strategy symbolic-path --k-induction` retries with an inferred layout when a partial operator fails only during induction over an automatically selected layout such as `TypeOK`. It still reports the named refusal for a failure on a reached layer or with an explicitly selected layout. See [bounded paths](docs/user/symbolic.md#bounded-paths-and-k-induction).
- Symbolic checks can evaluate an `EXCEPT` whose index uses a `CHOOSE` with no witness on an unreachable action. They still refuse by name when the search reaches a state that evaluates the choice without a witness.
- The symbolic strategies read guards that look up a Boolean in a stored record or function, such as `coordinator.request[i]`. A disjunction counts each enabled arm before successor assignments are complete. Functions constructed in the guard can still refuse by name when their bodies can branch.
- Core makes tuple membership faster, including edge lookups in Sailfish. It reuses a proof of the compared tuple shapes when the stored set supports one. The three-valued kernel handles comparisons whose outcome depends on an unspecified equality.
- `dive validate-trace` rejects a trace that claims to reach a state whose set identity TLA+ leaves unspecified, including a set nested inside a record. These traces could validate when the property did not read that value. See [independent trace validation](docs/user/traces.md#what-validation-checks).
- Core, trace replay, and symbolic checking in the default profile read `@` inside a `LET` operator or `LAMBDA` from the EXCEPT update where the operator is written. `AtLet` now checks `Other` on all three states. Under `--compat=tlc`, Core and trace replay read the caller's `@`, and symbolic checking refuses a read across updates. See [D-063](docs/tlc-differences.md#d-063-lexical-except-binding).
- The symbolic strategies read a `LET` operator or `LAMBDA` as a closure over the expression it is written in: its bound variables, `LET` values and `@` are the ones where it is written, wherever it is applied. They refused a `LAMBDA` that read such a name as `captured local`. A function on `1..n` is the tuple of its values, so `[i \in 1..0 |-> v] = <<>>` holds and a filter over `[1..n -> S]` ranges over tuples. The Examples `EinsteinRiddle` on the bounded symbolic path reports `FindSolution` violated in its initial state with a validated trace; it refused with `filter over a non-atomic set`.
- The symbolic strategies check a symmetric invariant that reads `f[x]` through a state variable `x` over model values, under `SYMMETRY`, when the model values do not fill the bits that encode them, such as three values in two bits. They refused it as `asymmetric Init, constraint or invariant`, or as `asymmetric action witnesses` for a guard such as `f[x] < 2`, because the check also compared the unused codes of `x`, which no state holds. The check now compares `Init`, the constraint, the invariants and the action guards on the states without unused codes, and one that is asymmetric on those states is still refused.
- The symbolic strategies read a tuple or a sequence at an index that depends on the state, such as `t[i]` with `t` and `i` chosen in `Init`, by reading it at each value of the index under its condition, as they already read functions. They refused with `symbolic function index or binder element`. A spare layout code of such an index now refuses with `function index on a spare layout code` where a legal state holds it, instead of being skipped.
- The symbolic strategies read `EXCEPT` with an index that depends on the state, such as `[Proc EXCEPT ![Home].CacheState = "CACHE_I"]` with `Home` chosen in `Init`, by updating the function at each value of the index under its condition. They refused with `symbolic function index or binder element`. An index outside the function's domain now leaves the function unchanged, as `dive check` and TLC give; it refused with `EXCEPT index outside finite function domain`.
- The symbolic strategies read an `IF`, or a state-dependent `EXCEPT`, whose alternatives are a Boolean expression and a Boolean read from the state, such as `IF Dir.Dirty THEN [Dir EXCEPT !.Dirty = FALSE] ELSE Dir` or `[published EXCEPT ![index] = Xor(TRUE, @)]`. They refused with `mixed-type IF`. A Boolean and a string alternative make a value of either kind; comparing it with a string still refuses by name, as do a set and a scalar. The Examples `FlashProtocol/APFlashWithMutex` and `Disruptor/APDisruptor_MPMC` get past this refusal on the bounded symbolic path.
- `dive check` answers a membership of a value in a set of functions, records, tuples or sequences, or in `SUBSET S`, of whose elements it is not the kind, as TLA+ does: `1 \in {1} \X {}` and `1 \in [a : {}]` are FALSE because the set is empty, and `1 \in [{1} -> {2}]`, `1 \in Seq({1})` and `1 \in SUBSET {}` stop with `unspecified-value`. They stopped with TLC's evaluation error. `Contains`, `IsPrefix` and `IsInjective` are strong-Kleene: `Contains(<<TRUE, 1>>, 1)` is TRUE and `IsPrefix(<<TRUE, 2>>, <<1, 3>>)` is FALSE, which stopped at the open comparison. `--compat=tlc` is unchanged. See [D-062](docs/tlc-differences.md#d-062-values-tla-leaves-unspecified).
- The symbolic strategies read an `Integers` comparison as an arm of a disjunction in an action, such as MissionariesAndCannibals's `IsSafe(S) == \/ S \subseteq Cannibals \/ Cardinality(S \cap Cannibals) =< Cardinality(S \cap Missionaries)` under `EXTENDS Integers`. They refused it as `unsupported action guard: Apply`; the same comparison from `Naturals` was already read. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read an `Integers` comparison as an arm of a disjunction in an action, such as MissionariesAndCannibals's `IsSafe(S) == \/ S \subseteq Cannibals \/ Cardinality(S \cap Cannibals) =< Cardinality(S \cap Missionaries)` under `EXTENDS Integers`. They refused it as `unsupported action guard: Apply`; the same comparison from `Naturals` was already read. Overlapping arms of such a disjunction inside an operator body, as in `IsSafe` where both arms hold for the empty set, now count one witness each, as TLC walks them, where they refused as `unsupported action guard: overlapping boolean alternatives`; a constant definition without arguments is read as one value, as TLC evaluates it once before the search. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read through instances that bind one module's variable to different root variables, such as `InChan == INSTANCE Channel WITH chan <- in` and `OutChan` in InnerFIFO. They refused these as `unsupported captured role`. Each instance is written out as by hand; bindings to expressions or operators, `ENABLED`, recursion and `LET` under such an instance keep a refusal that names them. See [what is refused by name](docs/user/symbolic.md#what-is-refused-by-name).
- `dive check` with several workers expands a level with fewer states than workers on one thread instead of waking the worker pool for it. A 1,100,000-state counter, one state per level, took 7.8, 9.1 and 13.2 seconds at two, four and eight workers against 0.4 at one, and now takes 0.4 at each.
- `dive check` no longer measures the whole value store after every breadth-first level to decide whether to reclaim it; it keeps a running bound and measures only when the bound passes the trigger. A 1,100,000-state counter, one state per level, took 8.7 seconds at one worker and now takes 0.4; at four workers it took 21 and now takes 9.
- The symbolic strategies read a primed expression, such as APSyncTerminationDetection's `terminationDetected' \in {terminationDetected, terminated'}`, with each variable in it taken from the successor as the conjuncts to its left have assigned it, as TLC reads it. They refused it with `IR expression Prime`. A variable not yet assigned, a prime inside a primed expression, and a prime over an operator argument or `LET` value bound outside it to a state-level expression, including a `LET` value read where it is used, are refused by name. See the [symbolic guide](docs/user/symbolic.md).
- The symbolic strategies read a conjunct of an action that applies a standard operator, such as `IsPrefix(<<"SYN">>, network[local])`, as one test, and read `SequencesExt`'s `IsPrefix` as its definition. They refused with `nondeterministic standard action guard` for any standard operator but `<`, `<=`, `>` and `>=`. An operator they do not implement still refuses by name, as do elements of different kinds. The Examples `tcp/APtcp` gets past this refusal on the bounded symbolic path.
- The symbolic strategies read `UNCHANGED` of a tuple that holds another tuple or a definition of one, such as `UNCHANGED <<InvMsg, PrevData, pendVars>>` with `pendVars == <<PendReqSrc, PendReqCmd, Collecting>>`, as keeping every variable in it. They refused with `UNCHANGED of non-variable`; a constant or other expression inside still refuses so. They also read a Boolean field of a state variable, or of its function's value, such as `/\ Dir.Pending`, as one action guard; they refused with `unsupported action guard: RecordSelect`.
- `dive check` certifies a safety-only `VIEW` from the search's own graph instead of a second search over the `VIEW` classes. A 1,100,000-state counter with deadlock checking took 13 seconds at one worker and now takes 4.5; at four workers it took 25 and now takes 12.
- `dive check` checks a model whose `VIEW` drops the common prefix of the sequences of one function, such as the Examples `MCDistributedReplicatedLog`'s `DropCommonPrefix`, by proving that each class behaves the same whatever the dropped prefix is. Invariants, action properties and temporal properties that read only the rest of the sequences hold with TLC's counts, and a violation is reported with a lasso that closes on the loop's first state with a sequence inserted after its common prefix, which `dive validate-trace` checks (trace format version 10, `shift`). Under such a `VIEW` the masking certificate failed, so these checks ran on the full state space or refused. `--compat=tlc` refuses a property that reads the length of a dropped prefix, which TLC's 32-bit integers bound. See [Temporal properties with a VIEW](docs/user/temporal.md#temporal-properties-with-a-view).
- `dive check` handles values TLA+ leaves unspecified by one rule. It answers what TLA+ determines, where TLC errors: `{1} = 1` is FALSE, `TRUE \in {1, TRUE}` is TRUE, and `\E x \in {TRUE, 1} : x = 1` is TRUE. Where the result depends on an identity TLA+ leaves open, such as `TRUE = 1`, `<<1>> = [a |-> 1]` or `Cardinality({TRUE, 1})`, it stops with the `unspecified-value` evaluation error at TLC's exit code, naming both outcomes; it never builds a set whose identity depends on one. Connectives, `IF` and quantifiers are strong-Kleene in `Init`, `Next` and `ASSUME` as in invariants, so `(TRUE = 1) /\ FALSE` is FALSE everywhere, and `Cardinality({TRUE, 1}) > 0` is TRUE. Specs whose result depends on such a value, such as `graph-empty-product/LazyProductHistory`, now stop where TLC does. Such a set may be part of another value, such as a set element, a record field or a function-set domain: `TRUE \in [e |-> {TRUE, 1}].e` is TRUE and `Cardinality([{TRUE, 1} -> {0}])` is 1, while `Cardinality([e |-> {TRUE, 1}].e)` and `Cardinality([{TRUE, 1} -> {0, 1}])` stop. They reported 2 and 4. Set operators read such a set as written, so `"none" \in Nat \cup {"none"}` and `TRUE \in {x \in {TRUE, 1} : x = TRUE}` are TRUE. When connectives alone do not decide, `dive check` evaluates the expression again under each consistent way of deciding the equalities it meets, and answers when every way agrees: `{TRUE, 1} \in SUBSET {TRUE, 1}` and `Cardinality({TRUE, 1}) \in {1, 2}` are TRUE, while `"a" \in Nat` stops with `unspecified-value`. An action whose next value depends on such an equality stops with `unsupported: state identity depends on an unspecified value`, and a step between states storing `<<TRUE>>` and `<<1>>` counts as a change for `[A]_v`, `WF_v` and `SF_v`, while a subscript whose own value is open but kept by the step does not change. An operator with an effect in a branch of an `IF` whose condition TLA+ leaves open stops with `unsupported: effect-in-unspecified-branch`. `--compat=tlc` is unchanged. See [D-062](docs/tlc-differences.md#d-062-values-tla-leaves-unspecified).
- `dive check` no longer certifies a `VIEW` for an invariant that compares functions whose keys TLA+ may identify, such as `[a |-> k] = <<k>>` when the `VIEW` drops `k`: the result depends on `"a" = 1`, so the check runs on the concrete graph and stops with `unspecified-value` as it does without the `VIEW`.
- `dive validate-trace` accepts an action-property violation under a `VIEW` whose last state fails an invariant when an earlier state of the trace has the same `VIEW` value: the search does not check invariants on a state whose `VIEW` value it has already recorded. It rejected the trace, which `dive check` reports and TLC agrees with. When no earlier state shares the `VIEW` value, it reports the trace as undecided instead of invalid.
- `dive check` reports an invariant that fails to evaluate on an initial state inside a tuple, record or function value, such as `s[1]` on `s = <<>>`, as a plain evaluation error in the default profile: `TLC_NESTED_EXPRESSION` (2103), with TLC's message, state and exit 75. It added a note that the class was unproved, and the conformance harness counted the model as unsupported. TLC reports `TLC_FINGERPRINT_EXCEPTION` (2147) there, a class that depends on how TLC built the value ([D-061](docs/tlc-differences.md#d-061-general-class-at-an-initial-invariant-error)); under `--compat=tlc` the note remains.
- `dive check --strategy symbolic --property-proof NAME` now checks deadlock on the set it proved, unless the configuration says `CHECK_DEADLOCK FALSE`. It reported `inductive-safety` for a model `dive check` finds deadlocked. The row's `deadlock` is `proved` when every state of the set that satisfies the `CONSTRAINT` enables an action; otherwise it is `unchecked`, and the run ends `unsupported` (exit code 3). See [Prove one invariant](docs/user/symbolic.md#prove-one-invariant).
- The symbolic strategies read a `LET` value whose definition can fail, such as a `CHOOSE` with no witness in some states, where the `LET` body uses it, as TLC does, so each use's guard counts. A `LET` standing before the disjuncts that guard its uses was refused with the partial operator's reason, such as `CHOOSE with no element satisfying its predicate`, where Core succeeds; a use that reaches the failure still refuses by name. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The symbolic strategies read a `LET` value whose definition can fail, such as a `CHOOSE` with no witness in some states, where the `LET` body uses it, as TLC does, so each use's guard counts. A `LET` standing before the disjuncts that guard its uses was refused with the partial operator's reason, such as `CHOOSE with no element satisfying its predicate`, where Core succeeds; a use that reaches the failure still refuses by name, as does a value read under more than 1,024 distinct contexts. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- `dive check` decides `WF_v(A)`, `SF_v(A)` and `ENABLED <<A>>_v` when `A` leaves a variable of `v` without a primed value and `v` is that variable or a tuple containing it, directly or through definitions, operator arguments, `LET` and `INSTANCE`. This holds wherever `ENABLED` is evaluated, including invariants, constraints and the state predicates of temporal properties. It refused fairness with DIVE-L0033 "the identifier h is either undefined" and reported a 2280 error elsewhere; TLC stops with "The action formula A appearing in a WF_v(A) or SF_v(A) operator does not specify the primed value". Other subscripts that read such a variable are refused by name. Under `--compat=tlc`, a literal `ENABLED` in a safety check reports that TLC error and fairness is refused by name ([D-060](docs/tlc-differences.md#d-060-enabled-of-a-subscripted-action-that-leaves-a-primed-variable-free)).
- `dive check --strategy symbolic --property-proof NAME` now checks every other configured invariant on the set it proved for `NAME`. It reported `inductive-safety` for `NAME` while another invariant could fail, where `dive check` reports the violation. An invariant the set implies is listed in `implied_invariants`; one it does not, or whose reading refuses, is listed in `unchecked_invariants` with its reason, and the run ends `unsupported` (exit code 3). See [Prove one invariant](docs/user/symbolic.md#prove-one-invariant).
- `dive check` proves a temporal property's `VIEW` certificate in a few evaluations when the `VIEW` reads a large function-valued variable whole or one argument of it. A `VIEW` over a 16,000-entry function took 17 seconds and now takes under a tenth of a second; the set of models it certifies is unchanged.
- `dive check` reports a violation under a certified `VIEW` when a property's `<<A>>_v` reads data the `VIEW` drops in `v` but `A` is false on those steps, with a loop that closes on the `VIEW`. It refused with a temporal validation failure.
- `dive check` no longer reports success for an action property `[][A]_v` under a `VIEW` that drops data `A` reads. With no other temporal property, the search checked `A` only on the steps out of the states the `VIEW` keeps, as TLC does, so `[][c' # 0]_vars` held although the step out of `c = 2` violates it. Such a success is now checked on the full state space, in both profiles, with `view_liveness` naming the action property; a violation found under the `VIEW` is reported as before ([D-058](docs/tlc-differences.md#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)).
- `dive check` no longer reports success for an `INVARIANT` or a `[]P` property under a `VIEW` that drops data it reads. The search checked them only on the states the `VIEW` keeps, as TLC does, so `INVARIANT c # 2` held although a merged state has `c = 2`. A success now stands only when dive proves that the invariants read no dropped data, also on states a `CONSTRAINT` or `ACTION_CONSTRAINT` excludes; otherwise the check runs on the full state space, in both profiles, with `view_liveness` giving the reason. The same now holds for a `PROPERTY`'s initial predicate, for deadlock, and for invariants and action properties beside a temporal property. An evaluation error that only a merged state raises, such as `1 \div (h - 5)` with a dropped `h`, is now reported instead of hidden. A success under a `VIEW` with nothing configured to check is proved too, so an error in `Next` that only a merged state raises is also reported. A `VIEW` used as an abstraction, such as `View == x % 2` over an unbounded counter, cannot be proved, so its run is refused by name (`a VIEW whose classes may differ: ...`) when the full state space does not finish, where it reported TLC's success. A violation found under the `VIEW` is reported as before ([D-058](docs/tlc-differences.md#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)).
- `dive check` no longer reports success for an action property `[][A]_v` under a `VIEW` that drops data `A` reads. With no other temporal property, the search checked `A` only on the steps out of the states the `VIEW` keeps, as TLC does, so `[][c' # 0]_vars` held although the step out of `c = 2` violates it. Such a success now stands only when dive proves that `A` reads no data the `VIEW` drops; otherwise it is checked on the full state space, in both profiles, with `view_liveness` giving the reason (with `--checkpoint` or `--recover` it is refused by name). A violation found under the `VIEW` is reported as before ([D-058](docs/tlc-differences.md#d-058-liveness-under-a-view-that-merges-states-that-behave-differently)).
- The symbolic strategies read a set map whose elements are sequences or tuples that depend on the state, such as `q' \in {Append(q, v) : v \in 1..2}`. They refused it with `set map of compound values`. Equal sequences from different bindings are one member; an element with more than 16384 alternatives is refused with `sequence operator exceeds 16384 alternatives`. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- `dive check --strategy finite-induction --verify-predicate` reads a certificate that starts with a UTF-8 byte order mark, and reads `-0` as the integer 0. It refused the first with `invalid JSON at byte 0` and the second with `JSON integer beyond 64 bits`. UTF-16 and UTF-32 text, `NaN`, `Infinity` and lone surrogates are still refused. See [finite-induction certificates](docs/user/symbolic.md#finite-induction-certificates).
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
- The symbolic strategies bind `\E`, `\A` and set builders over `SUBSET S` for a finite set of scalars `S`, such as bcastFolklore's `\E msgs \in SUBSET (Proc \X M)` and MissionariesAndCannibals' `\E S \in SUBSET who_is_on_bank[bank_of_boat]`, walking every subset. They refused these with `binder over a non-atomic set`. A powerset of more than 4096 subsets is refused by name. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The symbolic strategies call an operator passed to an operator parameter, such as APCigaretteSmokers' `ChooseOne(Ingredients, LAMBDA x : smokers[x].smoking)` or `Twice(Inc, x)`, including a parameter passed on to another operator. They refused it with `operator argument`. A `LAMBDA` that reads a bound name around it is still refused, as `captured local`. See the [symbolic guide](docs/user/symbolic.md).
- `dive check --strategy symbolic-path` without `--type-invariant` or a `TypeInvariant` operator takes the finite layout from the first configured invariant that bounds every variable finitely, such as `TypeOK`, and checks again over a layout inferred from Init when a state leaves it. It always inferred the layout, which refused models whose Init does not show every value, such as `x \in {0}` with `TypeOK == x \in 0..3`. The row's new `layout` field says which was used. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- `dive check --strategy symbolic` accepts an action that leaves the finite layout only from states the search never reaches, such as CoffeeCan's `!.black = @ + 1` from `black = 5, white = 2` when `black + white <= MaxBeanCount` always holds. It refused such a model with `scalar assignment outside finite layout`; now it records the states the step leaves from and refuses with `reachable source emits an assignment outside finite layout` only when it reaches one that the `CONSTRAINT` admits. APCoffeeCan and APnbacg_guer01 now agree with Core's counts. The compiled, occupancy and property-proof routes, and any check under `SYMMETRY`, keep the old refusal. See the [symbolic guide](docs/user/symbolic.md#the-finite-layout).
- `dive check --strategy symbolic-path` without `--type-invariant` or a `TypeInvariant` operator takes the finite layout from the first configured invariant that bounds every variable finitely, such as `TypeOK`, and checks again over a layout inferred from Init when a state leaves it. It always inferred the layout, and refused a counter such as `x < 20 /\ x' = x + 1` from `x = 0` with `cannot certify inferred finite layout` after eight growth trials, although `TypeOK == x \in 0..20` bounds it. The row's new `layout` field says which was used. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- `dive check --strategy symbolic`, `compiled` and `occupancy` without `--type-invariant` or a `TypeInvariant` operator read the finite layout from the first configured invariant that bounds every variable finitely, such as `TypeOK`, and name it in the row's `layout`. They refused with `expected a configured finite layout invariant named TypeInvariant`, which they still do when no invariant declares a layout. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The symbolic strategies accept an `Init` choice from a set of records with function fields, such as ACP_SB's `coordinator \in [request : [participants -> {FALSE}], alive : {TRUE}, ...]`, enumerating every record. They refused it with `Init choice over a non-atomic set`, or, when the layout was read from `Init`, with `nonconstant domain`. More than 100000 initial records are refused by name. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The symbolic strategies accept an `Init` choice from a set of records with function fields, such as ACP_SB's `coordinator \in [request : [participants -> {FALSE}], alive : {TRUE}, ...]`, enumerating every record. They refused it with `Init choice over a non-atomic set`, or, when the layout was read from `Init`, with `nonconstant domain`. More than 100000 initial records are refused by name. On a bounded path whose layout is read from `Init`, a Boolean that `Init` gives one value, such as `alive : {TRUE}`, now compares with `TRUE` and `FALSE`; it was refused as `mixed-type equality`. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- `dive check` reports a temporal property that every behavior violates, such as the constant-FALSE `\E i \in {} : []TRUE`, as TLC does: it stops at the first expanded state and reports the violation (2116) with a one-state `bad-prefix` counterexample and TLC's counts there, exit 12 under the TLC exit convention. It explored the whole graph and reported a lasso, exit 13, with different counts. The same holds for forms such as `~<>TRUE` and `[](\E i \in {} : <>TRUE)`, and alongside properties that are only invariants or actions. A fair specification or several temporal properties keep the lasso. See [final checking](docs/user/temporal.md#final-checking-in-the-tlc-profile).
- `dive check` stops a safety-only temporal property, such as `[](x = 1 => [](x = 1))`, once the explored graph holds a prefix that no behavior can extend to satisfy it and the states at that prefix's depth have been expanded, so a deadlock or invariant violation there is still reported first, and reports that shortest prefix as a `bad-prefix` counterexample (2116, exit 12 under the TLC exit convention) once the trace validator refutes it. It explored the whole graph and reported a lasso, exit 13. TLC also ends with a finite trace, but at its own bookkeeping point, so the trace length and, on large models, the counts can differ ([D-055](docs/divergences.md#d-055-early-stop-on-a-safety-only-property)), in both profiles. See [final checking](docs/user/temporal.md#final-checking-in-the-tlc-profile).
- `dive check` reports an empty bounded `\A` property, such as `\A i \in 1..0 : []<>(x = i)`, as TLC's start-up tautology with verdict `evaluation-error`, as for other tautologies. It was labeled `model-error`.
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
- The symbolic strategies also decide membership in nested function sets and in filters over `Nat` or `Int`, such as `[S -> [T -> Nat]]` and `[Jug -> {n \in Nat : n > 0}]` (APDieHarder, APCRDT), value by value: a filter's predicate is read only for the values in its source set. They refused these as `IR standard operator NaturalsNat`. See [the finite layout](docs/user/symbolic.md#the-finite-layout).
- The symbolic strategies now accept a configured constant whose value is a tuple or a set of tuples, such as APChangRoberts' `Id <- IdVal` with `IdVal == <<3, 1, 2>>` and APspanning's set of process pairs. They refused it with `configured value outside model-value or finite set fragment`. A tuple whose component is a set or a function is refused with `tuple components must have finite scalar values`. See the [symbolic preview](docs/developer/symbolic-preview.md).
- The symbolic strategies now accept a configured constant whose value is a function, such as `Capacity <- CapacityVal` with `CapacityVal == [j \in JugVal |-> ...]` in the Apalache-style configurations of the Examples. They refused it with `configured value outside model-value or finite set fragment`. The constant is applied as a function; selecting a field of it, or comparing it with a record literal, is refused by name. See the [symbolic preview](docs/developer/symbolic-preview.md).
- The symbolic strategies read a declaration that a nested instance binds to itself, as `R == INSTANCE Reachable` does for the constants ParReach and Reachable both extend. They refused the specification's roles with `unsupported captured role`.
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

- `dive check --strategy compiled` checks models with a `CONSTRAINT`, which it refused with `state constraints in compiled checking`. See the [symbolic guide](docs/user/symbolic.md).

- **Breaking:** dive spells its own cancellation values in American English. Reports write the stop resource `"canceled"` (was `"cancelled"`) and the simulation trace class `statistics.trace_classes.canceled` (was `cancelled`), and the stop message reads `canceled during <phase>`. Library callers use `dive_runtime::Resource::Canceled`, `dive_sim::Outcome::Canceled` and `dive_sim::TraceClasses::canceled`. Reports carry `schema_version: 5` (`dive_api::REPORT_SCHEMA_VERSION`); the spelling is the only incompatible change in schema 5 so far. A reader that matches the old value must accept the new one; see [report compatibility](docs/user/reports-and-errors.md#report-compatibility).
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

- `dive check` ignores a module-scoped configuration value on an operator TLC
  implements in Java, such as `Nat = [Naturals] {0, 1}`, as TLC does. It used
  the value and could report success for a spec that TLC finds violating.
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
- Ctrl-C, `SIGTERM` or `SIGHUP` now stops a Core `dive check` with a `stopped` report (resource `canceled`, exit 5), as a spent `--time-limit` does; it ended the process with no report. A second signal ends it at once. `--strategy auto` falling back to Core reports the same way. See [checking](docs/user/checking.md).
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

### Breaking changes

- Command reports use `schema_version: 5`. Readers should accept `canceled` as the stop resource and as the simulation trace-count field. Rust callers use the corresponding `Canceled` variants and `TraceClasses::canceled`. See [report compatibility](docs/user/reports-and-errors.md#report-compatibility).
- Symbolic strategies share the `dive check` exit table. Update scripts to handle invariant violations as exit 12 by default or 10 under `--exit-codes native`, deadlocks as 11, refusals and inconclusive proofs as 3, internal errors as 4, and stops as 5. See [symbolic exit codes](docs/user/symbolic.md#exit-codes).

### Changed

- The symbolic strategies need no separate worker, compiler or toolchain, and `--strategy compiled` no longer compiles code at run time.
- `--strategy auto`, when it selects Core, runs Core with the requested store and output format and reports Core's result.
- Signed predicates and receipts are bound to the dive release that made them; after an upgrade they are checked in full once. See [proof key](docs/user/symbolic.md#proof-key).

## 0.2.1

A maintenance release of 0.2.0. Checking behavior, reports and performance are unchanged.

### Fixed

- `cargo install dive-cli --locked` and the release archives now build with `serde_json` 1.0.157 instead of 1.0.151. This picks up the fixes for [RUSTSEC-2026-0649](https://rustsec.org/advisories/RUSTSEC-2026-0649.html) (a `RawValue` read from a map skipped JSON validation), [RUSTSEC-2026-0650](https://rustsec.org/advisories/RUSTSEC-2026-0650.html) (parsing a deeply nested `Value` could overflow the stack) and [RUSTSEC-2026-0659](https://rustsec.org/advisories/RUSTSEC-2026-0659.html) (a `bool` map key could produce an error message that is not valid UTF-8).

### Changed

- The repository is now [jeffreykentjr/dive](https://github.com/jeffreykentjr/dive). The crates.io pages, crate READMEs and release download URLs point there; links to the previous location redirect.
- The license names Jeffrey Kent as the copyright holder. The terms are unchanged.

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
- `dive simulate` marks a trace that stops early at a state with no admitted successor (deadlock checking off, where TLC's simulator also ends the trace) with the new version-8 `terminal` ending. Validation regenerates every successor of the last state and accepts the word only if none is admitted and every excluded successor satisfies the invariants and action properties; a sampled `deadlock` gets the same check. Previously such a trace was labeled `behavior`, as if cut short at the depth.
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
