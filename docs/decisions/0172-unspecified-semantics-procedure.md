# 0172: Deciding semantics TLA+ leaves unspecified

- **Status:** accepted (owner, 2026-12-14)
- **Date:** 2026-12-12

## Context

TLA+ is untyped set theory. Every well-formed expression denotes a value. A
silly expression such as `1 = "a"`, `TRUE = 1` or `3 + TRUE` also denotes a
value, but TLA+ does not say which one. Lamport's rule for specs is that "the
truth of a correct formula cannot depend on the meaning of a silly expression"
(Specifying Systems §6.2). "A specification is incorrect if whether or not some
particular behavior satisfies it depends on the meaning of a silly expression"
(§14.1). TLC's comparability rule aims at the same target: "two values should
be comparable iff the semantics of TLA+ determines whether or not they are
equal" (§14.2.1). It reaches it only roughly, with errors that depend on
element order and on how a value was built.

dive has no written procedure for these cases, and the comparison code breaks
the one D-009 states. `crates/dive-eval/src/tla_cmp.rs` and
`crates/dive-core/src/compare.rs` keep TLC's error for a top-level comparison
between kinds (`1 = "a"`). Inside sets and functions, though, they treat
different kinds as unequal. That quietly adopts one model of TLA+, the one in
which Booleans, integers, strings, sets and functions are all disjoint. The
result is a verdict wherever the answer depends on a silly comparison one
level down:

- `<<1,TRUE>> = <<1,3>>` is FALSE.
- `Cardinality({TRUE, 1}) = 2` succeeds. `crates/dive-api/tests/core_literal_history.rs` pins this.
- D-009's own headline example, `<<1>> \in [a : {1}]`, is FALSE. It holds iff
  `1 = "a"`, so TLA+ leaves it open.

One case is wrong outright. A string is a tuple of characters, so `"" = <<>>`
is TRUE, yet dive answers `Cardinality({"", <<>>}) = 2`.

D-009's approved wording was to "keep the error only where TLA+ leaves the
answer unspecified". D-028's approved text, though, says mixed structured sets
"can produce a validated answer where TLC raises a construction error". The
owner has asked for one procedure that settles such calls from principles above
TLA+ and TLC.

## Decision

Every engine (Core, the dive-eval validator used by `dive-trace`, and the
symbolic engine) applies the levels below, in order. They apply to every
observable: a Boolean that reaches a verdict, a value stored in a state, a
count, a fingerprint, a printed value and a trace. The first level that
decides a case wins.

**Level 0. Fix the theory.** A question is asked of exactly three layers of
fact. Nothing else counts.

1. TLA+'s own definitions (Specifying Systems ch. 16):
   - ZF sets with extensionality, and the CHOOSE axioms;
   - functions with extensional equality; records are functions on finite sets
     of strings; tuples are functions on `1..n`; `<<>>` is the unique function
     with an empty domain;
   - a string is a tuple of characters, and distinct characters are distinct;
   - `BOOLEAN = {TRUE, FALSE}` with `TRUE # FALSE`, and distinct numerals are
     distinct;
   - the moderate Boolean interpretation;
   - standard and community modules as their TLA+ definitions read.
2. The cfg. It chooses the model:
   - `CONSTANT c = v` fixes `c`.
   - An untyped model value is a fresh atom. It is unequal to every other value
     and is not a member of any set built without it, so `m \in Nat` is FALSE.
   - A typed model value is the user's own type assertion. Comparing it outside
     its type is TLC's error, at any depth. Building a set compares nothing, so
     beside a value outside its type it leaves the set's identity open, as
     `TRUE` beside `1` does (rule 1).
   - Overriding a defined operator (`Max <- 4`) transforms the spec. Verdicts
     are about the substituted spec.
3. One chooser that dive declares (Level 4). It is the only fact dive adds.

Facts that hold only in one backend's encoding, such as ZF's `bool = {0,1}`,
are not TLA+ facts.

TLA+'s sets are ZF sets (Specifying Systems §16.1), and ZF includes the axiom
of foundation: no set is a member of itself, directly or through a chain of
memberships. dive uses it. So a value never equals a set that contains it,
however deeply: `{1} = 1`, `{{TRUE}} = TRUE` and `[a |-> {1}] = [a |-> 1]`
are all FALSE. The rule follows set membership only; TLA+ does not say whether
a function is a set, so it does not look inside function values.

**Level 1. Determined by TLA+: answer, even where TLC errors.**
- *Principle:* a result that holds in every model of Level 0 is a fact about
  the spec.
- *Test:* the comparison kernel (below) returns TRUE or FALSE.
- *Examples:*
  - `[a |-> 1, b |-> 1] = <<1>>` is FALSE (the domains differ in size);
  - `<<1,TRUE>> = <<2,3>>` is FALSE (index 1 differs);
  - `TRUE \in {1, TRUE}` is TRUE (reflexivity);
  - `"" = <<>>` is TRUE;
  - `FALSE => x` is TRUE.
- *Source:* Specifying Systems §§14.2.1, 14.7.2, 16.1; Lamport names TLC's
  primitive strings and syntactic CHOOSE as deviations from the semantics
  (§14.6).

**Level 2. Fixed by the cfg: answer, relative to the model.**
- *Principle:* a model check is a claim about the model the user chose.
- *Test:* the result depends only on cfg constants and model values.
- *Example:* an untyped model value `m` gives `m = 1` FALSE.
- *Source:* §14.1 ("we must assign values to the specification's constant
  parameters"); §14.2.1 ("Model values with different names are assumed to be
  different").

**Level 3. The same in every admissible interpretation: answer.**
- *Principle:* supervaluation. A sentence is true when it is true under every
  admissible precisification.
- *Test:* strong-Kleene evaluation yields TRUE or FALSE. If it does not, the
  kernel enumerates the consistent identifications of the silly atoms involved,
  up to one fixed bound. If they all agree, it answers.
- *Example:* `<<TRUE,TRUE>> = <<1,2>>` is FALSE, because `TRUE` cannot equal
  both 1 and 2.
- *Source:* §16.2.1 (validity is truth "regardless of the values we assign");
  the Stanford Encyclopedia of Philosophy on supervaluation; Lamport and
  Paulson 1999 §2.6 ("we don't know and we don't care").

**Level 4. Arbitrary but fixed: pick with the one declared chooser.**
- *Principle:* CHOOSE is Hilbert's epsilon. It is deterministic, and equal sets
  and predicates give equal choices.
- *Test:* the only remaining dependence is on a CHOOSE that has a witness, or on
  a module operator TLA+ defines through CHOOSE (`ToString`, `SetToSeq`,
  `FoldSet`/`MapThenFoldSet`, `FoldBag`).
- *Requirements on the chooser:*
  - There is one chooser, shared by all of those operators, and it gives the
    same answers wherever their definitions call for them.
  - It is extensional: the result depends only on the set and the predicate,
    never on text order, element order or construction history.
  - It is deterministic and named in the report.
  - It treats Booleans, numbers, strings, sets and functions as different
    values (the "disjoint-kinds model"). That reading is consistent, so the
    chooser is a legal model of the CHOOSE axioms. For example, TLA+ only says
    `ToString(TRUE)` and `ToString(1)` are some fixed strings; under dive's
    chooser they differ, so `ToString(TRUE) = ToString(1)` is FALSE. dive
    registers this choice as a divergence and states it in plain words: a
    verdict that depends on which value a CHOOSE picks holds for that chooser,
    just as it holds for the cfg constants. dive does not refuse such verdicts;
    `--choice-audit` (rule 7 below) lets a user recheck one under a second
    chooser.
- *What counts:* a validated counterexample refutes `Spec => Prop`. A pass holds
  for this model.
- *Not covered:* `RandomElement` keeps its approved seeded behavior (D-002,
  D-044). It is a declared TLC extension, not the chooser.
- *Source:* §6.6, §16.1.2; Lamport and Paulson 1999 §2.1.

**Level 5. Depends on an unspecified value: a named error, never TRUE or FALSE.**
- *Principle:* such a spec is incorrect, and saying so is a diagnosis, not a
  limitation.
- *Test:* the kernel returns U, and a consistent identification of the blocking
  atoms changes the result.
- *What dive reports:* the error `unspecified-value`, at the expression's span.
  It names the atom and both outcomes, for example "Cardinality({TRUE, 1}) is 2
  if TRUE # 1 and 1 if TRUE = 1". It maps to TLC's evaluation-error class and
  exit code, so it agrees with the goldens wherever TLC also errors.
- *Source:* §6.2, §14.1.

**Separate from every level: implementation limits.** When the kernel cannot
decide (the enumeration bound is exceeded, or an infinite-set equality is beyond
dive), the result is `unsupported: undecided-unspecified-dependence`, or the
named feature. dive never reports `unspecified-value` without proof. An
implementation limit is never a verdict.

**Level 6. Tool policy, only where Levels 1 to 5 leave latitude that is not a
truth claim.**
- *Scope:* print order, which of several violations at the same depth is
  reported, counts at a stop, and errors on legal constructs that are almost
  always mistakes. Those constructs are:
  - CHOOSE with no witness;
  - `f[x]` outside `DOMAIN f`;
  - `Cardinality` of an infinite set;
  - CASE with no true arm and no OTHER;
  - CASE whose true arms give different values.
- *Tiebreaks:* results independent of order, text and construction route; fail
  loudly; the same behavior in all engines; TLC's behavior where nothing else
  decides, so `--compat=tlc` stays cheap.
- *Source:* §14.2.2 (TLC treats a CHOOSE with no witness as an error "because
  this case almost always arises because of a mistake"); Shore, "Fail Fast";
  Raymond, Rule of Repair and Rule of Least Surprise.

### The comparison kernel

The kernel has one specification and two implementations, in `dive-core` and in
`dive-eval`. They stay separate to keep the validator independent, and one
shared case table drives both. `eq3(a, b)` returns T, F, U(atoms) or
Refuse(feature).

- Identical values are T, before any kind check.
- Primitive pairs:
  - Boolean–Boolean, integer–integer and character–character compare by value.
  - An untyped model value against any other value is F.
  - A typed model value against a value outside its type is TLC's error.
  - Every other pair among Boolean, integer, character, set and function is U.
    Strings, tuples and records are functions.
- Functions: compare the domains first. F gives F. T gives the strong-Kleene AND
  over the points. U gives U.
- Sets: F if the bounds on the two cardinalities do not overlap. Otherwise the
  Kleene AND of both inclusions, where membership is the Kleene OR of `eq3`.
- `x \in S`, where S is not a set, and `DOMAIN` or application on a non-function
  are U.

U is a meta-level value. It propagates through `/\`, `\/`, `=>`, quantifiers,
set filters, ENABLED, CHOOSE scans, and IF with identical branches, so
`(x = "a") \/ TRUE` is TRUE. A CHOOSE scan whose candidate before the first
determined witness evaluates to U is U. No error-catching path may turn U into
FALSE or "disabled": not ENABLED, not constraints, not symbolic-to-Core
fallback. The object logic stays two-valued.

### The reading enumerator

Level 3's enumeration, and Level 5's witness, come from one search
(`dive_value::readings`), which both evaluators drive the same way.

- *Readings.* When a scalar judgment's value is U, it is evaluated again
  under each *reading*: a decision for every open equality (atom) the run
  meets, taken in the order it meets them. Past a run's prefix every atom
  starts distinct, unless only equal is consistent; the next run flips the
  deepest atom whose other value is also consistent. The bounds are 10 atoms
  per reading and 64 readings; past either the judgment is undecided.
- *Combining.* Two readings shown realizable that give different values are
  Level 5, naming both readings. Otherwise one value under every live reading
  is the answer, and one error under every live reading (a CHOOSE with no
  witness, `\div 0`, a silly application) is that error. Values mixed with
  errors, a reading that could not decide, and a bound reached are
  `unsupported: undecided-unspecified-dependence`. A leaf that errs never
  counts toward agreement.
- *Consistency.* A reading is dropped only when it is provably inconsistent.
  The check takes the reading's equalities E and disequalities N over
  explicit values: scalars, and finite sets and functions whose elements,
  domains and points are explicit. It merges E by union-find and closes the
  classes under extensionality to a fixpoint, so `TRUE = 1` also merges
  `<<TRUE>>` with `<<1>>` and `{TRUE}` with `{1}`. It rejects a class that
  holds two values TLA+ determines distinct (two Booleans, two numerals, two
  strings, two sets or functions that differ under the classes) or both ends
  of an atom in N, and a membership cycle among the classes (foundation).
  This is complete for the fragment: when the check accepts, interpret each
  class as one object. Scalars of different kinds in one class are allowed,
  since Level 0 does not fix their representation. Sets and functions in one
  class have equal elements, domains and points under the classes, by the
  closure. Classes the closure did not merge differ in an element or a point,
  or are scalars Level 0 lets differ, so they can be distinct objects, and an
  acyclic membership relation between classes is a well-founded one. That is
  a model of Level 0 in which every decision holds, so the reading is
  realizable. When an end of an atom is not explicit (an infinite set, a
  lazily defined function, a symbolic value), the check answers Unknown: the
  reading is explored, since it is not provably inconsistent, but it is never
  shown realizable, so it never witnesses Level 5.
- *Congruence.* Under a reading, each class is read through its least
  member, so every operation must give the same result for every member. An
  operation that could tell them apart does not decide the reading: CHOOSE
  over a set holding an identified value decides only when exactly one
  element satisfies the predicate; a library operator that reads a value's
  representation (any module outside Naturals, Integers, Sequences,
  FiniteSets, Bags and Strings, apart from `:>`) runs on its arguments
  rewritten with each class written by one chosen member, once for each
  choice (at most 16, each counting toward the bound of 64 readings), and decides only when every run succeeds and the
  results are equal under the reading, or every run stops in one error
  class, which is then its result: a rewritten argument is the same
  value under the reading, and an operator whose result is the same for
  every way of writing the classes is congruent on them; an operator with
  effects refuses; function application and EXCEPT look keys up by class.
- *Partial runs.* `x \in Nat` or `x \in Int`, for an `x` that is no integer
  and that the reading identifies with nothing, decides `x = 0`. When that is
  false, the run assumes `x` is no integer at all, which a model realizes,
  and stands for the readings `x = 1`, `x = 2`, ... it leaves unexplored. A
  partial run can witness Level 5 but never an agreement.
- *Successors.* A guard decided this way lets the action continue once. A
  successor whose value is open stops with
  `unsupported: state identity depends on an unspecified value`.

### Rules that close the gaps the reviews found

1. **One fail-closed check point for value identity.** The canonical builder
   refuses to produce a set, function domain or bag whose element identity
   depends on a U pair. This covers literals, `\cup`, `\cap`, `\`, `UNION`,
   `SUBSET`, `EXCEPT`, `@@`, `:>` and function construction. `{TRUE} \ {1}`
   errors; it is never built in the disjoint model. A named lazy path answers
   membership and quantification over enumerations that are not yet built, so
   `TRUE \in {1, TRUE}`, `\A x \in {TRUE, 1} : x = x` and
   `x \in Nat \cup {"none"}` keep working.
2. **No bypass.** A miss in a hash lookup, sorted search or function-key lookup
   counts as FALSE only when the set's kind shape matches the probe's.
   Otherwise the kernel scans. There is one test per operator that a U pair
   errors and never answers.
3. **State identity.** To count states, spot repeats and close loops, dive
   decides when two states are the same. Fingerprints, deduplication, stutter
   detection (`UNCHANGED`, `[A]_v`, `<<A>>_v`, `ENABLED <<A>>_v`), WF/SF,
   lasso closure and distinct counts must not depend on a silly identity. If a
   variable holds `{TRUE}` in one state and `{1}` in another, TLA+ does not say
   whether those are one state or two; TLC silently counts two.
   - *The audit:* dive keeps the shapes (kind, size, key set) seen at each
     variable position. When two reachable values at one position could be
     equal under some identification, the run ends with
     `unsupported: state identity depends on an unspecified value`, naming the
     variable and the kinds.
   - *Rollout:* the audit ships opt-in first. It becomes the default once a
     full-tier run shows it fires only on specs that really mix kinds in one
     variable; any spec it stops that does not is a bug in the audit.
   - *Default until then:* stutter detection compares stored values by
     identity. In the default profile, a step between states storing
     `<<TRUE>>` and `<<1>>` changes `v` for `[A]_v`, `<<A>>_v`, WF, SF and
     `ENABLED <<A>>_v`, as TLC counts two states (D-062).
   - *Validation:* `dive-trace` validates steps and loop closure with the same
     kernel.
4. **Kleene incompleteness is not a diagnosis.** Level 5 needs a consistent
   witness. The bounded enumeration is normative and identical in every engine.
   It is not optional.
5. **Symmetry.** A SYMMETRY declaration is a user claim, and dive does not
   treat it as a fact. When any canonical-order operation (CHOOSE, FoldSet,
   SetToSeq, ToString or JSON reaching a predicate) picks among two or more
   candidates that contain symmetry-set elements, and its result is not the
   same for every candidate, dive restarts the search unreduced and prints why.
   It does the same when a symmetry model value is named individually in the
   cfg or spec text. It never reports a reduced success it has not proven. The
   test case is the `ForcedValue` operator in SimplifiedFastPaxos.
6. **Strings.**
   - *With the comparison change:* `""` and `<<>>` become one canonical value.
     A string is compared with a function by domain length: lengths that differ
     give F, and equal lengths give U.
   - *Deferred to its own ADR:* a character value kind (`"abc"[2]`, `DOMAIN s`,
     `\o`, Head and Tail on strings), ranked by the refusal histogram.
   - *Order:* an operator that reads a set's elements in canonical order gives
     no result where that order compares values of different kinds, at any
     depth. `1` before `"a"` is dive's convention, and a reading in which
     `"a" = 1` can reverse it.
7. **CHOOSE audit.** An opt-in `--choice-audit` reruns with the reverse
   chooser. Its label is "checked under a second chooser", never "independent
   of the choice".
8. **Cost.** The builder groups elements by determined shape (kind, record key
   set, tuple length), so pairs from groups that are already F are skipped.
   Union checks only the new element. The profile on Paxos-family message sets
   goes in the PR body, and the Core small-tier ratchet runs on the models the
   PR touches.

### Profiles, divergences and soundness

- `--compat=tlc` keeps TLC's comparability checks, first-arm CASE and string
  errors, and changes nothing else.
- Where a level answers and TLC errors (Levels 1 and 3), the standing ADR 0153
  rule applies. dive registers the precise difference in `docs/divergences.md`
  and `docs/tlc-differences.md`, in the same PR.
- The owner has ruled on the cases where this procedure turns a current
  success into an error (the D-028-pinned cases and an overlapping CASE); see
  "Owner rulings" below. A new case of that kind goes to the owner first,
  through `docs/open-questions.md`.
- Statements about what TLC does come from the goldens, not from reading TLC.
- Soundness is unchanged. dive reports TRUE, FALSE, success or a violation only
  through Levels 1 to 4. Otherwise it reports `unspecified-value` or a named
  `unsupported`.

## Consequences

- One rule settles future calls: is the result determined, fixed by the cfg,
  the same in every interpretation, or a declared choice? If none, it is an
  error.
- dive answers more than TLC where TLA+ decides (`<<1,TRUE>> = <<2,3>>`,
  `TRUE \in {1,TRUE}`, `"" = <<>>`). It stops answering where TLA+ does not
  (`<<1,TRUE>> = <<1,3>>`, `Cardinality({TRUE,1})`). Those cases now agree with
  TLC's error class.
- Once the state-identity audit is the default, some specs that TLC passes may
  stop on it. It is measured on the full tier first (rule 3).
- The kernel's case table becomes the contract that Core, the validator and the
  symbolic engine are tested against.
- To revisit: the character kind (its own ADR).

## Worked cases

"dive today" comes from reading the code, docs and pinned tests. Nothing was
run. Where TLC's answer is not pinned by a golden, it is marked "not checked",
and it must be generated before any D-entry text is written.

| Expression | Procedure (default profile) | dive today | Pinned TLC |
|---|---|---|---|
| `1 = "a"` | `unspecified-value` (Level 5) | error | error |
| `TRUE = 1` | `unspecified-value` (Level 5) | error | error |
| `{1} = 1` | FALSE (Level 0, foundation) | error | error |
| `[a\|->1,b\|->1] = <<1>>` | FALSE (Level 1, domain sizes differ) | FALSE | error (per D-009 text) |
| `[a\|->1] = [x \in {"a"}\|->1]` | TRUE (Level 1) | TRUE | TRUE |
| `<<1>> \in [a : {1}]`, `[a\|->1] = <<1>>` | `unspecified-value` (whether 1 = "a") | FALSE | error |
| `<<1,TRUE>> = <<1,3>>` | `unspecified-value` (whether TRUE = 3) | FALSE | error |
| `<<1,TRUE>> = <<2,3>>` | FALSE (Level 1) | FALSE | not checked; probably FALSE (pointwise short-circuit) |
| `<<TRUE,1>> = <<3,2>>` | FALSE (Level 1) | FALSE | not checked; probably error |
| `<<TRUE,TRUE>> = <<1,2>>` | FALSE (Level 3, enumeration) | FALSE | not checked |
| `Cardinality({TRUE,1})` | `unspecified-value` (1 or 2) | 2, success (pinned) | error |
| `Cardinality({<<1,TRUE>>,<<1,3>>})` | `unspecified-value` | 2, success (pinned) | error |
| `1 \in {1, "a"}` | TRUE (reflexive hit, lazy path) | TRUE | not checked |
| `"a" \in {1, 2}` | `unspecified-value` | error | error |
| `TRUE \in {1, TRUE}` | TRUE (lazy path) | TRUE | error |
| `{TRUE} \ {1}` | `unspecified-value` | `{TRUE}` (disjoint model) | not checked |
| `"ab" = <<"a","b">>` | `unspecified-value` (with strings deferred: U, equal lengths) | error | error |
| `"" = <<>>`, `Cardinality({"", <<>>})` | TRUE; 1 | error at top level; 2 when nested | error |
| `"ab" = <<1>>` | FALSE (lengths differ) | error | error |
| `DOMAIN "abc"`, `"abc"[2]` | error until the character-kind ADR; then `{1,2,3}`, a character | error | error |
| `m = 1`, `m \in Nat` (untyped model value) | FALSE; FALSE | FALSE; FALSE | FALSE; FALSE |
| `A_x = 1`; `<<A_x>> = <<1>>` | TLC's error at every depth | error; FALSE | error; not checked |
| `<<A_x>> = <<1,2>>` | FALSE (domain sizes) | FALSE | not checked |
| `CHOOSE x \in {1,2} : TRUE` | 1, the declared chooser (Level 4) | 1 | 1 |
| `CHOOSE x \in {} : P` | error (Level 6) | error | error |
| `ToString(TRUE) = ToString(1)` | FALSE, relative to the declared chooser (registered) | FALSE | FALSE |
| `"a" \in Nat` | `unspecified-value` | not checked | error |
| `[a\|->{1}] = [a\|->1]` | FALSE (Level 0, foundation) | FALSE | not checked |
| `SUBSET {1,"a"}`: built, `{1} \in` it, `Cardinality` | built: error; membership via lazy path: TRUE; Cardinality: error | not checked | error |
| CASE with overlapping true arms giving different values | error by default (Level 6); first arm under compat | first true arm in text order (`eval.rs` `Node::Case`) | first true arm |
| A variable holding `{TRUE}` in one state and `{1}` in another | `unsupported: state identity depends on an unspecified value` once the audit is the default (opt-in until measured) | 2 distinct states | 2 distinct states |
| SYMMETRY with a CHOOSE over symmetric values that has several results | unreduced run, with the reason printed | reduced run, trusted | reduced run, trusted |

### Changes in dive

1. `crates/dive-eval/src/tla_cmp.rs` and `crates/dive-core/src/compare.rs`:
   - Replace "Inside sets and functions, values of different kinds are unequal"
     with the three-valued kernel, and fix the header's `<<1>> \in [a : {1}]`
     example.
   - Either wire the uncalled `check_set` into the fail-closed builder or
     delete it.
   - Route hash and sorted-search misses through the kernel.
   - Drive both implementations from one shared case table.
2. A new stable error code, `unspecified-value`, mapped to TLC's evaluation-error
   class and exit code. Add the refusal
   `unsupported: undecided-unspecified-dependence`.
3. The canonical builder (the D-028 path) fails closed. Add a named lazy path for
   membership and quantification over enumerations that are not yet built.
4. The state-identity shape audit, plus the same kernel in `dive-trace` for steps
   and loop closure.
5. `""` and `<<>>` become one canonical value, and strings are compared with
   functions by domain length. The character kind gets its own ADR and issue.
6. FoldSet and FoldBag fold in the declared chooser's order (D-031), gated on the
   Core small-tier ratchet. Correct the "never a verdict" output-ordering row in
   `docs/divergences.md`.
7. Symmetry: detect at run time a canonical-order pick among symmetric
   candidates with differing results, then restart unreduced. Add the static
   check for individually named symmetry model values.
8. Opt-in `--choice-audit`.
9. Tests that flip (owner ruling 1): in
   `crates/dive-api/tests/core_literal_history.rs`, `LiteralNormalizationError`
   and `TupleLaterFieldError` go from default `success` to `unspecified-value`.
   `UncoveredRecordProducer` needs checking. The compat side is already
   `unsupported`.
10. New corpus specs with oracle results:
    - both orders of `<<1,TRUE>> = <<2,3>>`;
    - `<<TRUE,TRUE>> = <<1,2>>`;
    - `{TRUE} \ {1}`;
    - `"" = <<>>` and `"ab" = <<1>>`;
    - an overlapping CASE;
    - the mixed-state stutter case;
    - SimplifiedFastPaxos under SYMMETRY.
11. Docs:
    - Rewrite D-009 and D-028 in `docs/divergences.md` and
      `docs/tlc-differences.md` to state this procedure, and drop the claim
      that TLA+ says FALSE for `<<1>> \in [a : {1}]`.
    - Fix `docs/user/checking.md` lines 466-470.
    - Reference the procedure from `docs/developer/core/02-semantic-contract.md`.
    - Add a CHANGELOG entry.
    - Register the declared chooser model and the string unification.
    - The governance wording and this ADR go in their own docs PR.

### Owner rulings (2026-12-14)

The owner ruled that TLA+ is canonical, with the theory under it (ZF set
theory, Hilbert's choice) deciding what TLA+ itself leaves open, and accepted
the procedure as proposed:

1. The D-028-pinned successes (`Cardinality({TRUE,1})` and its relatives)
   become `unspecified-value`. Their answer depends on whether `TRUE = 1`,
   which TLA+ leaves open (Level 5).
2. An overlapping CASE whose true arms give different values is an error by
   default, like a CHOOSE with no witness (Level 6). `--compat=tlc` keeps
   TLC's first arm.
3. Foundation is part of the theory (Level 0): `{1} = 1` and
   `[a |-> {1}] = [a |-> 1]` are FALSE.
4. The chooser stays declared over the disjoint-kinds model, registered as a
   divergence. There is no stricter refusal mode; `--choice-audit` is the
   opt-in check.
5. The state-identity audit ships opt-in and becomes the default after a
   full-tier measurement (rule 3).

## Sources

- Lamport, *Specifying Systems* (2002), §6.2 "Silly Expressions", p.67: "In an untyped formalism, every syntactically well-formed expression has a meaning—even a silly expression like 3/"abc". ... However, the truth of a correct formula cannot depend on the meaning of a silly expression. If an expression is silly, then its meaning is probably unspecified."
- Specifying Systems, ch. 14 introduction, pp.221-222: "A specification is incorrect if whether or not some particular behavior satisfies it depends on the meaning of a silly expression."
- Specifying Systems §14.2.1, pp.230-231: "The basic idea is that two values should be comparable iff the semantics of TLA+ determines whether or not they are equal. For example, strings and numbers are not comparable because the semantics of TLA+ doesn't tell us whether or not "abc" equals 42. ... {"abc"} and {4, 2} are comparable because sets having different numbers of elements must be unequal." Also: "Model values with different names are assumed to be different."
- Specifying Systems §14.7.2, p.264: "Two functions f and g are comparable iff (i) their domains are comparable and (ii) if their domains are equal, then f[x] and g[x] are comparable for every element x in their domain. ... However, <<1, 2>> and <<"a", "b">> are not comparable."
- Specifying Systems §14.6, p.262: "TLC doesn't preserve the precise semantics of choose. ... if S equals T, then choose x ∈ S : P should equal choose x ∈ T : P. However, TLC guarantees this only if S and T are syntactically the same. ... In TLA+, the string "abc" is a three-element sequence ... TLC treats strings as primitive values ... It thus considers the legal TLA+ expression "abc"[2] to be an error."
- Specifying Systems §14.2.2, p.231: "The semantics of TLA+ states that choose x ∈ S : p is an arbitrary value if there is no x in S for which p is true. However, this case almost always arises because of a mistake, so TLC treats it as an error."
- Specifying Systems §16.1.2, pp.294-296 (CHOOSE): "(∀x : P(x) = Q(x)) ⇒ ((choose x : P(x)) = (choose x : Q(x))) ... We know nothing about the value chosen by choose except what we can deduce from these rules."
- Specifying Systems §16.1.3, pp.296-297: "The semantics of TLA+ asserts that the rules of the moderate interpretation are valid. The liberal interpretation is neither required nor forbidden. ... you (and the implementer of a tool) are free to use the liberal interpretation if you wish." Footnote: "Equality (=) is not an operator of propositional or predicate logic."
- Specifying Systems §16.1.8-9, pp.305-306: "a record is a function whose domain is a finite set of strings ... The semantics of TLA+ does not specify if <<1, 2>> equals 1 ... The 0-tuple << >> is the unique function having an empty domain. The 1-tuple <<e>> is different from e. That is, the semantics does not specify whether or not they are equal."
- Specifying Systems §16.1.10, p.307: "TLA+ defines a string to be a tuple of characters. ... The semantics of TLA+ does not specify what a character is. However, it does specify that different characters ... are different."
- Specifying Systems §16.2.1, p.309: "There are some basic constant formulas that are true regardless of the values we assign to their declared constants ... Such a formula is said to be valid."
- Specifying Systems §14.3.4, pp.245-247: "TLC may perform ImpliedTemporal checking incorrectly—it may miss errors, report an error that doesn't exist, or report a real error with an incorrect counterexample."
- TLA+ Toolbox help, "Model Values and Symmetry": "A model value is an unspecified value that TLC considers to be unequal to any value that you can express in TLA+. ... TLC does not check if a set you declare to be a symmetry set really is one."
- Lamport and Paulson, "Should Your Specification Language Be Typed?", TOPLAS 21(3), 1999, §2.6: "In set theory, one can give a simple answer to the question of what 1/0 is: we don't know and we don't care." §5: "We can overlay different type systems atop untyped set theory ... This is equivalent to defining a sublanguage of set theory to be translated into the language of the tool."
- Stanford Encyclopedia of Philosophy, "Vagueness", §5: "being supertrue (being true under all precisifications) suffices for being true ... the method of supervaluations allows one to retain all the theorems of standard logic while admitting 'truth-value gaps'."
- Apalache manual, logic page: "TLC and Apalache report an error if the values have incomparable types. ... TLA+ does not fix an algorithm for CHOOSE by design."
- tlapm `src/encode/n_axioms.ml` (read as source): it has axioms making string literals pairwise distinct and integer literals pairwise distinct, and no axiom saying Booleans, integers and strings are disjoint.
- Shore, "Fail Fast", IEEE Software 2004: "when a problem occurs, it fails immediately and visibly." Raymond, *The Art of Unix Programming*, ch. 1: "Rule of Repair: ... when you must fail, fail noisily and as soon as possible. ... Rule of Least Surprise."
- dive repository: `crates/dive-eval/src/tla_cmp.rs` lines 1-16; `crates/dive-core/src/compare.rs`; `crates/dive-core/src/eval.rs` (`Node::Case` takes the first true arm); `crates/dive-api/tests/core_literal_history.rs` lines 134-156; `docs/open-questions.md` item 12 (the approved D-009 wording); `docs/divergences.md` D-028 ("Mixed structured sets can therefore produce a validated answer where TLC raises a construction error. Direct scalar comparison errors remain unchanged."); `docs/decisions/0153-core-is-the-product.md`. The next free ADR number on `origin/main` is 0172 (the latest is 0171).
