# Release 0.3.0: symbolic proofs

[ADR 0153](decisions/0153-core-is-the-product.md) sets the direction. This file
defines when dive 0.3.0 ships and what work is on the path to it. It gives no
dates and no effort estimates. Progress is the measured gate numbers below.

The owner set this direction on 2026-12-08. Tracking:
[epic #1417](https://github.com/jeffreykentjr/dive/issues/1417), milestone
[`v0.3: symbolic proofs`](https://github.com/jeffreykentjr/dive/milestone/13).

dive 0.2.0 shipped on 2026-11-28 with Sail 0.3.1. Its qualification results
are in [scoreboard.md](scoreboard.md) and the
[release results](developer/release-performance-results.md).

## What 0.3.0 delivers

0.3.0 puts symbolic checking in every installed dive. The strategies
(`--strategy symbolic | auto | occupancy | finite-induction | symbolic-path |
compiled`) run in process in a pure-Rust engine with no Python environment,
CUDD or companion install. `symbolic` and `symbolic-path` are symbolic;
`compiled` and `finite-induction` enumerate states.
0.3.0 ships only at full parity with other TLA+ symbolic checkers.
[ADR 0176](decisions/0176-symbolic-release-scope.md) and
[ADR 0182](decisions/0182-full-parity-bar.md) record the scope and the bar, and
[ADR 0161](decisions/0161-optional-finite-symbolic-safety.md) and
[ADR 0170](decisions/0170-in-process-compiled-finite-safety.md) hold the
engine contracts.

Linux x86_64 and aarch64 archives, macOS arm64 archives and
`cargo install dive-cli` are the install routes. A paired Sail point release on
Sail 0.4.0 follows dive 0.3.0. It runs `symbolic-check` and
`source-obligations` on the released dive with no `--dive` flag
(jeffreykentjr/sail#805).

The explicit-state product is what 0.2.0 shipped: R1 to R7 below keep their
definitions and thresholds.

## Symbolic scope

Each row works, or refuses by name, and its own test shows which. A refusal is
never the fix for a valid specification, and it never counts toward parity.
An answer that `auto` gets from its explicit fallback is not a symbolic answer.

| Capability | Required in 0.3.0 |
|---|---|
| Bounded checking with a replayable trace | Each step names its action; readable and ITF output |
| Inductive proof | A failed proof shows the failing state or step; the command line chooses the candidate and the property |
| Action invariants `[][A]_v` and trace invariants | Supported |
| Temporal properties with `WF`, `SF` and `ENABLED` | TLA+ semantics and the same answers as `dive check`: the whole finite state space in `symbolic`, within the bound in `symbolic-path` |
| Unbounded integers | dive writes SMT-LIB obligations for induction and bounded steps and stays pure Rust. Sail solves them with its pinned Z3; `dive` alone uses a solver the user names with `--solver` (#1476). dive bundles no solver |
| Constants left open | One run covers a family of constant values |
| Random symbolic simulation | Supported |
| Exact counts, symmetry and proof reuse | Supported and checked against TLC |
| Initial and next-state predicates chosen on the command line | `--init` and `--next` (#2094) |
| `\E` over `Int` and `Nat`, set-valued initial choices | Supported (#2095, #2033) |
| Counterexample files, enumeration and example traces | TLA+, TLC-style output, JSON and ITF files; more than one counterexample; example traces (#2096, #2072, #2097) |
| Guided search | Transition and invariant filters (#2098) |
| Single-action test, trace evaluation, JSON export of a specification | Supported (#2099, #2100, #2101) |

| Dialect | Required in 0.3.0 |
|---|---|
| `CASE` values, `UNION`, tuple binders, labels | Supported |
| `:>`, `@@`, `Assert`, `Print`, `PrintT`, `^`, `IsFiniteSet`, sums and folds | Supported |
| Records holding sets or functions inside sets, sizes that depend on the state, growing domains | Supported |
| `Op <- Other`, general `INSTANCE`, scoped constants, recursion | Supported |
| The `Apalache` module (`Gen`, folds) and `Variants` | Supported |
| `ALIAS` or `VIEW` in a configuration | Neither blocks a check; the report names anything left unchecked |
| `PROPERTY` in a configuration | Checked. Only a run that asks for safety alone may leave it out, and its report names each unchecked property. No run reports success after silently skipping one |

Two language features are out of scope, reals and unbounded `CHOOSE`, which the
other TLA+ symbolic checkers also lack. Reals get a clear refusal. An unbounded
`CHOOSE` or quantifier that a check reaches is reported as TLC's evaluation
error, with the behavior that leads to it. A type checker, a server mode and
format converters are also out of scope.

## Oracles

- **TLC** (pinned): verdicts, counts, temporal and fairness results, bounded
  runs through a level limit, and induction by starting from the candidate.
  Deadlock is graded only against TLC.
- **Apalache** (pinned, a build with its missed-violation fixes): bounded
  checking, induction, unbounded integers and open constants.
- Manyan is a second opinion. dive's explicit engine and behavior records
  catch regressions; they do not decide correctness.
- The frozen probe digests of the Python engine are replaced by records of
  verdict, counts, depth and exit code that agree with TLC (#1992).
- "Cannot answer" never counts as agreement. No golden is edited by hand.

## Published-model targets

| Target | What it needs |
|---|---|
| EmergencyCall, PaxosLease, Recomp-Verify | The released specifications and configurations |
| The 46-configuration Apalache/Manyan panel | Also with seeded bugs and the longer bounds the upstream modules document |
| EWD998 ring | Runs from `dive check` with temporal support, in place of the hand translation |
| The MongoDB-style proof | A command that runs it |
| Flint | Recursion and step properties |
| Pasture | Scoped constants |
| SlateDB | Growing domains |
| ZooKeeper | Recursion, growing domains and the dialect rows |

Each target must be a win: the same verdict and counts, faster than published,
with a control on the same host. A target that is not a win needs a measurement
showing why, accepted by the owner. A committed record of a slower run does not
pass by itself.

A like-for-like comparison uses the same source, configuration and properties,
the same meaning of bound and count, release builds, equal thread counts, whole
process time and peak memory, and at least three alternating runs.

## Exit list: ready for release testing

1. Every scope row works, or refuses by name, proven by its own test.
2. Zero disagreements with TLC and Apalache, and no known wrong answer or exit
   code.
3. No refusal of anything the scope supports.
4. Every documented symbolic result has a committed like-for-like record (Y2),
   and every published target is a win or carries a measurement the owner
   accepted.
5. No symbolic result is slower than the Python engine's or slower with more
   threads.
6. All strategies work on every platform, install route and through Sail.
7. Required CI is no slower than before this work, measured at each merge.
8. A fresh adversarial audit finds no blocker.
9. Every scoreboard row passes (Y5) and the speed gate holds (Y6).
10. No second TLA+ evaluator remains without a recorded reason.
11. The frozen probe digests are gone, replaced by TLC-agreeing records.

"Passed" means a run on the exact commit with each exit code. Release mechanics
(candidate freeze, evidence campaign, tag, publication) start only when the
whole list holds.

## CI stays fast

- No new workflows, jobs, required checks or schedules.
- Oracle lanes, random differential testing, Apalache, Z3, ARM and race checks
  run outside CI on build hosts, on demand, and commit compact results.
- New CI tests are small. Large models stay out, and fixtures stay small.
- No solver or oracle enters the build.

## Breaking changes

0.3.0 is a minor bump under ADR 0157. The symbolic strategies and their flags
join the installed `--help`, and the symbolic report, receipt and certificate
formats are versioned and frozen at the release. The curated `## 0.3.0` section
of `CHANGELOG.md` lists each breaking change with its migration.

## Gates

Each gate is measured on the frozen release-candidate commit. All thirteen must
hold to tag `v0.3.0`.

| Gate | Requirement | How it is measured |
|---|---|---|
| **R1 Coverage** | Default profile, **Core engine** (`--impl dive:core`), pinned Examples full tier, 1 worker. **0 disagreements.** Agreements plus registered expected divergences are at least 140, the frozen floor from the first release. The run leaves out the long tier, per the cached-TLC discipline. For comparison, 0.1.0 covered 169 with the long tier included. Every other model gives a named refusal or a declared budget stop. The four Core baselines in `conformance/baselines/` are refreshed through the harness from this run. | `dive-conformance run --impl dive:core --impl-profile dive --corpus examples --tier all --workers 1`, without the long-tier models, and the same with `--impl-profile tlc` |
| **R2 Speed** | End to end, including TLC's JVM startup, Core is faster than TLC on the geometric mean over the R1 agreeing models. A model slower than TLC gets a `perf` issue. A model more than 2x slower than TLC blocks the release. | One host, one worker, seed and fingerprint 0: pinned TLC (through the harness JRE) and `dive check` on every R1 agreeing model, wall clock including startup. Report the geometric mean of dive/TLC and list every model above 1x and above 2x. Golden TLC times from another host are triage only. The [R2 measurement procedure](developer/performance.md#r2-measurement-procedure) governs a gate run. |
| **R3 Bare use** | TLAPS and the CommunityModules ship inside dive at the lowest search priority, with provenance recorded. Ten original Examples specifications resolve with **no** `--module-path` or `--library-path` options. Nine must check successfully, including MCPaxos, MCBakery, at least two PlusCal specs and two liveness/fairness specs. EWD998ChanID may succeed or give its specific named VIEW/liveness or recursive-LET refusal (owner-approved bounded fallback); other failures block the gate. | The CI smoke test, and the same smoke on each built release archive with an empty `PATH` |
| **R4 Compat exists** | `--compat=tlc` runs on Core. Its known gaps are listed in `docs/tlc-differences.md`. It is not measured against an agreement target. | Small-tier run in the TLC profile reports no internal errors |
| **R5 Stable surface** | Per-command `--help` works. `--version` names the commit. Unimplemented commands such as `lsp` are hidden. The symbolic strategies and their flags appear in installed `--help`; experimental tuning flags say so in their help. The JSON report, the symbolic report, receipt and certificate formats and the CLI help are pinned by golden tests. | Golden tests in the workspace gate |
| **R6 Shipped** | A release workflow builds Linux x86_64, Linux aarch64 and macOS arm64 archives with checksums. No archive contains a Python worker. Every published crate is on crates.io at `0.3.0`, and `cargo install dive-cli --locked` works in a clean Cargo home. `CHANGELOG.md` has a curated `0.3.0` section with measured performance numbers. One release-candidate qualification (`cargo xtask gate --full`) passes on the tagged source. | Release workflow dry run on the candidate, then the run on the tag |
| **R7 Sail with dive** | Sail pinned to the dive release candidate. Through Sail's native temporal backend, checks on small specs and a session of many small checks are much faster than the standard TLC approach (a fresh JVM per check), with the same verdicts and distinct-state counts as the goldens and independently replayed counterexamples. A slower or disagreeing case blocks the release. | S7 of the [release performance qualification](developer/release-performance-plan.md), on one quiet host, 5 alternating repetitions, pinned TLC with its standard invocation |
| **Y1 Oracles agree** | The committed case lists of the oracle lanes cover every strategy and every scope row. Every listed case gets a verdict that agrees with pinned TLC and, where Apalache is the oracle, with pinned Apalache: verdicts, counts, depth, property names and exit codes, with independently replayed counterexamples. A disagreement, refusal, timeout, cutoff, crash, solver `unknown` or cannot-answer on an in-scope case fails, and so does an empty or partial lane. | The corpus lane against TLC goldens, the Apalache lane and random differential testing from at least 100,000 committed seeds, on the candidate, with compact records |
| **Y2 Scale reproduced** | Every symbolic result in dive's documentation, including [large-models.md](developer/large-models.md), runs on the Rust engine with the same counts and independently replayed verdicts, no slower than the Python engine's record and never slower with more threads, unless the owner accepted a measured reason. Every completed result must complete; only a result the documentation already records as stopped, a non-finish or an open check may be listed as such. Explicit Core results are not part of this gate; R1 and R2 cover Core. | Like-for-like runs on one quiet host, compact records under `conformance/reports/perf/`. The [Y2 manifest](../scripts/perf/release/y2-manifest.json) lists the Python engine's headline results and is extended to every documented symbolic result before the gate runs |
| **Y3 Every route** | Every strategy works from `cargo install dive-cli --locked`, the Linux x86_64 and aarch64 archives and the macOS arm64 archive, and through Sail with no `--dive` flag. No route needs Python, CUDD or a companion download; `--strategy compiled` needs no Rust toolchain at run time (#1411). | One smoke per strategy on each route with an empty `PATH`, and Sail's `symbolic-check` and `source-obligations` on the candidate (jeffreykentjr/sail#805) |
| **Y4 Peer panel** | Every configuration of the 46-configuration Apalache/Manyan panel (#1299) at length 5, at least one seeded-bug variant of each, the longer bounds the upstream modules document (such as `APGermanControl` at length 20), and one extra case outside the panel, `APADieHardest` at length 13, returns a verdict that agrees with pinned Apalache at the same bound; deadlock is graded against pinned TLC, and Manyan is a second opinion. A refusal, error, timeout or resource cutoff does not pass. | One quiet host. Length-5 runs use the same limits as the peers. Longer-bound runs, including the extra case, have their own limit, stated in the record and equal for dive and Apalache. Compact record under `conformance/reports/perf/` |
| **Y5 Scoreboard** | A committed symbolic scoreboard lists (a) Apalache's own queries, each with a seeded-bug variant where one applies, (b) one row for each construct and command in this file, in Apalache's tests and in Manyan's flags, and (c) the real specifications, each marked in or out of scope for a reason from a closed list. Every in-scope row passes. A refusal does not pass. | The scoreboard run on the candidate, against pinned TLC and Apalache |
| **Y6 Speed** | No panel query (Y4) and no Apalache query (Y5) is slower than pinned Apalache, in time or in peak memory. Manyan is reported beside it. Only the owner can close a miss. | One quiet host, like-for-like runs, compact record under `conformance/reports/perf/` |

The [release performance qualification](developer/release-performance-plan.md)
runs on the release-candidate source before the tag. Its R2 and S7 runs are
gate runs; its other measurements are directional, and each regression gets a
`perf` issue.

Not required for 0.3.0:
- macOS as a conformance or performance gate, and macOS archives other than
  arm64;
- Core-native coverage beyond R1;
- distributed workers;
- DAP;
- checkpoint, spill or recovery breadth;
- IOUtils/IOEnv;
- TLC coverage and logical costs;
- LSP;
- the deep tier.

## Release

Once the exit list holds:

1. Evidence campaign on the frozen candidate, posting each result in #1417:
   `cargo xtask gate --full`; R1 on Core in both profiles, refreshing the Core
   baselines; R2 under the quiet-node procedure; R3 on each built archive;
   R7/S7, Sail with dive; Y1 to Y6; and a dry run of `release.yml`.
2. The curated `## 0.3.0` CHANGELOG section with measured numbers, then tag and
   publish dive `v0.3.0` once every gate holds. The launch post stays a draft
   for the owner.
3. The Sail point release on Sail 0.4.0, pinned to the published dive
   (jeffreykentjr/sail#805).
4. Docs surfaces, before the tag and after publication, per the
   [release playbook](developer/releasing.md#docs-surfaces).

## Status

The current numbers live in [scoreboard.md](scoreboard.md). The pinned status
issue gets one comment per week with the R1–R3 numbers from the latest `main`.
Release-candidate results go in #1417.

The measured wins that the release notes and the launch post quote are
collected in the [gains ledger](developer/release-0.3-gains.md).
