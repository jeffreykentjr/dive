# CI

`.github/workflows/ci.yml` runs three jobs on every ready (non-draft) PR and
every push to `main`. Their names are the required checks applied by `cargo
xtask protect-main`:

- **No AI authorship markers**: `scripts/check-ai-markers.sh` over the pushed
  or PR commits, then the shell ratchet: the pinned `tools/bin/ai-markers`
  checked against `tools/bin/ai-markers.sha256`, and `tools/bin/ai-markers shell
  --base origin/<base>`, which fails on tracked shell outside
  `tools/shell-allowlist.txt` and on growth of that list or its baseline.
- **Workspace gate**: one job and one compile. It runs rustfmt, clippy, the
  nextest `ci` profile, doctests, rustdoc with `-D warnings`, the layering
  check, an isolated `dive-trace` build and the independent public-API Rust
  consumer with no Java/CLI on `PATH`. The consumer is outside the workspace
  feature union and compiles from its own lockfile; CI runs the same
  `scripts/test-rust-consumer.sh` as the local gate. `cargo deny` runs only when the
  PR changes `Cargo.lock` or `deny.toml` (a step condition, so the required
  check always reports), and on every push to `main`.
- **Conformance gate**: release builds of the harness and `dive`, then, all
  on Core (the default engine):
  `scripts/conformance-gate.sh conformance/gates/smoke.txt --workers 1,4`
  in the TLC profile, the Core golden gate (the same script with
  `DIVE_GATE_PROFILE=dive` over `conformance/gates/core-smoke.txt`: Core must
  agree with the TLC goldens or match a registered expected divergence),
  the bare-use smoke (`scripts/bare-use-smoke.py`), whose every report must
  name `engine: core`, and the fast tier of the symbolic differential suite
  (`scripts/symbolic/run-differential.sh --tier fast --impl both`; see
  [Run the differential tests](symbolic-preview.md#run-the-differential-tests)).
  The installed CLI tests use `target/release/dive`. The Python oracle and
  comparison tests use the `dd` wheel with CUDD. The runner also uses the
  `symbolic_input` and Rust `probe` examples and the cached Recomp-Verify
  inputs. A test that takes more than a couple of minutes on a
  hosted runner belongs in the slow tier, not here.

The push run on `main` checks the merged result (branch protection is not
strict) and saves the rust-cache entries that PR runs restore. A newer push to
`main` cancels an older run, since the newer commit contains it.

Hosted CI runs once per merge-ready head
([ADR 0166](../decisions/0166-hosted-ci-once-per-ready-head.md)). Iterate
locally with `cargo xtask gate --fast` and open the PR as a draft: a draft
skips both gates and its run stays green, so a draft push sends no failure
notification. GitHub does not merge a draft.
Marking the PR ready for review runs all three jobs. Never use
`workflow_dispatch` to exercise CI; `ci.yml` has no dispatch trigger.

Hosted minutes are a bounded budget, not free capacity. Each required job has
a wall-time budget on a typical hosted runner: the Workspace gate 12 minutes and
the Conformance gate 8 minutes. Some hosted runners are about 1.8 times slower on
the same tests; judge the budget on the typical runs, not those. A PR that takes either past its budget moves tests
to the slow tier in the same PR (the nextest `ci` profile filter, or the
differential suite's `slow` tier). Do not add a hosted job instead. The slow
tier runs locally or on an AWS gate node (`scripts/aws/remote-gate.sh`) at
milestones. Push a PR's fixes in one batch: every push to a ready PR is a full
run. The scheduled `conformance.yml` run is weekly. The Conformance gate builds with the release profile's
optimisation but without fat LTO, one codegen unit or line tables, so it
spends its time on checks rather than links; release artifacts keep the full
profile. `check_source` (the Python worker against Core on
KeyValueStore, about 70 s) runs in the slow tier: the port's `checker_rows`
holds the Rust checker to the same rows on every run. In the differential suite,
`probe_selftest` checks only the corpus entries a change adds or edits unless
its other inputs changed (`scripts/symbolic/differential/README.md`).

The Workspace job has a bounded 35-minute ceiling. Hosted runs have completed
all selected tests yet reached the previous 25-minute ceiling before the
standalone validator, external consumer or dependency checks could finish.
The job ceiling does not change test selection, individual test deadlines or
required checks. Routine development uses focused checks; the whole suite and
wider conformance populations qualify integrated milestones and releases.

## Runners

Every job runs on GitHub-hosted `ubuntu-latest` runners
([ADR 0001](../decisions/0001-workspace-toolchain-and-ci.md)).

## Review node

Heavy review work runs on an AWS review node, never on a workstation: review
lenses, probe ladders, Python-oracle differentials, release builds and anything
memory-hungry or meant to crash. `scripts/aws/review-node.sh` launches one
(c7i.16xlarge, terminates itself after `DIVE_REVIEW_HOURS`, default 8), and
`scripts/aws/remote-run.py <node> <ref> <name> -- <command>` runs a command in a
worktree of a pushed ref with a target kept per name; different names run at
once. Its `--help` covers `--fetch`, `--wait` and `--clean`.

## The `ci` nextest profile

`.config/nextest.toml` gives the `ci` profile a `default-filter` that leaves out
the slow tests: the checkpoint, spill, view-normalization, storage, PlusCal
checksum and disk-role evidence binaries, the periodic-snapshot worker matrix,
individual multi-worker or whole-model sweeps, and the evidence source guards
that run `scripts/check-*.py` (those pin hashes of repository files, including
this workflow). The selection was taken from per-test durations of main and PR
CI runs. At introduction it kept about 1230 of 1768 tests and about 400 of 8385
test-seconds, about three minutes on the 2-vCPU hosted runner, with tests of
every crate. Those historical counts are not the current growing inventory;
each CI run reports its actual selection and timings.

The job sets `CARGO_PROFILE_DEV_DEBUG=0` and `CARGO_PROFILE_TEST_DEBUG=0` and
deletes unused preinstalled SDKs in the background: the whole test inventory
does not otherwise fit on the runner disk (the linker dies with SIGBUS).

Run the excluded tests alone with
`cargo nextest run --workspace --profile ci --ignore-default-filter`, or the
whole suite with the default profile.

## Local gates

The conformance harness owns each native command's process group on Linux and
macOS (ADR 0112). Its leader remains unreaped until bounded system-process
inspection finds no live group members. Cancellation permanently rejects new
work and drains the retained owners; completion and cancellation cannot send a
later signal through a reaped numeric group ID. A failed inspection or cleanup
is a harness error, not a verdict or an empty group. Keep the original raw output
and require external cleanup proof before accepting a campaign with such a
failure. Native model budgets do not bound independent validation inside the
harness process, so retain the outer campaign deadline.

Group inspection uses the fixed system `/bin/ps` with isolated, bounded leaf
observers. Each drain attempt has a five-second budget per registered native group, plus
bounded preflight-observer cleanup. Error/unwind guards can make a further
bounded attempt; cancellation may serialize with one already in progress. Allow
that cleanup headroom for the harness to handle
SIGINT/SIGTERM before an outer supervisor kills it. Killing only the harness's
own group does not cover its separate native groups. The harness's documented
host scope is Linux/macOS; child execution elsewhere fails before launch rather
than silently running without group cleanup. Session escape,
external reapers and uninterruptible OS work still require honest HOLD/cleanup
handling; these controls are not a process sandbox.

```sh
cargo xtask gate --fast                 # what CI's Workspace gate runs
cargo xtask gate --full                 # whole suite, cm1 + validation-smoke at 1/4/8, small corpus tier vs Core baselines
cargo xtask gate --full --skip-corpus   # without the small corpus tier
```

`--full` keeps going after a failure and writes `target/gate-report.md` (under
`CARGO_TARGET_DIR` if set): each step's result and duration, and the corpus
tier's outcome counts per profile. The corpus tier runs the small
selection of the ratchet corpora (the `CORPUS_ARGS` list in `xtask/src/gate.rs`)
on Core at one worker in the `tlc` profile (models and modules) and the default
`dive` profile (models), each with `run --baseline` against its committed Core baseline
(see [Corpus baselines](#corpus-baselines)). A regression fails the step. Run it
on integrated milestone and release candidates, recording the exact source in
the milestone/release PR. Per the owner correction of 2026-10-29, routine edits
use focused checks with seconds-to-minutes feedback, and incremental PRs integrate
through required fast CI. Do not launch broad qualification for every candidate. It needs `cargo-nextest`, and
`cargo-deny` when the dependency policy inputs change. On a shared machine,
set `CARGO_BUILD_JOBS` and `NEXTEST_TEST_THREADS`.

To serialise gate and corpus runs across the worktrees of one clone, wrap them in
`scripts/gate-lock.sh <command...>`. `gate --fast` runs take a fast lane and
everything else a heavy lane; each lane is first in, first out. The queue head
reclaims a lock whose holder pid is gone or was reused (the lock records the
pid's start time), and a lock directory with no holder record once it is older
than `DIVE_GATE_LOCK_GRACE` seconds (default 60). Setting `DIVE_GATE_LOCK_MAX_AGE`
also reclaims a lock held longer than that many seconds by a live holder, with a
message on stderr. `scripts/test-gate-lock.sh` tests these cases.

Both local gate modes and CI compile `dive-trace` alone with
`cargo build -p dive-trace --locked --target-dir target/standalone-trace`.
Locally the dedicated directory is under the selected `CARGO_TARGET_DIR`;
CI uses its workspace-local `target`. Keep that directory exclusive to this
standalone build. Workspace compilation is not its substitute: the validator's
dependency and feature resolution must succeed without workspace unification.

Both also compile `dive-symbolic` alone with
`cargo build -p dive-symbolic --locked --target-dir target/standalone-symbolic`,
for the same reason: the symbolic engine depends only on `dive-bdd` and
`dive-ir` (ADR 0168).

Repository tasks resolve the Cargo workspace from the invocation directory at
runtime. Invoking a task outside a Cargo workspace fails instead of falling back
to the driver's build directory. This selects the source workspace; it does not
establish that Cargo's cached dependencies came from that workspace.

Keep a separate build directory for each worktree. Set `CARGO_TARGET_DIR=target`
from the worktree root, or use a worktree-exclusive absolute directory. Unsetting
the variable alone may still select a shared `build.target-dir` in Cargo's user
configuration. Never run different worktrees against the same writable target.
We observed a model test linked against an evaluator library from another
worktree while the current worktree's evaluator unit tests passed. A fresh
isolated build passed the model tests. If a build directory has been shared,
rebuild in a fresh directory before relying on test or benchmark results; a
clean Git status and a successful Cargo command alone do not establish the
library's source identity.

## Metamorphic tests

`crates/dive-api/tests/metamorphic.rs` checks the charter's metamorphic rule in
the default profile. Each seed is a fixture module with a same-named
configuration. The test rewrites it through the lossless syntax tree and
checks both versions. It renames module-level symbols (to names of the same
length, so junction-list layout is kept), reorders definitions in a random
dependency order, adds comments, adds unused definitions with strings and a
string `CHOOSE`, and splits the module into an extended base and the rest.
These must reproduce the verdict, exit class, property, statistics,
diagnostic codes, printed output and every counterexample state. Reordering
`Next` disjuncts or configured invariants may change which same-depth
violation is reported, so those compare the verdict, the depth and complete
statistics. Reordering an invariant's conjuncts is exact unless exactly one
side fails with an evaluation error, as a reordered guard does in TLC.
Source locations are normalized away. Runs stop at 20,000 states or ten
seconds, and a stopped pair is inconclusive.

The `ci` profile runs a fixed list of 43 seeds covering every verdict and
relation. To check every eligible fixture (about 1,350 seeds, three minutes in
a release build):

```sh
DIVE_METAMORPHIC=all DIVE_METAMORPHIC_REPORT="$TMPDIR/metamorphic.json" \
  cargo test -p dive-api --release --test metamorphic -- every_fixture --nocapture
```

The report lists each disagreement with the rewritten files. Two known
text dependences are reported separately and do not fail the sweep. The
start-up random stream draws constant definitions in definition and module
order (`RndStartup`), so reordering or splitting changes random values. A
failing constant definition's `Print` runs again for each module in the
`EXTENDS` chain (`SuPrintRetry`), so a split changes the printed output.

## Counterexample validation

`crates/dive-api/tests/counterexample_validation.rs` checks every
counterexample `dive check` reports with the independent validator, in both
profiles. The harness does this for corpus models with goldens; this test
covers every fixture spec with a same-named configuration, goldens or not.
Each run uses seed 0, fp 0, one worker, the default store (the exact store
refuses liveness) and stops at 20,000 states or ten seconds. A trace must
end as the report's verdict says and validate. A trace the validator reports
partly unsupported, or a run without a trace document, is counted but does
not fail.

The `ci` profile runs a fixed list of seeds covering each ending. To check
every fixture (about 1,400 seeds, both profiles, a few minutes in a release
build):

```sh
DIVE_CX_VALIDATION=all DIVE_CX_VALIDATION_REPORT="$TMPDIR/cx-validation.json" \
  cargo test -p dive-api --release --test counterexample_validation -- every_fixture --nocapture
```

Three known refutations of correct counterexamples, each matching TLC's own
trace, are reported separately and do not fail the sweep:

- a claimed evaluation error is re-raised while the validator checks the
  last state's invariants, constraints, action constraints or implied action
  properties, and the trace is refuted (#490);
- a last state outside `CONSTRAINT` is accepted only for an invariant
  violation, so action-property violations and error endings on such a state
  are refuted (`ErInvConstrained`, `DfidActionConstrained`; #499);
- checking `Init` raises on a disjunct whose empty product or record set
  TLC's generator skips (`EmptyProductSkipsMixedInit`; #443).

`known_refutations_still_reproduce` fails once one is fixed, so its entry can
be removed.

## Output agreement

`crates/dive-api/tests/output_agreement.rs` checks that the human and JSON
reports of one `dive check` run agree: the header's profile, store, seed and
workers, the verdict line and violated properties, the statistics, the
counterexample (state count, each state, the loop-back state), the printed
output in order and the warnings. Both renderings come from the same report,
so a difference is a rendering defect. This does not compare dive with TLC
or establish semantic parity. Liveness property attribution is checked against
the actual independently validated word; different valid words may name different
false-property sets (ADR 0126).

The `ci` profile runs a fixed list of seeds covering each verdict family. To
check every fixture in both profiles:

```sh
DIVE_OUTPUT_AGREEMENT=all DIVE_OUTPUT_AGREEMENT_REPORT="$TMPDIR/output-agreement.json" \
  cargo test -p dive-api --release --test output_agreement -- every_fixture --nocapture
```

Temporal evaluation-error reports print the same independently validated finite
word in human and JSON output, preserving state order and length (#500).
Capture statistics distinguish completed from incomplete capture; an uncertified
diagnostic prefix does not become a behavior claim. `fixed_seeds_agree` includes
temporal error positives in both profiles, and
`every_fixture_renders_agreeing_reports_when_requested` applies the same strict
comparisons to the full sweep. There is no temporal-error rendering exemption.
Planning errors and unsupported results without words do not supply positive
word evidence; rendering agreement alone does not prove the checker verdict.

## Directional metamorphic tests

`crates/dive-api/tests/metamorphic_directional.rs` changes a model in ways
whose effect is known in direction, in the default profile:

- `CONSTRAINT TLCGet("level") < k`: the distinct count never decreases as `k`
  grows and reaches the unbounded count; a violation, once found, keeps the
  unbounded depth;
- `INVARIANT TLCGet("level") < k` on a passing model: the counterexample grows
  by one state per larger `k` until `k` passes the model's depth;
- an invariant replaced by `TRUE`: a passing model keeps its counts, another
  invariant's violation keeps its depth, and dropping the violated invariant
  finds nothing shallower.

Each change is made in a wrapper module that extends the seed's root module,
`TLC` and `Naturals`. Seeds whose unchanged wrapper reports differently are
skipped (mostly roots whose helper modules follow them in the same file and
so are not found from the wrapper), as are temporal properties, models
without a behavior, and seeds whose own run takes over a second: the memory
budget measures the whole test process. A run dive refuses as `unsupported`
(D-002 random replay) is inconclusive.

The `ci` profile runs a fixed seed list. To check every fixture:

```sh
DIVE_DIRECTIONAL=all DIVE_DIRECTIONAL_REPORT="$TMPDIR/directional.json" \
  cargo test -p dive-api --release --test metamorphic_directional -- every_fixture --nocapture
```

## Fault injection

`crates/dive-api/tests/fault_injection.rs` checks that a fault ends in the
correct answer or an explicit safe stop, never a different verdict or counts
presented as complete. Each fixture is checked once unfaulted, then:

- transparent faults must reproduce the reference's verdict, property, TLC
  code and exit status, statistics, counterexample and output: chaos
  scheduling at 1, 4 and 8 workers, frontier, predecessor and seen-set spill
  with zero memory budgets, and a checkpoint pause at a completed level
  followed by recovery;
- disruptive faults may also stop (`stopped` or `resource-limit`, no
  counterexample, statistics no larger than the reference's) or refuse with
  an error: state, depth and time budgets at several points, missing and
  read-only spill or checkpoint directories, and checkpoint archives that are
  emptied, truncated, extended or have one byte flipped before recovery. A
  state budget may also keep the deciding error with smaller counts, since it
  bounds diagnostic replay too (see `docs/user/checking.md`).

An `internal-error` always fails; a mode dive refuses as `unsupported` is
inconclusive. Runs use the exact store, seed 0 and fp 0; seeds whose own run
takes over a second are skipped. The `ci` profile runs a fixed seed list. To
check every fixture:

```sh
DIVE_FAULTS=all DIVE_FAULTS_REPORT="$TMPDIR/faults.json" \
  cargo test -p dive-api --release --test fault_injection -- every_fixture --nocapture
```

One known finding is reported separately: a state budget that cuts
diagnostic replay short changes the reported TLC error class and exit status
without marking the run stopped (`ErInvReplayError` under `max_states` 4;
reported on #379). `known_findings_still_reproduce` fails once it is fixed.

`.github/workflows/conformance.yml` runs the small or deep tier, including the
TLC self-checks, on manual dispatch. Its `baseline` job runs nightly (and on a
small-tier dispatch): the same two corpus runs as the full gate, against the
committed baselines. It is not a required check. A nightly whose `main` commit
already passed a nightly skips the baseline job; after a failed nightly the
next one always runs.

The `symbolic` job runs on the same nightly and small-tier dispatch
conditions. It prepares the Python oracle with
`scripts/symbolic/package-worker.py` and caches its CPython and CUDD build.
`scripts/symbolic/run-differential.sh --tier all --impl both` runs the direct
Python checks, the row and probe comparisons, and the installed Rust CLI
from `target/release`; its slow tier includes the declared-orbit and
certified-orbit controls, which use the `orbit_graph` and `orbit_proof`
examples. The job also checks the frozen Rust probe digests at four image
threads (`DIVE_PROBE_WIDTHS=4`); the pull-request gate checks them at one.
The same job runs the 19 CLI and worker regression drivers
against Rust using a fresh Python 3.11 virtual environment. That run checks
that `dd` is absent and uses `dive check` for the CLI drivers and the
`symbolic_worker` example for the direct worker drivers. To repeat it with
the release binaries and pinned corpora already built and fetched:

```sh
scripts/symbolic/run-differential.sh --tier all --impl native \
  --python "$(command -v python3.11)"
```

Add `--list` to see the selected native drivers. `--impl rust` still runs the
comparison between the Rust port and the Python oracle.

## Corpus baselines

`conformance/baselines/small-core-<profile>-w<workers>.json` are compact digests
(`dive-conformance report baseline`) of small-tier Core reports on `main`: each
model's outcome and observables (verdict, error class and code, physical exit,
violated property, distinct and generated counts, depth) per worker count, and
each module's outcome. `dive-conformance run --baseline <file>` fails (exit 1)
when a model or module that agreed in the baseline no longer does, or any
model result's observables changed while the model does not agree. Improvements
(to `agree`, whose observables then match the golden) are listed and pass.

Refresh a baseline in the PR that improves it (or that deliberately changes an
observable, with the reason in the PR body), from a run of that PR:

```sh
dive-conformance run --impl dive:core --impl-profile tlc \
  --corpus examples --corpus probes --corpus validation-smoke \
  --corpus configured-temporal-operators <the other ratchet corpora> \
  --tier small --workers 1 \
  --jobs 2 --tlc-budgets --budget-cap 900 --report-dir "$OUT" --no-summary
dive-conformance report baseline "$OUT"/<run-id>.json --only models \
  --out conformance/baselines/small-core-tlc-w1.models.json
dive-conformance report baseline "$OUT"/<run-id>.json --only modules \
  --out conformance/baselines/small-core-tlc-w1.modules.json
```

The TLC-profile baseline is two files, its models and its modules, to keep
each under the 100 KB evidence limit; `run` takes `--baseline` once per file
and merges them. The default profile adds `--no-sany` and writes the single
file `small-core-dive-w1.json`.
`report summarise` regenerates `docs/conformance.md` from the same reports.

The model gates and nightly runs pass `--tlc-budgets --budget-cap 900`
(ADR 0107): each model gets `max(60 s, 10 × golden TLC elapsed)`, hard-capped at
900 s. Both dive profiles receive explicit
time and memory budgets, and the harness allows a further 30 s only for
uninterruptible work before killing the process. A budget stop is a resource
finding, never agreement or an unsupported feature. These runs do not depend
on dive's default budgets.

## R2 speed measurement

R2 (`docs/RELEASE.md`) compares Core with pinned TLC on one host at one
worker. A gate number follows the
[R2 measurement procedure](performance.md#r2-measurement-procedure); the
commands below are its building blocks. Time TLC once, then reuse that report instead of re-timing TLC:

```sh
dive-conformance run --impl tlc --corpus examples --tier all --workers 1 \
  --no-sany --report-dir "$TLC_OUT" --no-summary
dive-conformance run --impl dive:core --impl-profile dive --corpus examples \
  --tier all --workers 1 --tlc-timings "$TLC_OUT"/<run-id>.json \
  --report-dir "$OUT" --no-summary --filter <model>...
```

`--tlc-timings` takes the single-worker elapsed time of every model the TLC
report completed (`agree` or `known-upstream-change`) and gives that model a
Core `--time-limit` of `max(10 s, 2 × TLC elapsed)`, hard-capped by
`--budget-cap` (default 900 s). It implies `--tlc-budgets`, so models without
a cached time keep that policy. A Core run that would fail R2 stops at its
budget instead of running to completion. A TLC report taken at another
`--jobs` or `--xmx`, or on another corpus pin, is refused. The gate
number itself comes from `dive-conformance r2`
([Running it](performance.md#running-it)), which applies every rule of the
procedure.

After the usual summary the run prints the R2 summary and writes it to
`<report-dir>/<run-id>-r2.json`: dive/TLC wall-clock ratio (both including
start-up) for each agreeing model (`agree` or `expected-divergence`), their
geometric mean, budget stops with lower-bound ratios, the models above 1x
and above 2x, and the untimed models. A budget stop at 2x counts as above 2x.
If the TLC report's host differs from this one (OS, architecture, kernel, CPU
count or memory), the summary says so; such times are triage only. Keep
models whose TLC time is ten minutes or more out of local runs; measure them
once on a quiet node.
