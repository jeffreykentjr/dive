# 0169: Symbolic format compatibility

- **Status:** accepted
- **Date:** 2026-12-09

## Context

Issue #1416 asks which symbolic formats are a compatibility promise, for how
long, and that reading the previous version be tested. Users and Sail keep
symbolic files across processes and versions: predicates, certificates, path
receipts, closure receipts, seals and obligation caches. 0.2 shipped without
the symbolic worker (#1420), so the files in the field come from the
source-tree Python preview, which also is how Sail called the engine. The Rust
port (ADR 0168) replaces that engine in 0.3.

The formats fall into four groups that need different promises:

- rows a run prints (`dive-symbolic-report-v1` and the other `*-report-v1`,
  `dive-property-proof-v1`, `dive-source-obligations-v1`);
- stored proofs a later run reads back and re-checks
  (`finite-state-predicate-v1`, `dive-whole-values-predicate-v1`,
  `dive-occupancy-support-v1`, `dive-finite-induction-certificate-v1`,
  `source-named-induction-v1`, `dive-symbolic-path-receipt-v1`);
- authenticated caches that let a run skip work it already did: the
  `closure_receipt` of a predicate file, the `seal` of a whole-values
  predicate or a finite-induction certificate, and
  `source-obligation-cache-v1`;
- interchange between parts of one build (`dive-symbolic-input-v2`,
  `dive-orbit-proof-input-v1`, `dive-symbolic-replay-v1`).

The Python engine bound its caches to an identity hashed from its own source
files, the exporter, CUDD and the interpreter. Z1 (#1488) bound the Rust ones
to the crate version alone, so two builds of `main` between releases shared an
identity even when the discharge code differed.

## Decision

1. **Rows** follow the command-report rules of `docs/user/reports-and-errors.md`:
   stable fields within a version, new optional fields allowed, an
   incompatible change takes a new version and a `CHANGELOG.md` migration
   entry. Timings, paths and member order are not part of the contract.
2. **Stored proofs** are never trusted: a reader re-checks the content against
   the model it is given. Each release reads every stored-proof version the
   previous minor release wrote; 0.3 reads the files of the Python preview. An
   unknown version is refused by name.
3. **Authenticated caches** carry no cross-version promise. They bind
   `formats::IMPLEMENTATION`, which is `dive-symbolic <version> epoch <n>`. An
   artifact with another identity, including every Python-signed one, is read,
   authorizes nothing, and its obligations are discharged again
   (`authorized_closure: false`, `reused_obligations: 0`, or a cache input
   other than `authenticated`).
4. **The identity epoch** (`formats::EPOCH`) covers every source that can
   change a verdict an artifact vouches for, listed in
   `formats::EPOCH_COVERS`: all of `dive-bdd`, `dive-symbolic`, `dive-eval`,
   `dive-model`, `dive-ir` and `dive-value`, and the `dive-api` symbolic code
   with the finite-induction helper. The evaluator and binder are covered
   because the finite-induction certificate and whole-values seals bind
   source-level data, not diagram content, so a fix there must not let an
   old seal skip a closure check. `formats::EPOCH_SOURCES` records the
   digest of those files, and a test in `crates/dive-symbolic/tests/formats.rs`
   fails, printing the new digest, until a change to any of them bumps the
   epoch.
5. **Interchange formats** carry no promise: both sides come from one build,
   and a reader refuses any other version by name.
6. **Capabilities** are `dive_api::symbolic::capabilities()`, the names the
   Python installation listed under `libexec/dive-symbolic/capabilities/`.
7. **Evidence.** `crates/dive-api/tests/fixtures/symbolic-formats/` keeps one
   file of each stored format and cache written by the Python preview, from
   `make_python_preview.py`. The slice that ports a format's reader adds the
   test that reads its preview file; a slice that versions a format keeps a
   fixture of the version it replaces.

Amendment (2026-12-15): [ADR 0175](0175-symbolic-identity-from-source-digests.md)
replaces the epoch of points 3 and 4 with digests of the covered sources
computed at build. The identity is `dive-symbolic <version> sources
<digest>`, `dive-api` binds the proof key to the full identity, and nothing
is bumped by hand.

## Consequences

- `docs/user/symbolic-formats.md` lists every format with its group.
- Upgrading dive, or moving between builds of `main` with different epochs,
  costs one full check for each stored cache, never a wrong answer.
- Any change under `formats::EPOCH_COVERS` edits `formats.rs` too; two such
  changes in flight conflict on that line, which is the intended prompt to
  re-record the digest after rebasing.
- Sail may keep stored Python receipts; they are re-proved, not trusted.
