# 0175: Symbolic identity from source digests

- **Status:** accepted
- **Date:** 2026-12-15

## Context

Receipts, seals and the obligation cache record that the symbolic engine
discharged some obligations; a later run trusts them only while the code
that discharged them is unchanged. ADR 0169 bound them to a hand-bumped
epoch with a recorded digest of the covered sources, checked by a test. Every
pull request that touched a covered file had to claim the next epoch, so
such pull requests conflicted with each other and merged one at a time
(#1417).

## Decision

- Each covered crate (`dive-bdd`, `dive-symbolic`, `dive-eval`, `dive-model`,
  `dive-ir`, `dive-value`, `dive-trace`, and `dive-api` for `src/symbolic.rs` and
  `src/symbolic/`) has a build script that hashes its own covered sources
  (relative paths with `/` separators and file bytes, in path order) and
  exposes the result as `SOURCE_DIGEST`. The script reads only files in its
  own package, and the package ships it, so a build of the published crates
  computes the same value as a build from the repository. `sha2` becomes a
  build dependency of these crates; no internal dependency edge changes.
- `dive_symbolic::formats::IMPLEMENTATION` is the crate version plus the
  combined digest of `dive-bdd`, `dive-ir` and `dive-symbolic`, the crates it
  can see. `dive_api::symbolic::IMPLEMENTATION` combines it with the
  `dive-eval`, `dive-model`, `dive-value`, `dive-trace` and `dive-api`
  digests. `dive-trace` is covered because finite-induction certificate rows
  are decoded with its value reader, and only their targets are rechecked on
  reuse. `dive-api`
  binds the proof key to that identity (`seal::bound_key`) before handing
  it to the engine, so every receipt, seal and cache is bound to every
  covered source without threading the identity through the engine's API.
- The finite-induction example under `crates/dive-api/examples/` is no
  longer covered: it is not shipped and only forwards to
  `dive_api::symbolic::finite`, which is.
- The epoch, its recorded digest and the bump test are removed. Nothing
  frozen embeds the identity: the oracle fixtures name a fixed one, and the
  format tests compute it.

## Consequences

- Pull requests that touch covered sources no longer conflict on the
  identity. Stored artifacts from any other build are discharged again, as
  they were after an epoch bump.
- Any byte change to a covered source, including a comment, changes the
  identity; that costs one full check per stored artifact, never a wrong
  answer.
- A new covered crate copies the build script; a test checks that every
  copy matches.
- Dependency changes are not part of the identity; a dependency bump that
  changes arithmetic must be accompanied by a manual cache-format bump. The
  epoch had the same limit.
