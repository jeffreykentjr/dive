# 0182: Full parity is the bar for the symbolic release

- **Status:** accepted
- **Date:** 2026-12-23

## Context

[ADR 0176](0176-symbolic-release-scope.md) set the 0.3 symbolic scope as a
feature table. A table of features does not show that real specifications and
the queries other TLA+ symbolic checkers answer are answered, or answered as
fast. Most example specifications are still refused by the symbolic strategies.

## Decision

- 0.3.0 ships only at full parity with other TLA+ symbolic checkers. Parity
  covers checking, a single-action test, trace evaluation and JSON export of a
  specification. A type checker, a server mode and format converters are out.
- A committed scoreboard of queries, constructs, commands and real
  specifications is the measure of parity and the work queue. A refusal never
  counts, and `auto`'s explicit fallback is not a symbolic answer.
- No panel or Apalache query may be slower than pinned Apalache in time or peak
  memory. Only the owner can close a miss.
- Z3 is reached by calling Sail; `--solver` names a user's own solver. dive
  stays pure Rust and bundles no solver.
- The frozen probe digests of the Python engine are replaced by records of
  verdict, counts, depth and exit code that agree with TLC.

## Consequences

[RELEASE.md](../RELEASE.md) gains the scoreboard and speed gates and the added
scope rows. A missing capability or a slower query blocks the release rather
than being listed as a known limit. New evaluator work goes into one evaluator,
so that each construct is implemented once.
