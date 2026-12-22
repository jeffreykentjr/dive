# 0176. Scope and oracles of the symbolic release

- **Status:** accepted
- **Date:** 2026-12-22

## Context

dive 0.3 ships symbolic checking. Users compare it with other TLA+ symbolic
checkers, which handle temporal properties, open constants and unbounded
integers. dive's explicit engine and the frozen records of its earlier Python
engine share assumptions with the symbolic engine or are no longer runnable, so
neither can decide whether a symbolic answer is correct.

## Decision

- The 0.3 scope is the table in [RELEASE.md](../RELEASE.md). It includes action
  and trace invariants, temporal properties with fairness under TLA+
  semantics, open constants, random symbolic simulation and a wider dialect. A
  feature stays out only where the other symbolic checkers also lack it.
- Unbounded integers are covered by SMT-LIB obligations (#1476). dive writes
  them in Rust. Sail discharges them with its pinned Z3, and `dive` alone uses
  a solver the user points it at. No solver enters the build.
- Pinned TLC and a pinned Apalache build are the oracles. Deadlock is graded
  only against TLC. "Cannot answer" is not agreement.
- Release gates require real answers: a refusal of anything in scope fails.
- Release mechanics start when the exit list in RELEASE.md holds.

## Consequences

The symbolic engine needs a richer data representation and temporal checking,
each with its own design. Apalache becomes a pinned input of the conformance
harness. Oracle, solver and timing runs happen outside required CI, which stays
no slower.
