# 0179: SMT-LIB transcripts, solved outside dive

- **Status:** accepted
- **Date:** 2026-12-24

## Context

The finite symbolic strategies need a finite layout for every variable.
Induction over unbounded integers needs a theory solver, and dive is pure Rust
and links none. The owner decided that Z3 is reached by calling out to Sail.

## Decision

- A new crate, `dive-smt`, turns the transition form of a model into SMT-LIB 2
  text with one `(check-sat)` per question and composes the verdict from the
  answers. It depends on `dive-symbolic` and `dive-ir`, runs no process and
  reads no file. `dive-api` depends on it.
- Lowering from the bound IR to the transition form lives in `dive-symbolic`.
- `dive-api` runs the solver: `sail runtime execute` by default, or a
  Z3-compatible binary given with `--solver`. dive bundles neither. Every
  question carries a resource limit.
- A counterexample is reported only after `dive-trace` replays it. `unknown` is
  reported as inconclusive, and so is a reachable evaluation error.

## Consequences

An `smt` check needs a program dive does not ship. Verdicts depend on the
solver's soundness for `unsat`; a `sat` answer is not trusted.
