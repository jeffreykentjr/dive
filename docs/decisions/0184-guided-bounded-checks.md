# 0184: Guided bounded checks

- **Status:** accepted
- **Date:** 2026-12-26

## Context

A search for a particular counterexample can restrict the branches taken
at each step and the depths at which each invariant is tested. Apalache's
`search.transitionFilter` and `search.invariantFilter` match whole labels.
Issue #2098 requires the result to disclose the restriction.

## Decision

Use the existing bounded SMT encoding. Select lowered branches before
grounding their choices. Keep the original deadlock relation and require
independent replay against the original configuration. Reject filters for
induction and exhaustive strategies.

`dive-api` takes a direct dependency on `regex-lite`, already pinned in
the workspace lockfile. It provides regular expressions with bounded
compilation size and no backtracking search. Parsing once at the API
boundary gives CLI and Rust callers the same diagnostics. `dive-smt`
receives selection functions and has no dependency on pattern syntax.

## Consequences

The filtered result records the expressions, index ranges and omitted
questions. Its coverage depends on the lowering and branch order of
the current model. A changed model or checker can change the selection.
The original configuration can reject a candidate when a skipped
invariant would have stopped the trace earlier.
