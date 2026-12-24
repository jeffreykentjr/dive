# 0173: One exit-code table for every `dive check` strategy

- **Status:** accepted
- **Date:** 2026-12-14

## Context

The symbolic strategies (`--strategy symbolic`, `occupancy`, `compiled`,
`finite-induction`, `symbolic-path`, `auto` and the proofs) exited with their
own table, added in #1570 after v0.2.0: 1 for a counterexample, 2 for a
refusal or an inconclusive proof, 3 for an internal error and 4 for a stop.
Core's table ([reports and errors](../user/reports-and-errors.md#exit-codes))
gives 3 for a refusal, 4 for an internal failure and 5 for a stop, and TLC's
deciding status for a violation under the default convention. So one CLI
gave different codes for the same outcome depending on the strategy, and a
script that read 4 as a crash misread a clean symbolic stop. `auto` already
exited with Core's code when it fell back to Core. The symbolic table has not
shipped in a release, so changing it now breaks no user (#1821).

## Decision

`dive check` has one exit-code table, Core's, for every strategy and both
`--exit-codes` conventions. The strategies accept `--exit-codes native|tlc`
(default `tlc`), as Core does.

| Outcome | TLC convention | Native |
| --- | ---: | ---: |
| Success, safety proved, or a bounded check (`bounded-safe`, `executions-too-short`) | 0 | 0 |
| Invariant violation | 12 | 10 |
| Deadlock | 11 | 11 |
| Usage error | 2 | 2 |
| Refusal, inconclusive proof or resource limit | 3 | 3 |
| Internal error | 4 | 4 |
| Budget stop or interrupt | 5 | 5 |

An inconclusive proof makes no claim about the model, so it shares the
refusal code. That includes `symbolic-path`'s `induction-inconclusive`, whose
bounded answers stand in the row. `executions-too-short` exits 0, as Core's
bounded path does: every execution ended before the bound, so every state was
checked. When a `--recheck` session reports several counterexamples, the
first in row order decides between the violation codes.
`dive_api::symbolic::ExitStatus` holds the mapping for library callers.

The engine's `dive_symbolic::Status` keeps its worker-protocol codes, which
the Python oracle, the probe and the frozen probe records share. Only
`dive check` maps them to the table above.

## Consequences

Scripts read one table whichever strategy runs. The installed smoke and the
CLI tests pin the unified codes, and the installed-CLI row comparison maps the
Python worker's status to the CLI's before comparing. Comparisons between
engine workers, which use the worker protocol, are unchanged.
