# 0170: In-process compiled finite safety

- **Status:** accepted
- **Date:** 2026-12-11

Supersedes [ADR 0164](0164-optional-compiled-finite-safety.md).

## Context

ADR 0164 offered `dive check --strategy compiled` in the Linux companion. It
generated Rust from the finite relation and compiled it at run time with an
installed pinned `rustc` and linker. dive 0.3 removes the companion: every
symbolic strategy runs in the `dive` process on every install route
([ADR 0161](0161-optional-finite-symbolic-safety.md), amended for 0.3), and
the engine is pure Rust ([ADR 0168](0168-symbolic-engine-crate.md)). A
strategy that needs a toolchain at run time would be absent from
`cargo install`, the release archives and the Rust API. The packed program
that the generated code encoded can be interpreted directly.

## Decision

`--strategy compiled` binds the current module and configuration, lowers the
finite relation to a packed program of guards and updates
(`dive_symbolic::packed::lower`) and searches it in process
(`dive_symbolic::packed::search`). No code is generated or compiled, and
nothing persists between invocations. The report keeps the finite checker
format; `compile_seconds` stays in the row and is always zero.

Admission: layouts up to 63 state bits. Above 32 bits a model with proved
index symmetry over two to six interchangeable lanes keeps the dense orbit
bitset; any other keeps its reached rows in a hash set bounded by half of
`--max-memory`. The
check needs complete `Init` and `Next`, supports configured invariants and
deadlock, and refuses state constraints, liveness and expressions outside the
packed fragment by name.

Search: breadth-first layers over exact packed keys on a dense membership
bitset, with `--workers` 1 to 8 (default 1). Each canonical representative
is kept once and every generated occurrence is counted. When one invariant
fails first on a layer, the packed witness pass rebuilds a shortest word;
for a deadlock or several invariants failing on one layer, an exact Core
search finds it. Either word is replayed independently before it is
reported, `witness_strategy` says which search produced it, and a word that
fails replay is an internal error, never a result. `--trace` is published
only after the finding is accepted.

The time limit covers binding, lowering, search and replay. The memory budget
bounds the check's growth in resident memory, and the bitset gets half of it.
`--strategy auto` picks this strategy for a 22 to 32 bit layout whose packed
program passes admission and whose bitset fits a quarter of the budget.

## Consequences

The compiled strategy is available wherever `dive` is, with no toolchain,
linker or temporary build directory. The ordinary Core entry point continues
to handle general models, including liveness.
