# 0167: An in-house pure-Rust BDD engine for symbolic proofs

- **Status:** accepted
- **Date:** 2026-12-08

## Context

The symbolic checker is about 9,700 lines of Python (`scripts/symbolic/`) on
CUDD through the `dd` package. To ship in every installed dive it is being
ported to Rust (issue #1408). The owner has ruled out a CUDD FFI: the back end
must be pure Rust in our crates, under `unsafe_code = "forbid"`.

What the Python engine asks of CUDD is narrow:

- a fixed variable order, current and next bits interleaved; dynamic reordering
  is switched off everywhere;
- `and`, `or`, `not`, `equiv`, `ite`, and constant-time comparison with false;
- `and_exists` followed by a next-to-current rename, the hot path of `image`
  and `witness`;
- `let` as rename and as simultaneous substitution of functions; `exist`;
- `cube`, `pick`, `pick_iter`, `support`, `dag_size`, `level_of_var`;
- node traversal (`low`, `high`, `negated`, `var`) for the exact state count
  and for the `finite-state-predicate-v1` transfer format, which writes
  complement edges as negative references.

Models reach about 1,024 state bits, frontiers of 10^5 to 10^7 nodes, and are
run under memory limits of 0.5 to 2.5 GiB.

## Decision

1. **A leaf crate, `dive-bdd`, owns the decision-diagram layer.** It has no
   internal dependencies. Its `BddManager` trait covers exactly the operations
   above, with a node budget, a cancellation hook, an exact `BigUint` model
   count and import/export of the predicate node list. Every operation that
   can create nodes is fallible.
2. **The back end is the in-house `NativeManager`** (owner ruling,
   2026-12-08): safe Rust with no dependency beyond `num-bigint`. It has a
   node arena, a unique table, complement edges in CUDD's canonical form, a
   computed cache, mark-and-sweep collection between operations, and an
   explicit-stack interpreter instead of recursion.
3. **It was chosen over the `oxidd` crate's complement-edge BDD on these
   criteria**, measured by replaying the headline proof models against the
   Python/CUDD run. Both candidates sat behind the trait for the race; oxidd
   has since been removed from the crate, and its columns below are the
   evidence for the choice.
   - identical state counts and identical node counts for every transferred
     predicate;
   - wall time at most 1.5 times Python/CUDD;
   - peak RSS at most 1.25 times Python/CUDD;
   - pure Rust, no C in the build.
4. **`biodivine-lib-bdd` is not a candidate.** Each of its `Bdd` values owns a
   private node vector: there is no shared unique table, so equality is
   structural and frontier, reached set and relations duplicate their common
   nodes. It has no complement edges, so node counts and the transfer format
   cannot match CUDD's, and it substitutes one variable at a time.

## Evidence before the race

Both candidates passed the same tests: random programs over at most 12
variables against truth tables for every operation, the candidates against
each other (same sizes, same exported node lists), exact counts at 200 and 1,024
variables, node budget, cancellation, and 2,048 levels. A fixture written by
`induction.encode` on CUDD is imported and re-exported byte for byte with
CUDD's `dag_size` and the Python checker's state counts.

What oxidd lacked and its wrapper added: support, DAG size, a model count over a
chosen variable list and the predicate export (this crate's own walks over
oxidd's nodes); rename (oxidd's general substitution with variables as
replacements). Cancellation is only polled between oxidd operations, and its
node budget is the capacity of a node store reserved at creation.

Synthetic race (`crates/dive-bdd/examples/bdd_race.rs` and `bdd_race.py`):
breadth-first reachability with one partitioned relation per action, image by
`and_exists` then rename. Best of three runs (two for size 11) on a Ryzen AI
Max+ 395 that other jobs were loading at the time, so read differences under
about 20% as noise. All three engines report the same state count and the
same node count for the reached set.

| Workload | Engine | Wall s | Peak RSS MiB | Peak nodes |
|---|---|---:|---:|---:|
| permutation 10 (3,628,800 states, 414 images) | Python/CUDD | 6.74 | 73 | 763,434 |
| | native | 2.71 | 86 | 1,051,201 |
| | oxidd | 1.50 | 118 | 1,051,257 |
| permutation 11 (39,916,800 states, 560 images) | Python/CUDD | 35.2 | 148 | 2,238,180 |
| | native | 29.8 | 85 | 1,291,835 |
| | oxidd | 21.9 | 125 | 1,291,897 |
| philosophers 48 (2.4 × 10^18 states, 7,056 images) | Python/CUDD | 7.79 | 108 | 775,698 |
| | native | 2.87 | 86 | 1,048,717 |
| | oxidd | 2.13 | 117 | 1,049,017 |
| permutation 11, 800,000-node budget, 2^18 cache | native | 31.7 | 25 | ≤ 800,000 |
| | oxidd | 22.5 | 35 | ≤ 800,000 |

Peak nodes include garbage awaiting collection, so they reflect each engine's
collection policy more than the workload. Both Rust back ends collect when the
node count has doubled past a threshold (2^20 by default); how often the
computed cache is lost to a collection moved these timings by a factor of two
to five, more than the choice of back end did.

## Headline-model race

`crates/dive-bdd/examples/replay` runs the reachability schedule of a
`dive-symbolic-replay-v1` fixture (`docs/developer/symbolic-preview.md`) on
`dive-bdd`, and `scripts/symbolic/replay_reference.py` runs it on CUDD.
The fixtures are exported from the Python engine's own checks of the
KeyValueStore, transaction-commit, EWD998 and EmergencyCall ladders. Every
run below reproduced the engine's verdict, distinct and generated counts,
depth, reached-set node count and the node counts of each layer's frontier,
reached set and source.

`scripts/perf/scale/replay-race.py` produced the table: one process at a time,
pinned, under a 24 GiB cap, best of three for runs under a minute and one run
above. The host is a Ryzen AI Max+ 395 workstation that other jobs were using,
so the figures are directional; the script reruns the race on a quiet host.
[Every row and the fixture digests](../../conformance/reports/perf/2026-12-08-symbolic-replay-race.json).

| Model | Engine | Wall s | Peak RSS MiB | Peak nodes M | Wall / CUDD | RSS / CUDD |
|---|---|---:|---:|---:|---:|---:|
| KVS Medium | Python/CUDD | 0.26 | 53 | 0.0 |  |  |
|  | native | 0.04 | 12 | 0.2 | 0.15 | 0.23 |
|  | oxidd | 0.07 | 94 | 0.3 | 0.27 | 1.76 |
| KVS Small | Python/CUDD | 1.01 | 73 | 0.1 |  |  |
|  | native | 0.22 | 37 | 0.6 | 0.22 | 0.51 |
|  | oxidd | 0.32 | 111 | 0.9 | 0.32 | 1.52 |
| KVS Large | Python/CUDD | 31.8 | 614 | 0.8 |  |  |
|  | native | 6.36 | 303 | 6.8 | 0.20 | 0.49 |
|  | oxidd | 6.44 | 391 | 9.7 | 0.20 | 0.64 |
| KVS 2 txns, 7 keys | Python/CUDD | 22.3 | 184 | 0.2 |  |  |
|  | native | 1.34 | 152 | 3.5 | 0.06 | 0.83 |
|  | oxidd | 1.62 | 240 | 5.1 | 0.07 | 1.31 |
| KVS 3 txns, 4 keys | Python/CUDD | 294 | 609 | 2.7 |  |  |
|  | native | 88.9 | 491 | 14.0 | 0.30 | 0.81 |
|  | oxidd | 134 | 617 | 14.3 | 0.46 | 1.01 |
| TCommit 64 | Python/CUDD | 4.64 | 108 | 0.0 |  |  |
|  | native | 0.28 | 71 | 1.3 | 0.06 | 0.66 |
|  | oxidd | 0.94 | 143 | 1.9 | 0.20 | 1.33 |
| TCommit 128 | Python/CUDD | 154 | 366 | 0.1 |  |  |
|  | native | 4.99 | 416 | 10.1 | 0.03 | 1.14 |
|  | oxidd | 9.02 | 525 | 14.0 | 0.06 | 1.44 |
| TCommit 160 | Python/CUDD | 579 | 630 | 0.2 |  |  |
|  | native | 10.7 | 478 | 14.0 | 0.02 | 0.76 |
|  | oxidd | 20.8 | 524 | 14.0 | 0.04 | 0.83 |
| EWD998 3 | Python/CUDD | 2.25 | 74 | 0.1 |  |  |
|  | native | 0.77 | 83 | 2.1 | 0.34 | 1.11 |
|  | oxidd | 0.76 | 251 | 2.7 | 0.34 | 3.39 |
| EWD998 4 | Python/CUDD | 149 | 1,182 | 2.1 |  |  |
|  | native | 45.5 | 951 | 28.0 | 0.30 | 0.80 |
|  | oxidd | 49.3 | 1,069 | 28.1 | 0.33 | 0.90 |
| EmergencyCall f3 | Python/CUDD | 0.52 | 63 | 0.1 |  |  |
|  | native | 0.12 | 23 | 0.5 | 0.23 | 0.38 |
|  | oxidd | 0.24 | 187 | 0.7 | 0.46 | 2.99 |
| EmergencyCall full | Python/CUDD | 134 | 1,176 | 5.3 |  |  |
|  | native | 75.7 | 964 | 28.1 | 0.56 | 0.82 |
|  | oxidd | 62.2 | 1,150 | 28.0 | 0.46 | 0.98 |
| EmergencyCall local-1 | Python/CUDD | 420 | 1,215 | 10.6 |  |  |
|  | native | 182 | 997 | 28.4 | 0.43 | 0.82 |
|  | oxidd | 159 | 1,159 | 28.3 | 0.38 | 0.95 |
| EmergencyCall local-3 | Python/CUDD | 1,436 | 2,354 | 26.1 |  |  |
|  | native | 678 | 1,543 | 53.6 | 0.47 | 0.66 |
|  | oxidd | 575 | 1,873 | 51.4 | 0.40 | 0.80 |

Peak nodes are CUDD's peak live nodes, and for the Rust engines the nodes
held, garbage included.

### What the time went on

All of these leave every result identical, and they sit behind `BddManager`.
The one-pass product was the in-house engine's alone.

- **Memory plan** (`Config::with_memory_estimate`). A collection discards the
  computed results that mention a reclaimed node, and the next layer asks for
  most of them again. With the first collection at 2^20 nodes, KVS Large took
  37 s in the in-house engine, with 85 collections, and 39 s in oxidd; with
  no collection and a cache of 2^24 entries it took 15 s. The plan is the
  estimate the Python engine gives CUDD (512 MiB to 2 GiB on these rungs):
  five eighths for nodes before the first collection and three eighths for a
  computed cache of exactly that size. On KVS with 3 transactions the cache
  is the lever: 2^24 entries, at 683 MiB, take 56 s where the plan's 491 MiB
  take 89 s.
- **One-pass relational product.** The image's next-to-current rename keeps
  the order, so the in-house engine labels the product's nodes with the
  current variable as it builds them, and falls back to a separate rename
  when it does not. KVS Large 15 s to 12 s, TCommit 64 1.45 s to 0.86 s. With
  the plan and this, the recorded schedule of KVS Large takes 10 s.
- **Clustering** (`BddManager::cluster`). In a callgrind profile of
  EmergencyCall f4, 41% of the instructions were the conjunction of the source
  set with each action's guard, 34% the products and 15% the union of the
  images. Conjoining the guard and the independent partitions of an action
  once, when the relations are bound, removes the first and shortens the
  second; joining the images as a balanced tree shortens the third (KVS with
  7 keys 4.0 s to 3.2 s). EWD998 has nothing to cluster.

| Model | native as recorded s | native clustered s | oxidd as recorded s | oxidd clustered s |
|---|---:|---:|---:|---:|
| KVS Large | 10.0 | 6.36 | 14.5 | 6.44 |
| TCommit 128 | 7.27 | 4.99 | 9.79 | 9.02 |
| EWD998 4 | 45.9 | 45.5 | 49.5 | 49.3 |
| EmergencyCall full | 82.9 | 75.7 | 85.9 | 62.2 |

- **Frontier retention is free here.** CUDD pays for the retained frontiers on
  every operation (EmergencyCall local-1 replays in 309 s without them and
  439 s with). The in-house engine pays at marking only: EmergencyCall full
  took 82 s with the layers kept in the manager and 86 to 88 s with them
  exported or dropped. The port can keep its layers as handles.

### Threads

`BddManager::image` computes the images of a layer's actions on several
threads. oxidd's manager was shared between threads. When this table was
measured, the in-house engine gave each thread a private manager holding the
actions, copied the source set in and merged the unions pairwise. The caller
and the workers together stayed inside the manager's node budget and memory
plan: the caller kept half of the planned nodes and cache and the workers
shared the other half. Every run then stayed within 1.25 times CUDD's peak
RSS, and the threads paid for it: each worker had a sixteenth of the cache at
eight threads, EmergencyCall gained a factor of 2.4 to 2.9, KeyValueStore and
TCommit less than 1.5, and EWD998 lost. The engine has since replaced the
worker managers with one shared node store (see the verdict).

| Model | Engine | 1 thread s | 4 threads s | 8 threads s | CUDD / 8 threads | RSS MiB at 1, 4, 8 |
|---|---|---:|---:|---:|---:|---|
| KVS Large | native | 6.36 | 5.06 | 4.56 | 7.0× | 303, 278, 319 |
|  | oxidd | 6.44 | 3.19 | 2.73 | 11.7× | 391, 407, 404 |
| KVS 3 txns, 4 keys | native | 88.9 | 67.8 | 66.2 | 4.4× | 491, 491, 724 |
|  | oxidd | 134 | 66.8 | 51.8 | 5.7× | 617, 793, 833 |
| TCommit 128 | native | 4.99 | 3.65 | 3.53 | 43.5× | 416, 239, 244 |
|  | oxidd | 9.02 | 2.98 | 2.45 | 62.7× | 525, 532, 548 |
| TCommit 160 | native | 10.7 | 10.6 | 9.70 | 59.7× | 478, 254, 266 |
|  | oxidd | 20.8 | 20.1 | 12.2 | 47.4× | 524, 536, 540 |
| EWD998 4 | native | 45.5 | 48.0 | 79.3 | 1.9× | 951, 1,068, 1,212 |
|  | oxidd | 49.3 | 43.8 | 41.1 | 3.6× | 1,069, 1,291, 1,260 |
| EmergencyCall full | native | 75.7 | 39.7 | 30.5 | 4.4× | 964, 1,035, 1,085 |
|  | oxidd | 62.2 | 38.5 | 33.0 | 4.1× | 1,150, 1,289, 1,316 |
| EmergencyCall local-1 | native | 182 | 98.4 | 77.0 | 5.5× | 997, 1,232, 1,455 |
|  | oxidd | 159 | 93.0 | 86.7 | 4.8× | 1,159, 1,452, 1,492 |
| EmergencyCall local-3 | native | 678 |  | 231 | 6.2× | 1,543, –, 2,399 |
|  | oxidd | 575 |  | 301 | 4.8× | 1,873, –, 2,421 |

The layer checks, the frontier and reached-set updates and the node counts
stay on one thread: about 10 s of EmergencyCall full at any thread count,
and the worker managers' copies in and out added to it. EmergencyCall local-3
has no four-thread run. The oxidd rows were measured before it left the
crate.

## Verdict

Both candidates met the count and wall-time criteria on every rung, at one
thread: the in-house engine takes 0.02 to 0.56 of the Python/CUDD wall time
and oxidd 0.04 to 0.46. KVS Large replays in 6.4 s against 32 s, and
EmergencyCall local-3 in 678 s against 1,436 s (231 s on eight threads).

The in-house engine also meets the memory criterion on every rung: 0.23 to
1.14 of CUDD's peak RSS. oxidd does not: 1.31 to 1.44 on KVS with 7 keys and
TCommit 64 and 128, and 1.5 to 3.4 on the small rungs, where its reserved
node store dominates.

**The in-house engine, with images on several threads as an option.** At one
thread it is as fast as oxidd or faster on every rung but the three larger
EmergencyCall ones, where it is 14 to 22% slower; it uses less memory
everywhere, can be cancelled inside an operation and adds no dependency. On
eight threads with worker managers it stayed inside the memory criterion and
was faster than oxidd on TCommit 160 and EmergencyCall, slower on the other
four rungs.

**The next step is in: image threads share one node store and unique
table.** The private worker managers are gone. A manager keeps the plain
arena while its images run on one thread, so the one-thread path is
unchanged. The first image on several threads moves the nodes, index for
index, to an arena and unique table of atomics; the threads insert with a
compare-and-swap on the bucket head and share the computed cache, and their
images are joined in the order one thread joins them. An image runs on
threads only when the last one of the same actions was large enough to
repay them. The node budget and the memory plan are the manager's own
again. An attempt that runs out of budget on several threads is decided again
on one. Within a few nodes of the smallest budget a one-thread manager fits,
the retry can still run out, because its computed cache is the one the
threads left; that is a budget error, never a different function. Several
threads may fit a budget that one thread does not. The thread rows above were measured with the worker managers; the
evidence campaign measures the shared store on a quiet host and refreshes
the record.

oxidd left the crate with this decision: its wrapper, the cargo feature, the
31 crates it added to `Cargo.lock` and the `RUSTSEC-2024-0370` entry in
`deny.toml`. The truth-table test remains the oracle: random programs
evaluated by enumeration over at most 12 variables.

## Consequences

- The Rust port of the symbolic checker programs against `BddManager`. It
  binds its relations, calls `cluster` once and `image` per layer, and passes
  the memory limit it runs under as the estimate.
- The in-house engine is about 2,000 lines of BDD code that dive owns, along
  with its performance.
- The engine does not reorder variables. If a model needs reordering, this
  decision is reopened.
