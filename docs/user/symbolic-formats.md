# Symbolic formats

The symbolic strategies print JSON rows and can store files that a later run
reads back: predicates, certificates, receipts and caches. This page says which
of them are a compatibility contract and for how long.

| Format | Kind | Written by |
| --- | --- | --- |
| `dive-symbolic-report-v1` | Report | `symbolic`, `compiled` and `auto` rows |
| `dive-symbolic-path-report-v1` | Report | `symbolic-path` results |
| `dive-smt-report-v1` | Report | `smt` results |
| `dive-symbolic-terminal-report-v1` | Report | Stops, refusals and errors without a strategy report |
| `dive-property-proof-v1` | Report | `--property-proof` rows |
| `dive-occupancy-report-v1` | Report | `occupancy` rows |
| `dive-finite-induction-report-v1` | Report | `finite-induction` rows |
| `dive-source-obligations-v1` | Report | source obligations rows |
| `finite-state-predicate-v1` | Stored proof | `--write-predicate` with `symbolic` and `--property-proof` |
| `dive-whole-values-predicate-v1` | Stored proof | `--write-predicate` on a whole-values model |
| `dive-occupancy-support-v1` | Stored proof | `--write-predicate` with `occupancy` |
| `dive-finite-induction-certificate-v1` | Stored proof | `--write-predicate` with `finite-induction` |
| `source-named-induction-v1` | Stored proof | named induction certificates |
| `dive-symbolic-path-receipt-v2` | Stored proof | `--write-path-receipt` |
| `closure_receipt` in a predicate file | Authenticated cache | `--property-proof` with a proof key |
| `seal` in a whole-values predicate or certificate | Authenticated cache | `--write-predicate` with a proof key |
| `source-obligation-cache-v1` | Authenticated cache | named induction `--obligation-cache` |

## Reports

Symbolic rows follow the [report rules](reports-and-errors.md#report-compatibility):
within a version, field names, types, required presence, null meanings and
result meanings stay stable, and new optional fields may be added. An
incompatible change takes a new version and a `CHANGELOG.md` entry that
describes the migration. Timings (`seconds` and every field ending in
`_seconds`), paths and JSON member order are not stable.

For path and SMT queries, `module` and `config` identify the input files.
`seconds` measures elapsed wall time through delivery of the result, including
binding and counterexample validation. These fields also accompany a stop
before binding. Check `verdict` to decide whether a result is conclusive.

The Rust entry points are in `dive_api::symbolic`. The lower-level modules
of `dive-symbolic` are unstable implementation interfaces.

## Stored proofs

`--write-path-receipt` writes `dive-symbolic-path-receipt-v2`. The verifier
still reads `dive-symbolic-path-receipt-v1` and reruns the check. A receipt
and a path report have independent format versions.

A stored proof is never trusted. dive checks a predicate or certificate
against the model it is given as if it had found it itself, so a stale or
edited file fails an obligation or refuses; it never turns a wrong answer into
a proof.

Each release reads every stored-proof version that the previous minor release
wrote. dive 0.3 also reads the files of the source-tree symbolic preview. A
version dive does not know is refused by name.

## Authenticated caches

With a proof key (`DIVE_SYMBOLIC_PROOF_KEY` names a 32-byte file readable only
by you), dive signs what it has already discharged so that the next run can
skip it. These signatures bind the implementation that made them:

```text
dive-symbolic <version> sources <digest>
```

The digest is computed when dive is built, from the sources of every crate
that can change a symbolic verdict (the engine, the evaluator and the model
binding), so it changes whenever any of that code changes, also between
releases; dive also binds the proof key to it. A receipt, seal or cache
signed under another version, other sources, another key, or by the
source-tree preview is read and
authorizes nothing: the row reports `authorized_closure: false`,
`reused_obligations: 0` or a cache input other than `authenticated`, every
obligation is discharged again, and the run writes a fresh file. There is no
compatibility promise for these files beyond that.

## Capabilities

`dive_api::symbolic::capabilities()` lists what the engine of the build can
do, for a caller that must agree with it before relying on a feature:

| Capability | Meaning |
| --- | --- |
| `named-predicate-repair-v1` | With `--property-proof` or `finite-induction`, `--verify-predicate` and `--write-predicate` may be given together: one run checks the stored predicate and writes a repaired one. |
