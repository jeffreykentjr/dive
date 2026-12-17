# Symbolic engine port differences

These differences compare the Rust engine with the Python finite symbolic
preview. See the rules for declaring a difference in a probe or report row.
[Differential rules](../../scripts/symbolic/differential/README.md#declared-differences)

Regenerate this document with `python3 scripts/symbolic/differential/declared.py`.

## [E3](../../scripts/symbolic/differential/normalize/E3.toml)

- `pair-exclusion-shape` (probe). Python behavior — refusal, verdict unsupported: engine.py pair_exclusion reads self.types[name] and self.types[name].domain.keys(); a state variable the layout types lack raises KeyError and a function-space domain without keys raises AttributeError, before the quantifier is evaluated. Rust behavior — the shortcut does not apply (pair_exclusion returns None) and the general quantifier decides, so the value is the one the quantifier denotes, or the general evaluation's own refusal.

## [E5a](../../scripts/symbolic/differential/normalize/E5a.toml)

- `accidental-read-refusals`. where induction.read or decode fails by accident of Python's runtime, the Rust refusal is named. A file that is not UTF-8, UTF-16 or UTF-32 text, or not JSON, is "unreadable predicate file: ..." with the syntax error and its character position, where Python quotes UnicodeDecodeError or JSONDecodeError. A document that is not an object, lacks "format", "nodes" or "root", has a "nodes" with no length, or a node that does not unpack into three entries is "malformed predicate file: ...", where Python quotes a TypeError, KeyError or ValueError. Both engines refuse the same files, in the same order of checks.
- `deep-read`. arrays and objects nest up to 1000 levels (the document object is the first) and deeper files are refused as "unreadable predicate file: nesting deeper than 1000 levels". Python stops at its recursion limit, a few levels short of 1000 under check.py, with a RecursionError; files nested between the two read in Rust only.
- `deep-encode`. induction.encode recurses once or twice per diagram level (twice through a complement edge), so under check.py's recursion limit of 1000 a predicate with a path of 500 to 1000 decision nodes or more is refused with a RecursionError when written. The Rust writer has no such limit and writes every predicate up to the node limit.
- `lone-surrogates`. a string with a lone surrogate (an escaped one, or one encoded in UTF-8, UTF-16 or UTF-32, which Python's surrogatepass reads) reads with U+FFFD in its place. No format name, member name or bit the reader checks contains one, so the function read is the same. A receipt is judged by its context, actions and MAC, which a lone surrogate makes invalid in both engines.

## [FIX1560b](../../scripts/symbolic/differential/normalize/FIX1560b.toml)

- `boolean-select-receipt-v2` (masked `format`, `input_sha256`, `exporter_sha256` of `result.row.query`). Python: query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust: query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1560i](../../scripts/symbolic/differential/normalize/FIX1560i.toml)

- `intguard-receipt-v2` (masked `format`, `input_sha256`, `exporter_sha256` of `result.row.query`). Python: query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust: query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1560p](../../scripts/symbolic/differential/normalize/FIX1560p.toml)

- `prefix-guards-receipt-v2` (masked `format`, `input_sha256`, `exporter_sha256` of `result.row.query`). Python: query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust: query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1560r](../../scripts/symbolic/differential/normalize/FIX1560r.toml)

- `read-index-receipt-v2` (masked `format`, `input_sha256`, `exporter_sha256` of `result.row.query`). Python: query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust: query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1560u](../../scripts/symbolic/differential/normalize/FIX1560u.toml)

- `unchanged-nested-receipt-v2` (masked `format`, `input_sha256`, `exporter_sha256` of `result.row.query`). Python: query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust: query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1560x](../../scripts/symbolic/differential/normalize/FIX1560x.toml)

- `except-index-receipt-v2` (masked `format`, `input_sha256`, `exporter_sha256` of `result.row.query`). Python: query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust: query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1705](../../scripts/symbolic/differential/normalize/FIX1705.toml)

- `seq-conversion-receipt-v2` (probe). Python behavior — query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust behavior — query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1806](../../scripts/symbolic/differential/normalize/FIX1806.toml)

- `seq-domain-receipt-v2` (probe). Python behavior — query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust behavior — query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1833](../../scripts/symbolic/differential/normalize/FIX1833.toml)

- `lazy-let-receipt-v2` (masked `format`, `input_sha256`, `exporter_sha256` of `result.row.query`). Python: query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust: query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [FIX1851](../../scripts/symbolic/differential/normalize/FIX1851.toml)

- `set-map-receipt-v2` (probe). Python behavior — query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust behavior — query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.
- `set-map-function-receipt-v2` (masked `format`, `input_sha256`, `exporter_sha256` of `result.row.query`). Python: v1 receipt with the exporter stdout and binary digests. Rust: v2 receipt with the canonical document digest and no exporter digest.

## [I1](../../scripts/symbolic/differential/normalize/I1.toml)

- `finite-resolved-paths` (report row). Finite-induction rows print the resolved module and configuration paths, and each engine runs a row in its own copy of the entry's files.
- `finite-binding` (report row). A certificate's binding digest covers the bound question, which holds the module's resolved path, and each engine runs a row in its own copy of the entry's files. Run in one folder, the two engines' bindings are equal.
- `finite-seal` (report row). A certificate seal binds the implementation that made it: Python's interpreter, file digests and worker script, Rust's `formats::IMPLEMENTATION`. Neither engine authenticates the other's seal.
- `seal-context`. the Rust seal is the HMAC of pack([format, IMPLEMENTATION, body]); Python's is pack([format, implementation(exporter), worker digest, body]). IMPLEMENTATION's source digest covers this strategy's source, which is the worker digest's role.
- `in-process-question`. the finite question runs in process, so its refusals carry the exporter's message itself. Python quotes the finite-induction example's stderr with `Error: ` and the outer quotes stripped, which keeps Rust's Debug escapes inside the message (`\"`, `\n`).
- `typed-error-classes`. a false target sends the check to the reachable- failure search when the question reports a Failed error whose message has `false predicate `, and a Limit error is a stop. Python matches the strings `false predicate `, `induction state limit`, `row limit` and `generated-state limit` anywhere in any refusal, model loading included. So an evaluation error or a refused model whose message quotes user text containing `row limit`, `induction state limit` or `generated-state limit` is stopped in Python (exit 4) and unsupported in Rust (exit 2); one quoting `false predicate ` sends Python, not Rust, to the reachable-failure search. The question's own messages give both the same answer.
- `deadline`. the caller's thread reports a deadline or interrupt at once, as Python's supervisor kills its worker. The abandoned thread sees the stop at its next stage and at every state the question generates, and a lock shared with the caller keeps it from publishing a file once the stop is reported. Core's reachable-failure search gets the time left as its time limit and the replay after it is skipped once the check is stopped; Core's check has no interrupt input and does not bound the phase after its search, so a stop during Core's search runs on in the background until Core returns.
- `certificate-read`. a certificate is read as UTF-8 JSON (files.rs, see normalize/K7.toml's capped-json-read). Python's json.loads also reads UTF-16 and UTF-32, and NaN or Infinity, so a certificate in UTF-16 or UTF-32, or with NaN or Infinity outside its predicate table, proves in Python and is inconclusive in Rust. NaN or Infinity inside the table is inconclusive in both: Python's finite question refuses the table it is handed.
- `deep-table`. Python hands the table to the finite question through a file the exporter reads with serde_json, which refuses nesting past 128 levels, so a certificate whose values nest deeper is inconclusive in Python. Rust hands the table over in memory (nesting up to files.rs's 1000 levels) and checks it.
- `write-errors`. a certificate or trace that cannot be published is refused with Rust's io::Error text, where Python quotes its OSError with the temporary file's random name.

## [K2](../../scripts/symbolic/differential/normalize/K2.toml)

- `long-numeral` (probe). Python behavior — refusal at assume, verdict unsupported: int() raises ValueError for a decimal literal over 4300 digits (sys.int_max_str_digits; auto.py and occupancy.py raise it to 8000). Rust behavior — the literal's exact value, so a zero-padded small number evaluates; values outside the profile's range are still refused.
- `deep-nesting` (probe). Python behavior — refusal, verdict unsupported: RecursionError past the interpreter's recursion limit (1000 frames in check.py, 2000 under probe.py), at a depth that depends on the tag mix: under check.py, about 494 `~` inline in one expression and 329 `~` as a chain of definitions. Rust behavior — evaluates up to 2048 nesting levels (limits::EVAL_DEPTH_LIMIT) on a 64 MiB stack (limits::on_engine_stack), then refuses with `expression nesting exceeds the depth limit`. Measured over every tag mix, Python spends at least twice as many frames per TLA+ level as Rust spends depth units, so Rust reaches at least twice as deep as probe.py (2000 frames) and four times as deep as check.py (1000 frames). Off the engine stack it also refuses, with limits::CALLER_STACK_REFUSAL, after 1 MiB of the caller's stack, so no caller overflows.

## [K4](../../scripts/symbolic/differential/normalize/K4.toml)

- `long-conjunction` (probe). Python behavior — refusal at init or witness, verdict unsupported: RecursionError (`maximum recursion depth exceeded`) once a bulleted Init or Next conjunction has a few thousand items, since the walk nests one generator per conjunct. Rust behavior — walks the conjunction while the stack holds: on limits::on_engine_stack 10000 conjuncts bind, and past its 56 MiB budget the walk refuses with limits::ENGINE_STACK_REFUSAL; off the engine stack it refuses with limits::CALLER_STACK_REFUSAL after 1 MiB. Operator calls, LET and \E in the walk each count one level against limits::EVAL_DEPTH_LIMIT.
- `large-product-init` (probe). Python behavior — refusal at init, verdict unsupported: `Init exceeds 100000 expanded witnesses` for every Init with more than 100000 witnesses, since build_initial enumerates them all. Rust behavior — an Init that is a conjunction of one `v \in S` or `v = e` per variable over scalars of the layout, with more than encode::INIT_LIMIT states, is built as the predicate over the layout (encode::initial_predicate), with the product of the set sizes as its generated count; every other shape, and every product within the cap, is enumerated as in Python.

## [K7](../../scripts/symbolic/differential/normalize/K7.toml)

- `frontend-message` (report row). The Rust checker exports in process and words an exporter refusal as `Dive frontend: <message>`; Python quotes the exporter example's stderr, which is Rust's Debug print of its `Err(String)` (`Error: "..."`).
- `linux-only`. check.py refuses every command off Linux ("the symbolic checker currently supports Linux"); the Rust engine has no such rule.
- `path-resolution-error`. "cannot resolve symbolic input or output path: " quotes Rust's io::Error text, not Python's OSError text.
- `nested-links`. paths resolve through at most 1000 symbolic links nested in one another, then are refused as "cannot resolve symbolic input or output path: more than 1000 nested symbolic links". Python stops at its recursion limit (about 992 links, a RecursionError), so chains of 993 to 1000 links resolve in Rust and are refused in Python.
- `integer-range`. integer options are read with Python's int() grammar (ASCII digits only; non-ASCII digits are refused). A value outside the 64-bit integers is refused as "argument OPTION: VALUE is outside the 64-bit integers dive accepts", where Python accepts it or refuses it with a later rule; --path-bound and --k-induction above 2^32 - 1 are refused where Python accepts them.
- `time-limit-underscores`. --time-limit reads a plain float; `1_0` is refused where Python's float() reads 10.
- `capped-json-read`. files.rs reports a file that is not JSON with its own byte position, where Python quotes json.JSONDecodeError; it reads nesting up to 1000 levels and refuses deeper documents by name. An integer token beyond 64 bits is refused as "JSON integer beyond 64 bits", where json.loads reads it exactly; an exact one is written {"int": "..."}. Like json.loads on bytes it skips a leading UTF-8 byte order mark and reads -0 as the integer 0; it refuses UTF-16 and UTF-32 text, NaN, Infinity and lone surrogates, which json.loads reads.
- `validation-tail`. a rejected candidate quotes the validator's JSON report (its last 1500 characters on the engine route), as `dive validate-trace` prints it; when the model cannot be loaded or replayed, the reason is dive-api's message, where Python quotes the validator's empty stdout.
- `validation-profile-environment`. Python reads the profile of each replay from DIVE_COMPAT when it runs dive validate-trace, the Rust checker from its request; both take the profile the worker example reads from DIVE_COMPAT. Auto's Core counterexample replays in the profile Core reports on the Rust engine and in DIVE_COMPAT's on Python.
- `core-search-load-error`. a Core-assisted search that cannot load the model is refused with dive-api's message; Python fails to parse an empty report.
- `usage-messages`. `dive check --strategy ...` on the Rust engine words a combination of strategy selectors and --property-proof as "--property-proof cannot be combined with another strategy" (Python's launcher passes both to argparse). The worker example keeps argparse's messages, prefixed `symbolic_worker: error:` instead of the usage line.
- `auto-core-format`. on the Rust engine, `dive check --strategy auto` prints Core's own JSON report (with counterexample.validation) when it falls back to Core; the Python worker re-dumps it with Python's separators.

## [K7b](../../scripts/symbolic/differential/normalize/K7b.toml)

- `predicate-read-order`. the --verify-predicate file is read after the revision is exported and before it is bound, where Python reads it after binding. A missing or unreadable predicate on a model the bind refuses is refused for the file here and for the model in Python. The message is Python's `[Errno N] <text>: '<path>'` (see non-latin1-predicate-path).
- `publish-error-text`. a trace or predicate file that cannot be published is refused with Rust's io::Error text; Python's OSError text names its temporary file.
- `non-utf8-path`. `module`, `config` and `trace_file` print a path that is not UTF-8 with U+FFFD for each undecodable byte, where Python's json.dumps escapes the surrogates (`\udcff`).
- `validation-deadline`. a deadline that passes during export, binding or trace validation is reported as `stopped` / `time limit` once that step returns, as Python's supervisor reports it; export and validation do not poll the deadline, so they run to the end first.
- `non-latin1-predicate-path`. a --verify-predicate path with a character above U+00FF that cannot be read is refused with Rust's io::Error text (`No such file or directory (os error 2)`), without the path, where Python quotes it.

## [N1](../../scripts/symbolic/differential/normalize/N1.toml)

- `picked-valuation`. the state after "; symbolic source valuation " is the one the BDD package picks; both probes cut the reason there.
- `frontend-message`. the engine exports in process and words an exporter refusal as "Dive frontend: <message>"; Python quotes the exporter example's stderr (`Error: "..."`) or "source export refused".
- `certificate-read`. a --verify certificate that is not JSON is "unreadable named induction certificate: <syntax error> at character N", where Python quotes UnicodeDecodeError or JSONDecodeError. The reader is predicate.rs's, which also reads UTF-16 and UTF-32 text where Python's read_text() refuses it; such a certificate still differs from the proof unless its contents are the same. A leading UTF-8 byte order mark keeps Python's text, "Unexpected UTF-8 BOM (decode using utf-8-sig): line 1 column 1 (char 0)".
- `non-utf8-name`. a --layout, --candidate or --property value that is not UTF-8 is refused before the export as "--<option> is not UTF-8"; Python carries it through surrogateescape and refuses it as naming no definition. Paths that are not UTF-8 are taken as Python takes them.
- `cache-identity`. the obligation cache is bound to formats::IMPLEMENTATION instead of the Python version, platform and file hashes, so a cache either engine wrote is "incompatible" to the other.
- `engine-errors`. every failure of the Rust proof (a stop, an internal error) is an inconclusive line with exit 2; Python exits 1 with a traceback on an exception other than Unsupported, OSError, ValueError and MemoryError.
- `source-obligations-inputs`. source_obligations reports an unreadable module or configuration, and a missing layout, candidate or property, as an inconclusive row; source_obligations.py exits with a traceback or an argparse usage error. A proof that the worker could not finish is the proof's own reason, not "source induction worker did not return a proof or an inconclusive result". The z3 backend is not ported (owner, 2026-12-09).

## [O2](../../scripts/symbolic/differential/normalize/O2.toml)

- `occupancy-frontend-message` (report row). The Rust checker exports in process and words an exporter refusal as `bound exporter: <message>`; Python quotes the exporter example's stderr, which is Rust's Debug print of its `Err(String)` (`bound exporter: Error: "..."`).
- `occupancy-deadline`. a deadline or interrupt during export, admission or trace validation is reported as the bare `stopped` row once that step returns, as Python's supervisor prints it; export, admission and validation do not poll the deadline.
- `occupancy-os-error-text`. a support file that cannot be read, or a trace or support file that cannot be published, is an `error` row with Python's `[Errno N] <text>: '<path>'` wording of the path given; Python's publish error names its temporary file.
- `occupancy-resolve-error`. an output or source path that cannot be resolved (a symbolic link loop) is an `error` row with Rust's io::Error text, where Python quotes its RuntimeError or OSError.
- `occupancy-memory`. `--max-memory` is refused by name until slice X1 (`not ported to the Rust engine: memory budget`); Python's worker limits its address space and reports "occupancy worker memory budget".

## [P3](../../scripts/symbolic/differential/normalize/P3.toml)

- `no-toolchain`. the packed program is searched in process, so no rustc is looked up or started (#1411). compiled.py's refusal "compiled checking requires installed rustc 1.99.0", its errors "Rust compiler startup did not complete", "could not compile packed checker: ..." and "unexpected compiled checker status N", and the stop "Rust compiler startup exceeded its resource envelope" have no Rust counterpart.
- `compile-seconds`. `compile_seconds` is 0, since nothing is compiled; it is a timing field and rowdiff drops it (volatile.toml).
- `sixty-four-bit`. compiled.py refuses a Python whose sys.maxsize is below 2^32 ("compiled checking requires 64-bit Linux"); the Rust search uses u64 rows on every target.
- `witness-rebind`. the witness is decoded with the model the search bound, where compiled.py binds the document again in a fresh manager. The bind is deterministic, so the decoded states are the same.
- `core-witness-deadline`. Core's search and witness reconstruction poll the symbolic supervisor's cancel flag. Independent trace validation can finish after the supervisor has reported a stop.
- `publish-error-text`. a trace file that cannot be published is an `error` row reading "OSError: " and Rust's io::Error text; Python names the OSError subclass and its temporary file.
- `canceled-publication`. Rust commits a staged trace only after accepting the completed result. A stop preserves the destination even if the worker finished preparing the trace (#1557).

## [T1](../../scripts/symbolic/differential/normalize/T1.toml)

- `path-receipt-v2` (report row). The Rust checker binds a path receipt as dive-symbolic-path-receipt-v2 (the canonical document digest, no exporter digest); Python writes v1.
- `path-receipt-v2` (probe). Python behavior — query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust behavior — query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.
- `preview-receipts`. a v1 receipt (the Python preview's) verifies when its binding has exactly the v1 members, its source digests, layout invariant, bounds and induction length equal the query's, and the result equals the fresh check's. Its exporter and input digests cannot be recomputed and are not compared; the full check stands in for them. Python reads no v2 receipt.
- `receipt-read`. the receipt is read as json.loads reads bytes (UTF-8, UTF-16 or UTF-32, a UTF-8 BOM, NaN), with exact integers; Python opens it as UTF-8 text, so a UTF-16, UTF-32 or BOM-prefixed file is refused there. A file that is not JSON is "unreadable path receipt: ..." with the reader's position, where Python quotes JSONDecodeError. A file over 16 MiB is refused as "path receipt exceeds the file limit"; Python has no limit.
- `receipt-equality`. `bound_by` and `same_receipt` compare as Python's == does (true == 1 == 1.0, members in any order).

## [T2](../../scripts/symbolic/differential/normalize/T2.toml)

- `path-inferred-receipt-v2` (probe). Python behavior — query is dive-symbolic-path-receipt-v1: the digest of the exporter's stdout and of its binary. Rust behavior — query is dive-symbolic-path-receipt-v2: the canonical digest of the document, no exporter digest.

## [X1](../../scripts/symbolic/differential/normalize/X1.toml)

- `memory-stop-reason` (report row). Both checkers stop with exit 4. Python's reason names whichever allocation failed first under its address-space limit (here the exporter, which cannot start below about 384 MiB); Rust's is `memory exhausted`, when the decision diagrams outgrow their share of the budget or the process outgrows the budget.
- `memory-budget-meaning`. --max-memory bounds what the check adds. The decision diagrams get half of it as a node budget, and the check stops with `memory exhausted` once the process's resident size has grown by more than the whole budget. Python caps the worker's address space (RLIMIT_AS), which its interpreter, CUDD and the exporter's 64 MiB thread stack count against, so below about 384 MiB Python stops every model before binding ("Dive frontend could not allocate a binder thread", "Dive frontend terminated by signal 11") where Rust checks it. Raised for the owner in docs/open-questions.md ("Symbolic `--max-memory` on tiny models").
- `memory-budget-process-wide`. the growth stop measures the whole process, so in an in-process caller that does other work (Sail, a test harness, several checks at once) that work counts against the budget and can stop a check that fits. Python isolates each check in a worker process. The budget is meant for one check per process (Budget::max_memory's rustdoc); a per-check count would need a tracking allocator.
- `memory-stop-reason (also outside the rows)`. a model that outgrows its budget stops as `memory exhausted` on every route that has no named stop of its own. Python's reason depends on which allocation fails first: `memory exhausted` (MemoryError), a CUDD or helper failure (`... stopped under the memory budget: ...`, `native worker exited under its memory budget`), or an exporter that cannot start.
- `stop-is-prompt`. a deadline, an interrupt or the memory budget ends the check within a few milliseconds wherever the strategy is (binding, a Core search, a trace replay), as Python's supervisor kills its worker. The abandoned engine thread stops at its next poll; a file it was already publishing may still appear, as a Python worker killed mid-write leaves its finished files.
- `packed-bitset-budget`. compiled checking stops with "compiled state bitset exceeds available memory" when the membership bitset needs more than half of --max-memory, before allocating it. Python's compiled worker stops when the allocation fails under its address-space limit.
