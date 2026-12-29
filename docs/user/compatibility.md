# Compatibility with TLC

Pass `--compat=tlc` to get TLC's behavior for integer bounds, comparison and
exploration order, fingerprints, seed handling and run defaults. The CLI also
reads `DIVE_COMPAT=tlc`. Rust requests have compatibility fields, and
low-level checking uses `CheckOptions::tlc(fp_index, seed)`.

Where dive cannot reproduce TLC, the case is listed with a reproducer under
[compat gaps](../tlc-differences.md#compat-gaps), or refuses by name.

| Behavior | Dive default | With `--compat=tlc` |
| --- | --- | --- |
| Integers | Unbounded | 32-bit range with overflow errors |
| CHOOSE/value exploration | Canonical order | TLC's encounter-dependent ordering |
| Structural comparisons | TLA+ comparisons, including ones TLC refuses | TLC's comparison/error behavior |
| Tuple key of a different length than every record field name | Core and trace replay skip the update ([D-068](../tlc-differences.md#d-068-except-on-a-record-at-a-tuple)) | Core and symbolic checking refuse it. |
| Untyped model value as an `EXCEPT` key on a tuple | Leaves the tuple unchanged ([D-070](../tlc-differences.md#d-070-except-at-a-model-value)) | Core reports an evaluation error. Symbolic checking reports `unsupported`. |
| Untyped model value as an `EXCEPT` key on a record | Leaves the record unchanged ([D-070](../tlc-differences.md#d-070-except-at-a-model-value)) | Core and trace replay leave the record unchanged. Symbolic checking reports `unsupported`. |
| `TLCGet("level")` read through an operator argument | Read in each state. TLC keeps the value of level 1 ([D-086](../tlc-differences.md#d-086-a-level-read-through-an-operator-argument)). | The same |
| A variable named through a selector, as in `UNCHANGED P!1` | Assigned. TLC stops with an error ([D-089](../tlc-differences.md#d-089-a-variable-named-through-a-selector)). The symbolic strategies may report `unsupported`. | The same |
| `EXCEPT` on `<<>>` at a key that is no integer | Core and trace replay leave it unchanged. Symbolic checking does the same or reports `unsupported` ([D-078](../tlc-differences.md#d-078-except-on-an-empty-tuple)). | The same |
| Typed model value such as `T_a` as an `EXCEPT` key on a record | Core reports an evaluation error, as TLC does. | Core refuses the membership test of a typed model value ([D-070](../tlc-differences.md#d-070-except-at-a-model-value)). |
| `@` in a local operator within EXCEPT | Reads the update enclosing the definition | Core and trace replay read the active update at the call site. Symbolic checking refuses across updates. |
| Safety workers | Automatic parallel width | One by default; an explicit width is reported |
| Fingerprints | Native combination | TLC polynomial scheme, selectable with `--fp` |
| Symmetry with temporal properties | Unreduced checking over the whole run ([symmetry with liveness](../tlc-differences.md#d-005-symmetry-with-liveness-uses-the-full-state-space)) | The same unreduced checking, a [compat gap](../tlc-differences.md#compat-gaps); an explicit `--symmetry-liveness=tlc` asks for TLC's reduced liveness checking, which refuses by name |
| Temporal checking | Deterministic checks at completed levels | One final check after exhaustion; TLC's wall-clock schedule is not reproduced |
| `--lncheck final --lasso short` | Refuses by name (exit 3) when the model has temporal properties | Same |
| Wall-clock budget (`--time-limit`) | None unless set; a set limit ends in `stopped`, exit 5 | None, as in TLC |
| Memory budget (`--max-memory`) | Half of physical memory, then `stopped`, exit 5 | Same ceiling; TLC itself dies with `SYSTEM_OUT_OF_MEMORY` |

In TLA+ modules, `\b11111`, `\o37`, `\h1F` and `31` denote the same
integer. Use either case for the prefix. The selected integer range applies
to the value in any base, including when the literal has leading zeros.

A named opt-in on top of the TLC profile reports the profile as
`tlc+overrides`: for example `--checkpoint-counters retain`,
`--exit-codes native`, or an explicit time limit. Read the resolved profile and
options in the report instead of inferring compatibility from one flag.

`--compat=tlc` never grants host access. Every profile starts with no grants,
and `--allow-io=env,files,exec` grants categories explicitly. dive does not
implement external inputs: with the grant, a specification that reaches
`IOUtils!IOEnv` or `IOUtils!Deserialize` refuses by name with exit 3. See
[host inputs](modules.md#host-inputs-and-explicit-grants).

## Action composition

Action composition (`A \cdot B`) uses `--action-composition=tla` by default and
counts only composed successors. dive supports a pure enumerable first stage
that assigns every variable, followed by a deterministic tail with one
assignment `v' = e` per variable, where `e` is unprimed, optionally inside
conjunctions and `LET`. The tail reads the intermediate state, and the reported
edge connects the original state to the final state. Duplicate final candidates
still count.

These refuse by name: incomplete intermediate states, effects, nested or
recursive composition, a tail dive cannot show to be deterministic, and
generation with pending conjuncts or preassigned variables. Predicates on complete steps use the same composition
relation.

The symbolic strategies also accept a tail with guards or several successors
and a composition inside another. A violation whose trace passes through such a
step cannot be replayed, and is refused rather than reported. `--compat=tlc`
refuses every composition there.

From a source checkout:

```sh
dive check crates/dive-api/tests/fixtures/core-composition/specs/Reduction/Reduction.tla \
  --config crates/dive-api/tests/fixtures/core-composition/specs/Reduction/Reduction.cfg \
  --workers 1 --seed 0 --fp 0
```

This succeeds with 3 distinct states, 7 generated states and depth 2. TLC with
its experimental composition switch counts 13 generated states, including six
intermediate states.

`--compat=tlc` turns composition off. Add `--action-composition=tla` to keep
composition with the profile's other switches. `--action-composition=tlc` and
its `-Dtlc2.tool.impl.Tool.cdot=true` spelling ask for TLC's intermediate
accounting; dive runs them with the TLA+ meaning instead, so the states
generated leave out TLC's intermediate states, and reports
`options.action_composition` as `tla` with
`options.action_composition_requested` as `tlc`. An
explicit composition option takes precedence over the profile regardless of
flag order, and `options.action_composition` reports the resolved setting. See
[how composition differs from TLC](../tlc-differences.md#d-022-action-composition-works-by-default-with-its-tla-meaning).

## Seeds and replay

Record the reported seed and fingerprint settings to replay a run. The
independent validator refuses a random trace whose draw order it cannot align.
DFID in the TLC profile has extra seed rules, described in [DFID](dfid.md).

## Temporal checking in the TLC profile

An eligible `--compat=tlc` request checks temporal properties once after
exhaustion, with TLC's value semantics and a short, independently validated
lasso. The report records the final/short mode and keeps profile `tlc`. dive
does not reproduce TLC's exact lasso choice, so there is no `--lasso tlc`
mode; asking for it is a usage error.

The default profile uses the same analyzer at deterministic completed-level
boundaries ([periodic liveness checking](../tlc-differences.md#d-014-periodic-liveness-checking-has-a-replayable-schedule)).
[Temporal checking](temporal.md#ordinary-checking-in-the-tlc-profile) gives the
eligibility rules, including fingerprint 0 and resident memory, and the
limits. Temporal routes outside them refuse by name. TLC's wall-clock periodic
trigger is not emulated.

## Where the details live

The [differences from TLC](../tlc-differences.md) hold the minimal examples,
measurements, default choices and matching settings for every difference.
dive is compared against one pinned TLC and SANY release, not every historical
TLC release.
