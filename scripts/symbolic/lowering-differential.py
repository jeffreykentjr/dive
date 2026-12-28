#!/usr/bin/env python3
"""Compare the symbolic lowering with TLC over every golden model.

The `symbolic_lowering` example of dive-api runs a model's lowered transition
form on concrete values. This script runs it on each model that has a TLC
golden and compares the answers: verdict for every run, and distinct states,
generated states and depth for a successful one. A model the lowering refuses,
or one too large for the interpreter, is counted and not compared, except in
the `symbolic-lowering` corpus, where every model must be compared.

    cargo run -q --release -p dive-conformance -- corpus fetch
    cargo build --release -p dive-api --example symbolic_lowering
    scripts/symbolic/lowering-differential.py \\
        --interpreter target/release/examples/symbolic_lowering

Exit 0 when no compared model disagrees, 1 otherwise.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tomllib
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ORACLE = "tlc-2026.10.06.014338"
STRICT = "symbolic-lowering"

# The interpreter's failure answers and the golden verdicts they stand for.
VERDICTS = {
    "invariant": "safety-violation",
    "deadlock": "deadlock",
    "eval-error": "evaluation-error",
    "assume-false": "assumption-failure",
}
def _named(reason: str, *names: str) -> dict[str, str]:
    return {
        f"{corpus}/specifications/{model}.cfg": reason
        for corpus, model in (name.split(":") for name in names)
    }


def _pinned(reason: str, answer: str, *names: str) -> dict[str, tuple[str, str]]:
    return {name: (answer, reason) for name in _named(reason, *names)}


# Differences that stay, each pinned to the interpreter's exact answer with its
# reason; any other answer, even TLC's, fails until the entry changes. A backend
# reports the first two groups as no verdict or as its profile's answer, never
# as TLC's success.
EXPECTED = {
    **_pinned(
        "a fault under a quantifier or function is over-approximated",
        "eval-error",
        f"{STRICT}:ShortExists/ShortExists",
        f"{STRICT}:LazyFcn/LazyFcn",
        "symbolic-quantifiers:QuantifierStops/QuantifierStops",
        "symbolic-quantifier-decided:DecidedEarly/ExistsLast",
    ),
    **_pinned(
        "a fault under a quantifier of an ASSUME is over-approximated",
        "assume-false",
        "symbolic-choose-dead:ChooseDead/Found",
        "symbolic-choose-dead:ChooseDead/Missed",
        "symbolic-choose-dead:ChooseDead/Read",
    ),
    **_pinned(
        "a set whose members do not compare is an error here; TLC sorts it lazily",
        "eval-error",
        "literal-set-history-primary:RawScalarEarlyHit/RawScalarEarlyHit",
        "literal-set-history-primary:RawTupleEarlyHit/RawTupleEarlyHit",
        "product-operations:SingletonFunctionDomainHistory/SingletonFunctionDomainHistory",
        "compound-domain-emptiness:EmptyProductSkipsMixedInit/EmptyProductSkipsMixedInit",
        "compound-domain-emptiness:EmptyRecordSkipsMixedInit/EmptyRecordSkipsMixedInit",
        "empty-subset-base-primary:EmptyBase/EmptyBase",
    ),
    **_pinned(
        "TLC refuses a non-tuple asked into an empty product; the test interpreter enumerates the product",
        "ok distinct=3 generated=3 depth=3",
        "product-receivers:AppendMember/AppendMember",
        "product-receivers:ExceptMember/ExceptMember",
        "product-receivers:FunctionMember/FunctionMember",
    ),
    **_pinned(
        "the symbolic strategies check every state of a model with VIEW",
        "invariant Small",
        "symbolic-alias:ViewHides/ViewHides",
    ),
    **_pinned(
        "the symbolic strategies check every state of a model with VIEW",
        "invariant Inv",
        "view-liveness-certificate:InvariantReadsDropped/Unsound",
    ),
    **_pinned(
        "D-047: dive splits a forced argument as written",
        "ok distinct=1 generated=3 depth=1",
        "forced-boolean-formal:ForcedFormal/ForcedFormal",
    ),
    **_pinned(
        "D-079: dive enumerates a function that TLC has already built",
        "ok distinct=2 generated=5 depth=2",
        "selected-function-action:SelectedFunction/BuiltArgument",
    ),
    **_pinned(
        "D-080: dive reads the EXCEPT of an applied function",
        "ok distinct=2 generated=3 depth=2",
        "selected-function-action:SelectedFunction/ExceptApplied",
    ),
    **_pinned(
        "D-071: a constant both substituted and a target",
        "ok distinct=41 generated=82 depth=1",
        "substitution-precedence:ChainedConstant/ChainedConstant",
    ),
    **_pinned(
        "D-052: dive reads a wide cfg integer",
        "ok distinct=1 generated=2 depth=1",
        "cfg-signed-integer:CfgSignedInteger/CfgSignedInteger",
    ),
    **_pinned(
        "dive's integers are unbounded",
        "ok distinct=3 generated=3 depth=3",
        "probes:P1Overflow/P1Overflow",
    ),
    **_pinned(
        "dive's integers are unbounded",
        "invariant ConstantValues",
        "naturals-division:NatDivPinned/NatDivPinned",
    ),
    **_pinned(
        "D-070: a model value is outside the domain of a tuple or record",
        "ok distinct=2 generated=3 depth=2",
        "except-model-key:ModelKeyOnRecord/ModelKeyOnRecord",
        "except-model-key:ModelKeyOnSequence/ModelKeyOnSequence",
    ),
    **_pinned(
        "D-063: a local operator reads the `@` of the update it is written in",
        "ok distinct=3 generated=4 depth=3",
        "except-lexical-at:AtLet/AtLet",
    ),
    **_pinned(
        "D-062: a model value is in a set that holds it, by reflexivity",
        "ok distinct=2 generated=2 depth=2",
        "construction-set-history:ModelBadPrefix/ModelBadPrefix",
    ),
}
# Models of the strict corpus that are refused, each with its reason.
REFUSED = _named(
    "outside the lowered fragment",
    f"{STRICT}:InlineInitLet/InlineInitLet",
    f"{STRICT}:InlineNextLet/InlineNextLet",
    f"{STRICT}:LambdaCapture/LambdaCapture",
    f"{STRICT}:LocalOpArg/LocalOpArg",
    f"{STRICT}:PrimedParam/PrimedParam",
)


def compare(golden: dict, answer: str) -> str:
    """`agree`, `differ`, `refused` or `budget` for one interpreter answer."""
    head = answer.split()[0] if answer.split() else ""
    model = golden.get("model", {})
    if model.get("mode", {}).get("kind", "exhaustive") != "exhaustive":
        return "skipped"
    if head in ("refused", "budget"):
        return head
    result = golden["result"]
    if head == "ok":
        counts = dict(part.split("=") for part in answer.split()[1:])
        expected = result.get("counts") or {}
        same = result["verdict"] == "success" and all(
            int(counts[ours]) == expected.get(theirs)
            for ours, theirs in (
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            )
        )
    else:
        same = VERDICTS.get(head) == result["verdict"]
    return "agree" if same else "differ"


def judge(name: str, corpus: str, outcome: str, answer: str) -> str:
    """The outcome after the registered differences and the strict corpus."""
    if name in EXPECTED and outcome != "skipped":
        return "expected" if answer == EXPECTED[name][0] else "differ"
    if outcome in ("refused", "budget") and corpus == STRICT and name not in REFUSED:
        return "differ"
    return outcome


def corpus_roots(root: Path, cache: Path) -> dict[str, Path]:
    """Where each corpus's files are: in the repository, or in the cache."""
    with (root / "conformance/corpora.toml").open("rb") as file:
        corpora = tomllib.load(file)["corpus"]
    return {
        c["id"]: root / c["path"] if "path" in c else cache / "git" / c["id"] / c["commit"]
        for c in corpora
    }


def models(golden_dir: Path, roots: dict[str, Path]):
    """`(name, corpus, golden, module, cfg)` for every model golden."""
    for path in sorted(golden_dir.rglob("*.json")):
        golden = json.loads(path.read_text())
        if golden.get("kind") != "tlc-model":
            continue
        corpus, model = golden["corpus"], golden["model"]
        base = roots[corpus]
        cfg = base / model["id"]
        module = base / model["module"] if model.get("module") else cfg.with_suffix(".tla")
        yield f"{corpus}/{model['id']}", corpus, golden, module, cfg


def interpret(interpreter: Path, module: Path, cfg: Path, seconds: int) -> str:
    """The interpreter's answer for one model."""
    try:
        run = subprocess.run(
            [str(interpreter), str(module), str(cfg)],
            cwd=module.parent, capture_output=True, text=True, timeout=seconds, check=False,
        )
    except subprocess.TimeoutExpired:
        return "budget"
    for line in reversed(run.stdout.splitlines()):
        if line.startswith("R "):
            return line[2:]
    # A crash is a disagreement, never a skip.
    return f"crash exit {run.returncode}"


def main(argv: list[str] | None = None) -> int:
    """Run the differential and print every disagreement and the totals."""
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--interpreter", type=Path, required=True)
    parser.add_argument("--root", type=Path, default=ROOT, help="the repository")
    parser.add_argument(
        "--cache", type=Path,
        default=Path(os.environ.get("DIVE_CACHE_DIR", Path.home() / ".cache/dive")),
    )
    parser.add_argument("--corpus", action="append", help="only these corpora")
    parser.add_argument("--timeout", type=int, default=60, help="seconds per model")
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args(argv)

    roots = corpus_roots(args.root, args.cache)
    selected = [
        m for m in models(args.root / "conformance/golden" / ORACLE, roots)
        if not args.corpus or m[1] in args.corpus
    ]
    missing = sorted({corpus for _, corpus, _, module, cfg in selected
                      if not (module.is_file() and cfg.is_file())})
    if not selected or missing:
        print(f"no models, or files missing for: {', '.join(missing)}", file=sys.stderr)
        return 1
    interpreter = args.interpreter.resolve()

    def one(model):
        name, corpus, golden, module, cfg = model
        answer = interpret(interpreter, module, cfg, args.timeout)
        return name, golden, answer, judge(name, corpus, compare(golden, answer), answer)

    totals: Counter = Counter()
    refusals: Counter = Counter()
    with ThreadPoolExecutor(args.jobs) as pool:
        for name, golden, answer, outcome in pool.map(one, selected):
            totals[outcome] += 1
            if answer.startswith("refused"):
                refusals[answer[:100]] += 1
            if outcome == "differ":
                result = golden["result"]
                print(f"DIFFER {name}: TLC {result['verdict']} {result.get('counts')}; "
                      f"lowering {answer[:200]}")
    for answer, count in refusals.most_common():
        print(f"{count:4} {answer}")
    print(f"{len(selected)} models: " + ", ".join(f"{k} {v}" for k, v in sorted(totals.items())))
    return 1 if totals["differ"] else 0


if __name__ == "__main__":
    sys.exit(main())
