#!/usr/bin/env python3
"""Compare `dive check --strategy smt` with the pinned TLC goldens.

For every model of the ``symbolic-smt`` corpus, the bounded verdict, the exit
code and the counterexample depth must match the golden, and induction must
answer as recorded in ``INDUCTION``. The models of ``symbolic-smt-unbounded``
have formulas over all of ``Nat``: TLC must stop with the error ``UNENUMERABLE``, and
the SMT strategy must answer as recorded in ``D077``. CI has no SMT solver, so run this where
one is installed::

    cargo build --release -p dive-cli
    scripts/symbolic/smt-differential.py --solver "$(command -v z3)"

Without ``--solver``, dive uses ``sail`` from ``PATH``.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CORPUS = "symbolic-smt"
UNBOUNDED = "symbolic-smt-unbounded"
BOUND = 16

PROVED = "inductive"
NOT_PROVED = "inconclusive"
UNTYPED = "unsupported"
"""An invariant gives no type conjunct for some variable."""

INDUCTION = {
    "Chooser": UNTYPED,
    "Counter": PROVED,
    "DieHard": UNTYPED,
    "ExceptAtProduct": PROVED,
    "ExceptAtProductMutant": NOT_PROVED,
    "InitExists": UNTYPED,
    "Mutex": UNTYPED,
    "NatBounded": UNTYPED,
    "NatUndecided": UNTYPED,
    "NatViolation": UNTYPED,
    "Queue": UNTYPED,
    "QueuePartial": UNTYPED,
    "Ring": UNTYPED,
    "Stuck": NOT_PROVED,
    "TCommit": PROVED,
    "TCommitMutant": NOT_PROVED,
    "TwoPhase": NOT_PROVED,
    "TwoPhaseNoQuorum": NOT_PROVED,
    "UnboundedInt": UNTYPED,
    "UnboundedIntOff": UNTYPED,
}

#: The golden verdicts a bounded check can reproduce: dive's word and exit.
VERDICTS = {
    "success": ("bounded-safe", 0),
    "safety-violation": ("invariant-violation", 12),
    "deadlock": ("deadlock", 11),
}


#: What TLC reports when it would have to enumerate an infinite set.
UNENUMERABLE = {"verdict": "evaluation-error", "error_class": "TLC_INVARIANT_EVALUATION_FAILED", "exit_code": 76}

#: The bounded answers of D-077, given only where TLC reports UNENUMERABLE.
D077: dict[str, tuple[str, int, int | None]] = {
    "NatBounded": ("bounded-safe", 0, None),
    "NatUndecided": (NOT_PROVED, 3, None),
    "NatViolation": ("invariant-violation", 12, 2),
}


def unbounded(name: str, golden: dict) -> tuple[str, int, int | None]:
    """The D-077 answer of a model, where TLC stopped at an infinite set."""
    result = golden["result"]
    got = {key: result[key] for key in UNENUMERABLE}
    if got != UNENUMERABLE:
        raise SystemExit(f"{name}: D-077 does not cover TLC's {got}")
    return D077[name]


def expected(golden: dict) -> tuple[str, int, int | None]:
    """The verdict, exit code and depth a bounded check owes a golden.

    A model TLC cannot evaluate must come out inconclusive.
    """
    result = golden["result"]
    if result["verdict"] not in VERDICTS:
        return NOT_PROVED, 3, None
    verdict, code = VERDICTS[result["verdict"]]
    depth = None if code == 0 else result["trace"]["length"]
    return verdict, code, depth


def observed(stdout: str, code: int) -> tuple[str | None, int, int | None]:
    """The verdict, exit code and depth of a dive run."""
    try:
        row = json.loads(stdout.strip().splitlines()[-1])
    except (IndexError, ValueError):
        return None, code, None
    return row.get("verdict"), code, row.get("depth")


def check(dive: Path, module: Path, options: list[str]) -> tuple[str | None, int, int | None]:
    """Run one SMT check."""
    done = subprocess.run(
        [str(dive), "check", str(module), "--strategy", "smt", "--time-limit", "300s", *options],
        capture_output=True,
        text=True,
        check=False,
    )
    return observed(done.stdout, done.returncode)


def golden_of(root: Path, name: str, corpus: str = CORPUS) -> dict:
    """The one golden of a model, whichever gating oracle wrote it."""
    pattern = f"conformance/golden/*/{corpus}/specifications/{name}/{name}.cfg.json"
    found = sorted(root.glob(pattern))
    if len(found) != 1:
        raise SystemExit(f"{name}: expected one golden, found {len(found)}")
    return json.loads(found[0].read_text(encoding="utf-8"))


def models(root: Path) -> dict[str, str]:
    """The corpus of each model, by name."""
    return {
        path.name: corpus
        for corpus in (CORPUS, UNBOUNDED)
        for path in (root / "conformance/corpus" / corpus / "specifications").iterdir()
    }


def main(argv: list[str] | None = None) -> int:
    """Check every model; exit 1 when any answer differs."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dive", type=Path, default=ROOT / "target/release/dive", help="the dive binary")
    parser.add_argument("--solver", help="a Z3-compatible binary; default: sail on PATH")
    arguments = parser.parse_args(argv)
    solver = ["--solver", arguments.solver] if arguments.solver else []
    corpora = models(ROOT)
    names = sorted(corpora)
    if names != sorted(INDUCTION):
        raise SystemExit("the corpora and INDUCTION list different models")
    failures = 0
    for name in names:
        corpus = corpora[name]
        module = ROOT / "conformance/corpus" / corpus / "specifications" / name / f"{name}.tla"
        golden = golden_of(ROOT, name, corpus)
        want = unbounded(name, golden) if corpus == UNBOUNDED else expected(golden)
        got = check(arguments.dive, module, ["--path-bound", str(BOUND), *solver])
        induction = check(arguments.dive, module, ["--prove-inductive", *solver])[0]
        agrees = got == want and induction == INDUCTION[name]
        failures += not agrees
        print(f"{'ok  ' if agrees else 'FAIL'} {name}: bounded {got} want {want}; "
              f"induction {induction} want {INDUCTION[name]}")
    print(f"{len(names) - failures} of {len(names)} agree")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
