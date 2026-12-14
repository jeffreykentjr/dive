#!/usr/bin/env python3
"""Check a fixed list of models against the committed TLC goldens and fail unless all agree.

    scripts/conformance-gate.py conformance/gates/cm1.txt [--workers 1,4,8] [extra run args...]

Runs `dive-conformance run` (Core, the default engine, by default) on the
models of the list, one model filter per non-comment line, and passes only
when every model ran and its outcome is `agree`, or `expected-divergence` for
a registered outcome (an approved `dive` divergence or a registered `tlc`
compat gap). Every counterexample is validated by the harness with the
independent trace validator (ADR 0016), so `agree-pending-trace-validation`
(a counterexample the validator could not confirm) fails, like `unsupported`
and everything else. It never runs TLC.

Environment:
  HARNESS            harness binary (default target/release/dive-conformance)
  DIVE_GATE_CORPUS   registered corpus (default examples)
  DIVE_GATE_IMPL     implementation (default dive:core)
  DIVE_GATE_PROFILE  dive profile: tlc (default) or dive

Needs release builds of the harness and of dive
(`cargo build --release --locked -p dive-conformance -p dive-cli`) and the
fetched oracles and corpus (the harness's `oracle fetch` and
`corpus fetch --corpus examples`).

Exits 0 when the gate passes, 1 when it fails, and 2 on an empty selection
or a usage error.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Sequence
from pathlib import Path

PROGRESS = re.compile(r"^\[[0-9]+/[0-9]+\] ")
PASSING = re.compile(r"^\[[0-9]+/[0-9]+\] (agree|expected-divergence) ")


def selection(text: str) -> list[str]:
    """The model filters of a gate list: each line without its comment and whitespace."""
    models = []
    for line in text.splitlines():
        model = re.sub(r"\s", "", line.split("#", 1)[0])
        if model:
            models.append(model)
    return models


def verdict(log: Sequence[str], expected: int, status: int) -> tuple[bool, int, list[str]]:
    """Whether the gate passed, how many models ran and the lines that did not agree."""
    progress = [line for line in log if PROGRESS.match(line)]
    bad = [line for line in progress if not PASSING.match(line)]
    return status == 0 and len(progress) == expected and not bad, len(progress), bad


def stream(argv: Sequence[str]) -> tuple[int, list[str]]:
    """Run the harness, echoing its combined output as it arrives; return its status and lines."""
    lines = []
    process = subprocess.Popen(list(argv), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
    assert process.stdout is not None
    for line in process.stdout:
        sys.stdout.write(line)
        sys.stdout.flush()
        lines.append(line.rstrip("\n"))
    return process.wait(), lines


def gate(models_file: Path, extra: Sequence[str], env: dict[str, str], run: Callable = stream,
         clock: Callable[[], float] = time.monotonic) -> int:
    models = selection(models_file.read_text(encoding="utf-8"))
    if not models:
        print("gate: empty selection", file=sys.stderr)
        return 2
    harness = env.get("HARNESS") or "target/release/dive-conformance"
    filters = [arg for model in models for arg in ("--filter", model)]
    start = clock()
    with tempfile.TemporaryDirectory() as out:
        argv = [harness, "run", "--impl", env.get("DIVE_GATE_IMPL") or "dive:core",
                "--impl-profile", env.get("DIVE_GATE_PROFILE") or "tlc", "--corpus", env.get("DIVE_GATE_CORPUS") or "examples",
                "--tier", "all", "--no-sany", "--no-summary", "--tlc-budgets", "--budget-cap", "900",
                "--report-dir", out, *filters, *extra]
        try:
            status, log = run(argv)
        except OSError as error:
            print(f"gate: cannot run {harness}: {error}")
            status, log = 127, []
    passed, seen, bad = verdict(log, len(models), status)
    print(f"gate: {seen} of {len(models)} models run in {int(clock() - start)}s")
    if not passed:
        if bad:
            print("gate: not agreeing:\n" + "\n".join(bad))
        print(f"gate: FAILED (harness exit {status})")
        return 1
    print("gate: passed")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(__doc__ if args else "usage: conformance-gate.py <model-list> [run args...]", file=sys.stdout if args else sys.stderr)
        return 0 if args else 2
    try:
        return gate(Path(args[0]), args[1:], dict(os.environ))
    except OSError as error:
        print(f"gate: cannot read {args[0]}: {error.strerror}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
