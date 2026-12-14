#!/usr/bin/env python3
"""Run one bounded scale cell in a new directory, inside the host's 24 GiB cgroup.

    kvs-large-cell.py core|tlc|symbolic WORKERS INPUT-DIRECTORY NEW-RESULT-DIRECTORY [MODULE CONFIG]

INPUT-DIRECTORY holds `dive`, `jre/bin/java`, `tla2tools.jar` and, unless
MODULE and CONFIG are given, `KVS/MCKVS.tla` and `KVS/MCKVSSafetyLarge.cfg`.
The inputs and exact tool versions are described in the performance data
index (docs/developer/large-models.md). WORKERS is 1 or 8; `symbolic` is
single-worker.

The checker runs pinned to CPUs 0-15 and NUMA node 0 memory under
`/usr/bin/time` and `timeout` (600 s; Core gets 615 s because it prints its
own stopped report after its 600 s limit). NEW-RESULT-DIRECTORY, which must
not exist, receives `result` (stdout), `stderr`, `time-and-rss` (wall seconds
and peak KiB) and `exit-code`.

Exits 0 when the checker ended as expected (any of symbolic 0, core 0 or 5,
tlc 0 or 124 for its time limit), 1 otherwise, and 2 on a usage error.
"""

from __future__ import annotations

import os
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

EXPECTED = {"symbolic": {0}, "core": {0, 5}, "tlc": {0, 124}}
USAGE = "usage: kvs-large-cell.py core|tlc|symbolic WORKERS INPUT-DIRECTORY NEW-RESULT-DIRECTORY [MODULE CONFIG]"


class Usage(Exception):
    pass


def command(mode: str, workers: str, source: Path, output: Path, module: Path, cfg: Path) -> tuple[list[str], int]:
    """The checker command and its timeout in seconds."""
    if mode == "core":
        return ([str(source / "dive"), "check", str(module), "--config", str(cfg), "--workers", workers,
                 "--fp", "0", "--seed", "0", "--compat=tlc", "--time-limit", "600s", "--max-memory", "24g",
                 "--output", "json"], 615)
    if mode == "tlc":
        return ([str(source / "jre/bin/java"), "-Xmx16g", "-XX:+UseParallelGC", "-XX:ActiveProcessorCount=8",
                 "-jar", str(source / "tla2tools.jar"), "-workers", workers, "-seed", "0", "-fp", "0",
                 "-metadir", str(output / "states"), "-config", str(cfg), str(module)], 600)
    if mode == "symbolic":
        if workers != "1":
            raise Usage("symbolic is single-worker")
        return ([str(source / "dive"), "check", str(module), "--config", str(cfg), "--strategy", "symbolic",
                 "--output", "json"], 600)
    raise Usage(f"unknown checker {mode}")


def measured(argv: Sequence[str], seconds: int) -> list[str]:
    """The checker under time, timeout, taskset and numactl, as the cells ran."""
    return ["/usr/bin/time", "-f", "%e %M", "-o", "time-and-rss",
            "timeout", "--kill-after=5s", f"{seconds}s",
            "taskset", "-c", "0-15", "numactl", "--membind=0", *argv]


def plan(args: Sequence[str]) -> tuple[str, list[str], int, Path]:
    if len(args) not in (4, 6):
        raise Usage(USAGE)
    mode, workers = args[0], args[1]
    if workers not in ("1", "8"):
        raise Usage("expected one or eight workers")
    source = Path(args[2]).resolve(strict=True)
    output = Path(os.path.abspath(args[3]))
    module = Path(args[4] if len(args) == 6 else source / "KVS/MCKVS.tla").resolve(strict=True)
    cfg = Path(args[5] if len(args) == 6 else source / "KVS/MCKVSSafetyLarge.cfg").resolve(strict=True)
    argv, seconds = command(mode, workers, source, output, module, cfg)
    return mode, argv, seconds, output


def main(argv: Sequence[str] | None = None, run=subprocess.run) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args[:1] in (["-h"], ["--help"]):
        print(__doc__)
        return 0
    try:
        mode, checker, seconds, output = plan(args)
    except Usage as error:
        print(error, file=sys.stderr)
        return 2
    except OSError as error:
        print(f"kvs-large-cell: {error}", file=sys.stderr)
        return 1
    try:
        output.mkdir()
    except OSError as error:
        print(f"kvs-large-cell: {error}", file=sys.stderr)
        return 1
    with open(output / "result", "wb") as result, open(output / "stderr", "wb") as errors:
        rc = run(measured(checker, seconds), cwd=output, stdout=result, stderr=errors,
                 env={**os.environ, "LC_ALL": "C"}).returncode
    (output / "exit-code").write_text(f"{rc}\n", encoding="utf-8")
    if rc in EXPECTED[mode]:
        return 0
    print(f"{mode} failed with exit {rc}; see {output}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
