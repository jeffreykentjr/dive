#!/usr/bin/env python3
"""Check Core's answers on random models against the pinned TLC.

The directory holds, per model, ``NAME.tla``, ``NAME.cfg`` and ``NAME.json``
(Core's answer in the default profile), as written by the campaign of
``crates/dive-api/tests/symbolic_random``. TLC's jar and Java runtime come from
the conformance cache that ``dive-conformance oracle fetch`` fills.

Exit status: 0 when every model agrees, 1 on any disagreement, 2 when the
oracle is missing or a run cannot be completed.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

COUNTS = re.compile(r"^(\d+) states generated, (\d+) distinct states found", re.MULTILINE)
INVARIANT = re.compile(r"^Error: Invariant (\S+) is violated", re.MULTILINE)
STATE = re.compile(r"^State \d+:", re.MULTILINE)


def parse(output: str) -> dict[str, object]:
    """TLC's answer from its printed output."""
    violated = INVARIANT.search(output)
    deadlock = "Error: Deadlock reached." in output
    if violated or deadlock:
        name = violated.group(1).rstrip(".") if violated else "deadlock"
        # A violation by an initial state prints no numbered states.
        depth = len(STATE.findall(output)) or 1
        return {"verdict": "violation", "name": name, "depth": depth}
    if "Model checking completed. No error has been found." in output:
        counts = COUNTS.findall(output)
        if counts:
            generated, distinct = counts[-1]
            return {"verdict": "success", "distinct": distinct, "generated": generated}
    return {"verdict": "none"}


def disagrees(core: dict[str, object], tlc: dict[str, object]) -> bool:
    """Whether Core's answer differs from TLC's in an observable field."""
    if core["verdict"] != tlc["verdict"]:
        return True
    keys = {"success": ("distinct", "generated"), "violation": ("name", "depth")}
    return any(str(core[key]) != str(tlc[key]) for key in keys.get(str(core["verdict"]), ()))


def oracle(cache: Path) -> tuple[Path, Path]:
    """The default oracle's jar and the cached ``java``."""
    pins = tomllib.loads((ROOT / "conformance" / "oracles.toml").read_text())
    pin = next(entry for entry in pins["tlc"] if entry.get("default"))
    jar = cache / "sha256" / pin["sha256"] / "tla2tools.jar"
    javas = sorted((cache / "jre").glob("*/**/bin/java"))
    if not jar.is_file() or not javas:
        raise FileNotFoundError(f"no pinned oracle under {cache}; run `oracle fetch`")
    return jar, javas[0]


def run(model: Path, jar: Path, java: Path, timeout: float) -> str:
    """TLC's output on ``model`` with one worker."""
    with tempfile.TemporaryDirectory() as scratch:
        for suffix in (".tla", ".cfg"):
            source = model.with_suffix(suffix)
            (Path(scratch) / source.name).write_bytes(source.read_bytes())
        command = [
            str(java), "-Xmx2g", "-XX:+UseSerialGC", "-cp", str(jar), "tlc2.TLC",
            "-workers", "1", "-noGenerateSpecTE",
            "-config", f"{model.stem}.cfg", f"{model.stem}.tla",
        ]
        done = subprocess.run(
            command, cwd=scratch, capture_output=True, text=True, timeout=timeout, check=False
        )
    return done.stdout


def check(model: Path, jar: Path, java: Path, timeout: float) -> tuple[str, str | None]:
    """The class of Core's answer, and a report when TLC differs."""
    core = json.loads(model.with_suffix(".json").read_text())
    try:
        output = run(model, jar, java, timeout)
    except subprocess.TimeoutExpired:
        return "timeout", f"{model.stem}: TLC timed out"
    tlc = parse(output)
    if disagrees(core, tlc):
        errors = [line for line in output.splitlines() if line.startswith("Error")][:4]
        return str(core["verdict"]), f"{model.stem}: Core {core} TLC {tlc} {errors}"
    return str(core["verdict"]), None


def main(argv: list[str] | None = None) -> int:
    """Run the comparison over a directory."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument("directory", type=Path, help="directory of exported models")
    parser.add_argument(
        "--cache",
        type=Path,
        default=Path(os.environ.get("DIVE_CACHE_DIR") or Path.home() / ".cache" / "dive"),
        help="conformance cache (default: $DIVE_CACHE_DIR or ~/.cache/dive)",
    )
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--timeout", type=float, default=120.0, help="seconds per model")
    args = parser.parse_args(argv)
    models = sorted(args.directory.glob("*.tla"))
    if not models:
        print("no models", file=sys.stderr)
        return 2
    try:
        jar, java = oracle(args.cache)
    except (OSError, StopIteration) as error:
        print(error, file=sys.stderr)
        return 2
    classes: dict[str, int] = {}
    reports = []
    with ThreadPoolExecutor(max_workers=max(args.jobs, 1)) as pool:
        for kind, report in pool.map(lambda m: check(m, jar, java, args.timeout), models):
            classes[kind] = classes.get(kind, 0) + 1
            if report:
                reports.append(report)
                print(report)
    print(f"{len(models)} models {dict(sorted(classes.items()))}, {len(reports)} disagreements")
    return 1 if reports else 0


if __name__ == "__main__":
    sys.exit(main())
