#!/usr/bin/env python3
"""Check pinned Examples directly, without the harness's module search paths.

The checks run on the default engine, which must be Core: every report must
name `engine: core`.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib
import json

# Original configurations: two PlusCal specifications and several temporal ones.
MODELS = (
    "Paxos/MCPaxos",
    "Bakery-Boulangerie/MCBakery",
    "ewd998/EWD998ChanID",
    "DiningPhilosophers/DiningPhilosophers",
    "TeachingConcurrency/Simple",
    "ewd998/AsyncTerminationDetection",
    "TwoPhase/MCTwoPhase",
    "Paxos/MCConsensus",
    "Paxos/MCVoting",
    "locks_auxiliary_vars/Peterson",
)



def fetch_examples(checkout: Path, repo: str, commit: str) -> None:
    git = ["git", "-C", str(checkout)]
    try:
        subprocess.run([*git, "init", "-q"], check=True)
        subprocess.run([*git, "fetch", "-q", "--depth=1", "--no-tags",
                        "--no-recurse-submodules", "--", repo, commit], check=True)
        subprocess.run([*git, "checkout", "-q", "--detach", "--no-recurse-submodules",
                        "FETCH_HEAD"], check=True)
    except subprocess.CalledProcessError:
        sys.exit(f"bare-use: could not fetch the pinned Examples commit {commit}")


def smoke(binary: Path, checkout: Path, commit: str, analyze_only: bool,
          environment: dict[str, str]) -> int:
    if not checkout.is_dir():
        sys.exit("bare-use: fetch the pinned Examples corpus first")
    actual = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    if actual != commit:
        sys.exit("bare-use: Examples checkout does not match its pin")
    clean = subprocess.run(["git", "-C", str(checkout), "diff", "--quiet", "HEAD", "--"], check=False)
    if clean.returncode != 0:
        sys.exit("bare-use: Examples checkout has tracked changes")
    checked = 0
    for model in MODELS:
        source = checkout / "specifications" / f"{model}.tla"

        def run_json(command: list[str]) -> tuple[int, dict]:
            try:
                run = subprocess.run(command, cwd=source.parent, env=environment,
                                     capture_output=True, text=True, timeout=150, check=False)
            except subprocess.TimeoutExpired:
                sys.exit(f"bare-use: {model}: process exceeded its deadline")
            try:
                report = json.loads(run.stdout)
            except json.JSONDecodeError:
                sys.exit(f"bare-use: {model}: invalid JSON, exit {run.returncode}: {run.stderr}")
            if run.stderr:
                sys.exit(f"bare-use: {model}: unexpected stderr: {run.stderr}")
            return run.returncode, report

        status, analysis = run_json([str(binary), "analyze", source.name, "--output", "json"])
        if status != 0 or analysis.get("accepted") is not True:
            sys.exit(f"bare-use: {model}: analysis failed: {analysis.get('diagnostics')}")
        if analyze_only:
            print(f"bare-use: {model}: analysis accepted (checking not tested)", flush=True)
            continue
        status, report = run_json([
            str(binary), "check", source.name, "--output", "json", "--workers", "1",
            "--seed", "0", "--fp", "0", "--time-limit", "2m", "--max-memory", "2g",
        ])
        # The default engine must be Core; a report without `engine` did not
        # run on it.
        if status == 0 and report.get("verdict") == "success" and report.get("engine") == "core":
            checked += 1
            print(f"bare-use: {model}: success on core", flush=True)
            continue
        sys.exit(f"bare-use: {model}: exit {status}, {report.get('verdict')} on "
                 f"{report.get('engine', 'no engine')}: "
                 f"{report.get('message') or report.get('diagnostics')}")
    if analyze_only:
        print(f"bare-use: resolved={len(MODELS)}; checking not tested")
    else:
        print(f"bare-use: resolved={len(MODELS)}, checked={checked}; "
              "no module/library flags; no Core parity credit")
    return 0


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", nargs="?", default=root / "target/release/dive")
    parser.add_argument("--analyze-only", action="store_true", help="test library resolution only, without checking")
    parser.add_argument("--archive", action="store_true",
                        help="fetch a fresh pinned Examples checkout and run the unpacked Dive with an empty PATH")
    arguments = parser.parse_args()
    binary = Path(arguments.binary).resolve()
    config = tomllib.loads((root / "conformance/corpora.toml").read_text())
    examples = next(c for c in config["corpus"] if c["id"] == "examples")
    commit = examples["commit"]
    if arguments.archive:
        with TemporaryDirectory(prefix="dive-bare-use-") as work:
            checkout = Path(work)
            fetch_examples(checkout, examples["repo"], commit)
            return smoke(binary, checkout, commit, arguments.analyze_only, {"PATH": ""})
    cache = Path(os.environ.get("DIVE_CACHE_DIR", Path.home() / ".cache/dive"))
    checkout = cache / "git/examples" / commit
    environment = os.environ.copy()
    for key in ("DIVE_COMPAT", "DIVE_ENGINE"):
        environment.pop(key, None)
    return smoke(binary, checkout, commit, arguments.analyze_only, environment)


if __name__ == "__main__":
    raise SystemExit(main())
