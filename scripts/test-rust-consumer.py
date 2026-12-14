#!/usr/bin/env python3
"""Compile the independent public-API Rust consumer, then run it with an empty PATH.

    scripts/test-rust-consumer.py [extra cargo test arguments...]

The consumer (`crates/dive-api/tests/fixtures/rust-consumer`) is outside the
workspace and builds from its own lockfile, so workspace feature unification
cannot hide a missing public API. This checks its formatting, builds its one
test binary into the workspace's `target/` without running it, then runs that
binary with `--test-threads=1` and an empty PATH, so no `dive` CLI or Java can
be reached.

Exits 0 when the tests pass; otherwise with the failing step's status
(rustfmt, the build or the tests), or 1 when the build did not produce
exactly one test binary.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from collections.abc import Callable, Sequence
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "crates/dive-api/tests/fixtures/rust-consumer/Cargo.toml"


def test_binaries(messages: str) -> list[str]:
    """The test executables in cargo's `--message-format=json` output."""
    found = []
    for line in messages.splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if (event.get("reason") == "compiler-artifact" and event.get("target", {}).get("kind") == ["test"]
                and event.get("executable")):
            found.append(event["executable"])
    return found


def consumer(extra: Sequence[str], run: Callable = subprocess.run, root: Path = ROOT) -> int:
    target = str(root / "target")
    env = {**os.environ, "CARGO_TARGET_DIR": target}
    fmt = run(["cargo", "fmt", "--manifest-path", MANIFEST, "--all", "--check"], cwd=root, env=env)
    if fmt.returncode != 0:
        print("rust-consumer: the consumer is not rustfmt-clean", file=sys.stderr)
        return fmt.returncode
    build = run(["cargo", "test", "--manifest-path", MANIFEST, "--locked", "--no-run", "--message-format=json-render-diagnostics",
                 "--target-dir", target, *extra], cwd=root, env=env, stdout=subprocess.PIPE, text=True)
    if build.returncode != 0:
        print(f"rust-consumer: building the consumer failed (cargo exit {build.returncode})", file=sys.stderr)
        return build.returncode
    binaries = test_binaries(build.stdout)
    if len(binaries) != 1:
        print(f"rust-consumer: expected one independent consumer test binary, got {binaries}", file=sys.stderr)
        return 1
    tests = run([binaries[0], "--test-threads=1"], cwd=root, env={**os.environ, "PATH": ""})
    if tests.returncode != 0:
        print(f"rust-consumer: the consumer tests failed (exit {tests.returncode})", file=sys.stderr)
    return tests.returncode


def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args[:1] in (["-h"], ["--help"]):
        print(__doc__)
        return 0
    try:
        return consumer(args)
    except OSError as error:
        print(f"rust-consumer: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
