#!/usr/bin/env python3
"""Build one Sail revision for S7 into ~/inst-LABEL, on the Sail node as user bench.

    python3 ~/tools/s7build.py LABEL SAIL_REF

Clones ~/sail into ~/src-LABEL on first use, fetches, checks out SAIL_REF and
records its commit in ~/inst-LABEL.rev. Copies ~/tools/temporal_bench.rs into
Sail's `crates/sail-dive/examples/` for the build and removes it after. Builds
`sail-solve`'s binaries and the `temporal_bench` example in release mode,
installs `sail`, `sail-runtime-worker` and `temporal_bench` into
~/inst-LABEL, stages the temporal worker with Sail's
`scripts/stage-temporal-worker.py`, writes the `sha256sum` lines of what it
installed to ~/inst-LABEL.sha and touches ~/BUILD_LABEL. s7.py reads
~/inst-LABEL.

Prints each command before it runs and stops at the first failure with its
exit status; exits 2 on a usage error.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
from collections.abc import Callable, Sequence
from pathlib import Path

LABEL = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")

Run = Callable[..., int]


class Failed(Exception):
    def __init__(self, command: Sequence[str], code: int) -> None:
        super().__init__(f"{' '.join(command)} exited {code}")
        self.code = code


def run_traced(command: Sequence[str], *, cwd: Path, env: dict[str, str]) -> int:
    print("+ " + " ".join(command), file=sys.stderr, flush=True)
    return subprocess.run(list(command), cwd=cwd, env=env).returncode


def build(label: str, ref: str, *, home: Path, run: Run = run_traced, output: Callable[..., str] | None = None) -> None:
    env = dict(os.environ)
    env["PATH"] = f"{home / '.cargo/bin'}:{env.get('PATH', '')}"
    env["CARGO_NET_GIT_FETCH_WITH_CLI"] = "true"
    source, install = home / f"src-{label}", home / f"inst-{label}"

    def step(*command: str, cwd: Path = home) -> None:
        code = run(command, cwd=cwd, env=env)
        if code != 0:
            raise Failed(command, code)

    if not source.is_dir():
        step("git", "clone", "-q", str(home / "sail"), str(source))
    step("git", "-C", str(home / "sail"), "fetch", "-q", "origin")
    step("git", "fetch", "-q", str(home / "sail"), "+refs/remotes/origin/*:refs/remotes/origin/*", cwd=source)
    step("git", "checkout", "-q", ref, cwd=source)
    head = (output or git_head)(source)
    (home / f"inst-{label}.rev").write_text(head + "\n", encoding="utf-8")
    examples = source / "crates/sail-dive/examples"
    examples.mkdir(parents=True, exist_ok=True)
    bench_source = examples / "temporal_bench.rs"
    shutil.copyfile(home / "tools/temporal_bench.rs", bench_source)
    step("cargo", "build", "-q", "--release", "--locked", "-p", "sail-solve", "--bins", cwd=source)
    step("cargo", "build", "-q", "--release", "--locked", "-p", "sail-dive", "--example", "temporal_bench", cwd=source)
    shutil.rmtree(install, ignore_errors=True)
    (install / "bin").mkdir(parents=True)
    release = source / "target/release"
    for binary in ("sail", "sail-runtime-worker"):
        shutil.copy2(release / binary, install / "bin" / binary)
    shutil.copy2(release / "examples/temporal_bench", install / "temporal_bench")
    step(sys.executable, "scripts/stage-temporal-worker.py", str(install / "bin/sail-runtime-worker"), str(install / "bin"), cwd=source)
    bench_source.unlink(missing_ok=True)
    installed = sorted(p for p in (install / "bin").iterdir() if p.is_file()) + [install / "temporal_bench"]
    lines = [f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p}" for p in installed]
    (home / f"inst-{label}.sha").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (home / f"BUILD_{label}").touch()


def git_head(source: Path) -> str:
    return subprocess.run(["git", "log", "-1", "--format=%H"], cwd=source, capture_output=True, text=True, check=True).stdout.strip()


def parse(argv: Sequence[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("label", help="install label, such as rc; s7.py takes the same label")
    parser.add_argument("ref", help="Sail ref to build")
    args = parser.parse_args(argv)
    if not LABEL.fullmatch(args.label):
        parser.error(f"bad label: {args.label}")
    return args


def main(argv: Sequence[str] | None = None) -> int:
    args = parse(sys.argv[1:] if argv is None else argv)
    try:
        build(args.label, args.ref, home=Path.home())
    except Failed as error:
        print(f"s7build: {error}", file=sys.stderr)
        return error.code
    except OSError as error:
        print(f"s7build: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
