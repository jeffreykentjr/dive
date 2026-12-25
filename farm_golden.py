"""Farm job: goldens for one corpus, symbolic tests, clippy and format."""

import os
import pathlib
import shutil
import subprocess
import sys

OUT = pathlib.Path(os.environ["FARM_OUT"])


def step(name: str, command: str) -> None:
    """Run one shell command and report its exit code."""
    print(f"{name}={subprocess.run(command, shell=True, check=False).returncode}", flush=True)


def main() -> int:
    """Take the corpus id and the golden reason."""
    corpus, reason = sys.argv[1], sys.argv[2]
    step("golden", "cargo run -p dive-conformance --release --locked -- golden generate "
         f"--corpus {corpus} --tier all --reason '{reason}'")
    base = pathlib.Path("conformance/golden/tlc-2026.10.06.014338")
    if (base / corpus).is_dir():
        shutil.copytree(base / corpus, OUT / "golden" / corpus)
    step("tests", "cargo nextest run -p dive-api -p dive-symbolic --locked --no-fail-fast "
         "-E 'binary(symbolic) + package(dive-symbolic)'")
    step("clippy", "cargo clippy --workspace --all-targets --locked -- -D warnings")
    step("format", "cargo fmt --all")
    for path in sys.argv[3:]:
        target = OUT / "formatted" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(path, target)
    return 0


if __name__ == "__main__":
    sys.exit(main())
