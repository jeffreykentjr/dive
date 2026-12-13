#!/usr/bin/env python3
"""Assemble the Python/CUDD symbolic worker in a new output directory.

    package-worker.py EXPORTER NEW_DIRECTORY

The worker is the pinned standalone CPython 3.11 (python-build-standalone
20260203, x86_64 or aarch64 Linux) with the hash-pinned pure packages of
`release-requirements.txt`, dd 0.6.0 built against CUDD 3.0.0, the worker's
Python modules, `EXPORTER` (the `symbolic_input` example) as `symbolic_input`,
and one empty file per capability under `capabilities/`. Every download is
checked against its pinned SHA-256. The tree is built in a temporary
directory and renamed to NEW_DIRECTORY, which must not exist, only when it is
complete.

Building the interpreter with its CUDD binding is the slow part.
DIVE_SYMBOLIC_RUNTIME_CACHE names a directory that keeps it for the next
build. Exits 2 on a usage error or an unsupported architecture and 1 when a
step fails. Needs tar with zstd, a C compiler and make. Tests:
scripts/symbolic/test-package-worker.py.
"""

from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
from typing import Callable, Sequence
import urllib.request

HERE = Path(__file__).resolve().parent
PYTHON_URL = ("https://github.com/astral-sh/python-build-standalone/releases/download/20260203/"
              "cpython-3.11.14%2B20260203-{arch}-unknown-linux-gnu-pgo%2Blto-full.tar.zst")
PYTHON_SHA256 = {
    "x86_64": "40281f47aa93fc96fb4aa51a4ff74284c07ab5304a1de3e8d095e5dba099bb72",
    "aarch64": "00043bdcc556f7c8784b7b621f8bde55aa3177f1a809af4372ca72e3828c887d",
}
CUDD = ("https://codeload.github.com/ivmai/cudd/tar.gz/refs/tags/cudd-3.0.0",
        "5fe145041c594689e6e7cf4cd623d5f2b7c36261708be8c9a72aed72cf67acce")
DD = ("https://files.pythonhosted.org/packages/source/d/dd/dd-0.6.0.tar.gz",
      "4baadadc9b2ebf6136a5b84dc51a43cec5fe91203286cd377e1e093358cdffcd")
MODULES = ("auto", "bounded_path", "check", "compiled", "engine", "finite_certificate", "finite_relation",
           "finite_values", "induction", "obligation_receipt", "occupancy", "occupancy_predicate",
           "occupancy_source", "packed_codegen", "property_proof", "worker_process")
# One empty file each under capabilities/. Trusted callers can issue verify+write in
# one process when named-predicate-repair-v1 is installed.
# crates/dive-api/tests/symbolic_formats.rs reads this list.
CAPABILITIES = (
    "named-predicate-repair-v1",
)

# Runs a command in a directory; raises Failure when it fails.
Run = Callable[[Sequence[str], Path], None]
# Fetches a URL's bytes.
Download = Callable[[str], bytes]


class Failure(Exception):
    """A packaging step failed."""


def run(argv: Sequence[str], cwd: Path) -> None:
    done = subprocess.run(list(argv), cwd=cwd, check=False)
    if done.returncode != 0:
        raise Failure(f"{' '.join(map(str, argv))} exited {done.returncode}")


def download(url: str) -> bytes:
    request = urllib.request.Request(url, headers={"User-Agent": "dive-package-worker"})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=300) as response:
                return response.read()
        except OSError:
            if attempt == 3:
                raise
    raise AssertionError("unreachable")


def fetch(get: Download, url: str, digest: str, target: Path) -> None:
    """Download ``url`` to ``target`` and require its SHA-256."""
    try:
        data = get(url)
    except OSError as error:
        raise Failure(f"download failed: {url} ({error})") from None
    if hashlib.sha256(data).hexdigest() != digest:
        raise Failure(f"digest mismatch: {url}")
    target.write_bytes(data)


def build_runtime(build: Path, arch: str, run_step: Run, get: Download) -> None:
    """worker/python and worker/licenses: the pinned CPython with the pure packages and dd over CUDD."""
    worker, py = build / "worker", str(build / "worker/python/bin/python3.11")
    fetch(get, PYTHON_URL.format(arch=arch), PYTHON_SHA256[arch], build / "python.tar.zst")
    run_step(["tar", "xf", "python.tar.zst", "python/install", "python/licenses"], build)
    (build / "python/install").rename(worker / "python")
    (build / "python/licenses").rename(worker / "licenses")
    # The release interpreter and its bundled setuptools build the pure packages.
    run_step([py, "-Es", "-m", "pip", "--isolated", "install", "--no-deps", "--no-build-isolation",
              "--require-hashes", "-r", str(HERE / "release-requirements.txt")], build)
    fetch(get, *CUDD, build / "cudd.tgz")
    run_step(["tar", "xzf", "cudd.tgz"], build)
    cudd = build / "cudd-cudd-3.0.0"
    run_step(["./configure", "CFLAGS=-O2 -fPIC -std=c99"], cudd)
    run_step(["make", "-j4"], cudd)
    fetch(get, *DD, build / "dd.tgz")
    run_step(["tar", "xzf", "dd.tgz"], build)
    run_step([py, "-Es", "setup.py", f"--cudd={cudd}", "bdist_wheel"], build / "dd-0.6.0")
    wheels = sorted((build / "dd-0.6.0/dist").glob("*.whl"))
    if len(wheels) != 1:
        raise Failure(f"expected one dd wheel, found {len(wheels)}")
    run_step([py, "-Es", "-m", "pip", "--isolated", "install", "--no-deps", str(wheels[0])], build)
    install(cudd / "LICENSE", worker / "licenses/LICENSE.cudd", 0o644)


def install(source: Path, target: Path, mode: int) -> None:
    shutil.copyfile(source, target)
    target.chmod(mode)


def package(exporter: Path, destination: Path, build: Path, arch: str, runtime: Path | None,
            run_step: Run = run, get: Download = download) -> None:
    """Assemble the worker in ``build/worker`` and rename it to ``destination``."""
    worker = build / "worker"
    worker.mkdir()
    if runtime is not None and os.access(runtime / "python/bin/python3.11", os.X_OK):
        for part in ("python", "licenses"):
            shutil.copytree(runtime / part, worker / part, symlinks=True)
    else:
        build_runtime(build, arch, run_step, get)
        if runtime is not None:
            runtime.mkdir(parents=True, exist_ok=True)
            for part in ("python", "licenses"):
                shutil.rmtree(runtime / part, ignore_errors=True)
                shutil.copytree(worker / part, runtime / part, symlinks=True)
    run_step([str(worker / "python/bin/python3.11"), "-Es", "-c",
              "from dd import cudd; assert cudd.BDD().true.dag_size == 1"], build)
    for module in MODULES:
        install(HERE / f"{module}.py", worker / f"{module}.py", 0o644)
    install(HERE / "packed_worker.rs.in", worker / "packed_worker.rs.in", 0o644)
    install(exporter, worker / "symbolic_input", 0o755)
    (worker / "capabilities").mkdir()
    for capability in CAPABILITIES:
        (worker / "capabilities" / capability).touch()
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.move(str(worker), str(destination))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("exporter", type=Path, help="the built symbolic_input example")
    parser.add_argument("destination", type=Path, help="the worker directory to create; must not exist")
    args = parser.parse_args(argv)
    arch = platform.machine()
    if arch not in PYTHON_SHA256:
        print(f"unsupported release architecture: {arch}", file=sys.stderr)
        return 2
    exporter = args.exporter.resolve()
    destination = Path(os.path.abspath(args.destination))
    if destination.exists() or destination.is_symlink():
        print(f"package-worker: {destination} already exists", file=sys.stderr)
        return 1
    if not (exporter.is_file() and os.access(exporter, os.X_OK)):
        print(f"package-worker: {exporter} is not an executable", file=sys.stderr)
        return 1
    cache = os.environ.get("DIVE_SYMBOLIC_RUNTIME_CACHE")
    runtime = Path(os.path.abspath(cache)) if cache else None
    with tempfile.TemporaryDirectory(prefix="package-worker-", dir=destination.parent if destination.parent.is_dir()
                                     else None) as build:
        try:
            package(exporter, destination, Path(build), arch, runtime)
        except (Failure, OSError) as failure:
            print(f"package-worker: {failure}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
