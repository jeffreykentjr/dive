#!/usr/bin/env python3
"""Smoke a packaged release archive the way a user meets it.

Verifies `ARCHIVE.sha256`, refuses an archive with entries outside its one
top-level directory, unpacks it outside the checkout, and checks that every
packaged file is present. On macOS it also checks the ad-hoc signature, that
the binaries are arm64 only, their minimum macOS version
(`MACOSX_DEPLOYMENT_TARGET`, default 11.0) and that they link only system
libraries.

Then, with an empty PATH and environment, it runs `dive --version`, checks
`docs/user/examples/Counter.tla` (success) and its `CounterViolation.cfg`
(exit 12), validates that counterexample with `dive validate-trace`, runs the
same violation through `tlc` (exit 12), and finally runs
`scripts/symbolic/installed-smoke.py` and `scripts/bare-use-smoke.py
--archive` on the unpacked `dive`.

    scripts/smoke-release-archive.py dist/dive-v0.3.0-x86_64-unknown-linux-gnu.tar.gz

Exits 0 when every check passes, 1 on the first failure and 2 on a usage
error.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from collections.abc import Callable, Sequence
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]

PACKAGED = (
    "dive",
    "tlc",
    "LICENSE",
    "README.md",
    "share/dive/tla/FramedFunctions.tla",
    "licenses/README.md",
    "licenses/stdlib/LICENSE",
    "licenses/pluscal/LICENSE",
    "licenses/community-modules/LICENSE",
    "licenses/tlaps/LICENSE",
)

MODELS = ("Counter.tla", "Counter.cfg", "CounterViolation.cfg")

VIOLATION_EXIT = 12

# Library prefixes every macOS install has.
SYSTEM_LIBRARIES = re.compile(r"\s+(/usr/lib/|/System/Library/)")


class SmokeError(Exception):
    """A failed check; the message says which."""


Run = Callable[..., subprocess.CompletedProcess]


def run_bare(command: Sequence[str], *, cwd: Path | None = None) -> subprocess.CompletedProcess:
    """Run a packaged binary with an empty PATH and nothing else in the environment."""
    return subprocess.run(command, cwd=cwd, env={"PATH": ""}, capture_output=True, text=True)


def run_host(command: Sequence[str], *, cwd: Path | None = None) -> subprocess.CompletedProcess:
    """Run a host tool or helper script with the caller's environment."""
    return subprocess.run(command, cwd=cwd, capture_output=True, text=True)


def run_stream(command: Sequence[str], *, cwd: Path | None = None) -> subprocess.CompletedProcess:
    """Run a helper smoke with its output going straight to ours."""
    return subprocess.run(command, cwd=cwd)


def archive_name(archive: Path) -> str:
    """The archive's base name, which must also be its top-level directory."""
    if not archive.name.endswith(".tar.gz"):
        raise SmokeError(f"{archive} is not a .tar.gz archive")
    return archive.name[: -len(".tar.gz")]


def verify_checksum(archive: Path) -> None:
    """Check ARCHIVE.sha256, in the `sha256sum` format, against the archive."""
    checksum = archive.with_name(archive.name + ".sha256")
    try:
        lines = checksum.read_text(encoding="utf-8").splitlines()
    except OSError as error:
        raise SmokeError(f"cannot read {checksum.name}: {error}") from error
    if len(lines) != 1:
        raise SmokeError(f"{checksum.name} must hold exactly one line")
    match = re.fullmatch(r"([0-9a-f]{64}) [ *](.+)", lines[0])
    if not match or match.group(2) != archive.name:
        raise SmokeError(f"{checksum.name} does not name {archive.name} with a SHA-256 digest")
    actual = hashlib.sha256(archive.read_bytes()).hexdigest()
    if actual != match.group(1):
        raise SmokeError(f"{archive.name}: checksum mismatch")
    print(f"{archive.name}: OK")


def outside_entries(members: Sequence[tarfile.TarInfo], name: str) -> list[str]:
    """Entries that are not `name` or under `name/`, or that could escape it."""
    outside = []
    for member in members:
        path = PurePosixPath(member.name)
        inside = path.parts[:1] == (name,) and ".." not in path.parts and not path.is_absolute()
        if not inside or member.issym() or member.islnk() or member.isdev():
            outside.append(member.name)
    return outside


def unpack(archive: Path, name: str, work: Path) -> Path:
    """Unpack the archive into `work` and return its package directory."""
    with tarfile.open(archive, "r:gz") as tar:
        members = tar.getmembers()
        outside = outside_entries(members, name)
        if outside:
            raise SmokeError(f"the archive holds entries outside {name}/: {', '.join(outside)}")
        if hasattr(tarfile, "data_filter"):
            tar.extractall(work, filter="data")
        else:
            tar.extractall(work)
    return work / name


def missing_files(package: Path) -> list[str]:
    """Packaged files that are not in the unpacked package."""
    return [file for file in PACKAGED if not (package / file).is_file()]


def check_darwin(package: Path, minimum: str, run: Run = run_host) -> None:
    """Check the signature, architecture, minimum macOS and linked libraries."""
    for binary in ("dive", "tlc"):
        path = str(package / binary)
        if run(["codesign", "--verify", "--strict", path]).returncode != 0:
            raise SmokeError(f"{binary} has no valid signature")
        archs = run(["lipo", "-archs", path]).stdout.strip()
        if archs != "arm64":
            raise SmokeError(f"{binary} is not an arm64-only binary")
        build = run(["vtool", "-show-build", path]).stdout
        found = [line.split()[1] for line in build.splitlines() if line.split()[:1] == ["minos"] and len(line.split()) > 1]
        actual = found[0] if found else ""
        if actual != minimum:
            raise SmokeError(f"{binary} needs macOS {actual}, expected {minimum}")
        linked = run(["otool", "-L", path]).stdout.splitlines()[1:]
        foreign = [line for line in linked if not SYSTEM_LIBRARIES.match(line)]
        if foreign:
            raise SmokeError(f"{binary} links a library outside the system: {foreign[0].strip()}")


def require(completed: subprocess.CompletedProcess, code: int, what: str) -> None:
    if completed.returncode != code:
        detail = (completed.stdout or "") + (completed.stderr or "")
        raise SmokeError(f"{what} exited {completed.returncode}, expected {code}\n{detail}")


def check_models(
    package: Path,
    models: Path,
    *,
    bare: Run = run_bare,
    host: Run = run_host,
    stream: Run = run_stream,
    root: Path = ROOT,
) -> None:
    """Run the packaged binaries on the Counter examples, then the R3 smokes."""
    dive, tlc = str(package / "dive"), str(package / "tlc")
    models.mkdir(parents=True, exist_ok=True)
    for model in MODELS:
        shutil.copyfile(root / "docs/user/examples" / model, models / model)

    version = bare([dive, "--version"], cwd=models)
    require(version, 0, "dive --version")
    print(version.stdout.strip())
    if not version.stdout.startswith("dive "):
        raise SmokeError(f"dive --version printed {version.stdout!r}")

    success = bare([dive, "check", "Counter.tla", "--workers", "4", "--seed", "7", "--fp", "0", "--output", "json"], cwd=models)
    require(success, 0, "the Counter check")
    (models / "success.json").write_text(success.stdout, encoding="utf-8")
    violation = bare(
        [dive, "check", "Counter.tla", "--config", "CounterViolation.cfg", "--seed", "7", "--fp", "0", "--output", "json"],
        cwd=models,
    )
    if violation.returncode != VIOLATION_EXIT:
        raise SmokeError(f"the violated invariant exited {violation.returncode}, expected {VIOLATION_EXIT}")
    (models / "violation.json").write_text(violation.stdout, encoding="utf-8")
    reports = host(
        [sys.executable, "-I", str(root / "scripts/smoke-release-reports.py"), "success.json", "violation.json", "trace.json"],
        cwd=models,
    )
    require(reports, 0, "smoke-release-reports.py")

    validation = bare(
        [dive, "validate-trace", "Counter.tla", "--config", "CounterViolation.cfg", "--trace", "trace.json",
         "--seed", "7", "--fp", "0", "--output", "json"],
        cwd=models,
    )
    require(validation, 0, "dive validate-trace")
    if not re.search(r'"result": *"valid"', validation.stdout):
        raise SmokeError(f"the counterexample did not validate\n{validation.stdout}")

    checked = bare([tlc, "-config", "CounterViolation.cfg", "Counter.tla"], cwd=models)
    output = (checked.stdout or "") + (checked.stderr or "")
    if checked.returncode != VIOLATION_EXIT or "Invariant StrictBound is violated" not in output:
        raise SmokeError(f"tlc exited {checked.returncode} without reporting the violated invariant\n{output}")

    for script, extra in (("scripts/symbolic/installed-smoke.py", []), ("scripts/bare-use-smoke.py", ["--archive"])):
        completed = stream([sys.executable, "-I", str(root / script), dive, *extra], cwd=models)
        if completed.returncode != 0:
            raise SmokeError(f"{script} exited {completed.returncode}")


def smoke(
    archive: Path,
    work: Path,
    *,
    minimum: str,
    host: Run = run_host,
    bare: Run = run_bare,
    stream: Run = run_stream,
    root: Path = ROOT,
) -> str:
    """Run every check; return the archive name."""
    name = archive_name(archive)
    verify_checksum(archive)
    package = unpack(archive, name, work)
    missing = missing_files(package)
    if missing:
        raise SmokeError(f"the archive lacks {missing[0]}")
    if name.endswith("-apple-darwin"):
        check_darwin(package, minimum, host)
    check_models(package, work / "models", bare=bare, host=host, stream=stream, root=root)
    return name


def parse(argv: Sequence[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("archive", type=Path, help="dive-TAG-TARGET.tar.gz, with its .sha256 beside it")
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse(sys.argv[1:] if argv is None else argv)
    # The helper smokes write straight to our stdout; keep our lines in order.
    sys.stdout.reconfigure(line_buffering=True)
    minimum = os.environ.get("MACOSX_DEPLOYMENT_TARGET") or "11.0"
    with tempfile.TemporaryDirectory() as work:
        try:
            name = smoke(args.archive.resolve(), Path(work), minimum=minimum)
        except (SmokeError, OSError, tarfile.TarError) as error:
            print(f"smoke: {error}", file=sys.stderr)
            return 1
    print(f"smoke: {name} passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
