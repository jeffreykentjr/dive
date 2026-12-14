#!/usr/bin/env python3
"""Package already-built `dive` and `tlc` binaries into a release archive.

Never rebuilds anything and never archives a build tree. The archive
`OUTPUT_DIR/dive-TAG-TARGET.tar.gz` holds one top-level directory with the
stripped binaries, the README, the licences of dive and of every bundled
library, and `share/dive/tla/FramedFunctions.tla`. Next to it goes
`dive-TAG-TARGET.tar.gz.sha256`, in the `sha256sum` format that
`sha256sum --check` and `shasum -a 256 -c` read.

On macOS the binaries are stripped with `strip -x` and then re-signed ad hoc,
because stripping rewrites them and Apple silicon runs no unsigned code. On
Linux they are stripped with `strip --strip-unneeded`.

    scripts/package-release.py target/$TARGET/release v0.3.0 $TARGET dist

Exits 0 when the archive is written, 1 when the release source lacks a
bundled-library notice or a tool fails, and 2 on a usage error.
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
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# A new target also goes in release.yml's matrix, in ARCHIVE_TARGETS of
# scripts/check-release-docs.py and in docs/user/install.md.
TARGETS = (
    "x86_64-unknown-linux-gnu",
    "aarch64-unknown-linux-gnu",
    "aarch64-apple-darwin",
)

TAG = re.compile(r"v[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?")

# Release-source files that must exist before anything is staged.
NOTICES = (
    "crates/dive-sema/bundled/README.md",
    "crates/dive-sema/bundled/community-modules/LICENSE",
    "crates/dive-sema/bundled/tlaps/LICENSE",
)

# (source relative to the repository, destination inside the package, mode)
DOCUMENTS = (
    ("crates/dive-sema/bundled/dive/FramedFunctions.tla", "share/dive/tla/FramedFunctions.tla", 0o644),
    ("LICENSE", "LICENSE", 0o644),
    ("README.md", "README.md", 0o644),
    ("crates/dive-sema/stdlib/LICENSE", "licenses/stdlib/LICENSE", 0o644),
    ("crates/dive-pluscal/src/translate/pcal/LICENSE", "licenses/pluscal/LICENSE", 0o644),
    ("crates/dive-sema/bundled/README.md", "licenses/README.md", 0o644),
    ("crates/dive-sema/bundled/community-modules/LICENSE", "licenses/community-modules/LICENSE", 0o644),
    ("crates/dive-sema/bundled/tlaps/LICENSE", "licenses/tlaps/LICENSE", 0o644),
)

BINARIES = ("dive", "tlc")

Runner = Callable[[Sequence[str]], None]


class PackageError(Exception):
    """A failure the caller reports and exits 1 on."""


def run_tool(command: Sequence[str]) -> None:
    """Run an external tool, raising PackageError when it fails."""
    try:
        subprocess.run(command, check=True)
    except (OSError, subprocess.CalledProcessError) as error:
        raise PackageError(f"{command[0]} failed: {error}") from error


def archive_name(tag: str, target: str) -> str:
    """The archive's base name, which is also its top-level directory."""
    return f"dive-{tag}-{target}"


def check_arguments(tag: str, target: str) -> str | None:
    """Return a usage error for the tag or target, or None when both are valid."""
    if not TAG.fullmatch(tag):
        return f"invalid release tag: {tag} (expected vX.Y.Z or vX.Y.Z-suffix)"
    if target not in TARGETS:
        return f"unsupported release target: {target}"
    return None


def stage(binary_dir: Path, target: str, package: Path, root: Path, run: Runner) -> None:
    """Fill `package` with the stripped binaries and documents."""
    for directory in ("licenses/stdlib", "licenses/pluscal", "licenses/community-modules", "licenses/tlaps", "share/dive/tla"):
        (package / directory).mkdir(parents=True, exist_ok=True)
    for binary in BINARIES:
        source = binary_dir / binary
        if not source.is_file():
            raise PackageError(f"missing binary: {source}")
        shutil.copyfile(source, package / binary)
        (package / binary).chmod(0o755)
    stripped = [str(package / binary) for binary in BINARIES]
    if target.endswith("-apple-darwin"):
        run(["strip", "-x", *stripped])
        run(["codesign", "--force", "--sign", "-", *stripped])
    else:
        run(["strip", "--strip-unneeded", *stripped])
    for source, destination, mode in DOCUMENTS:
        shutil.copyfile(root / source, package / destination)
        (package / destination).chmod(mode)


def normalize(member: tarfile.TarInfo) -> tarfile.TarInfo:
    """Leave the build host's user and group out of the archive."""
    member.uid = member.gid = 0
    member.uname = member.gname = ""
    return member


def write_checksum(archive: Path) -> Path:
    """Write ARCHIVE.sha256 in the `sha256sum` format and return its path."""
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    checksum = archive.with_name(archive.name + ".sha256")
    checksum.write_text(f"{digest}  {archive.name}\n", encoding="utf-8")
    return checksum


def package_release(
    binary_dir: Path,
    tag: str,
    target: str,
    output_dir: Path,
    *,
    root: Path = ROOT,
    run: Runner = run_tool,
) -> Path:
    """Write the archive and its checksum; return the archive's path."""
    missing = [notice for notice in NOTICES if not (root / notice).is_file()]
    if missing:
        raise PackageError(
            f"missing release notice: {missing[0]}; bundled libraries must be present in the release source"
        )
    name = archive_name(tag, target)
    output_dir.mkdir(parents=True, exist_ok=True)
    archive = output_dir / f"{name}.tar.gz"
    with tempfile.TemporaryDirectory() as scratch:
        package = Path(scratch) / name
        stage(binary_dir, target, package, root, run)
        with tarfile.open(archive, "w:gz") as tar:
            tar.add(package, arcname=name, filter=normalize)
    write_checksum(archive)
    return archive


def parse(argv: Sequence[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("binary_dir", type=Path, help="directory holding the built dive and tlc")
    parser.add_argument("tag", help="release tag, such as v0.3.0")
    parser.add_argument("target", help="target triple: " + ", ".join(TARGETS))
    parser.add_argument("output_dir", type=Path, help="directory the archive and checksum are written to")
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse(sys.argv[1:] if argv is None else argv)
    usage = check_arguments(args.tag, args.target)
    if usage:
        print(usage, file=sys.stderr)
        return 2
    try:
        archive = package_release(args.binary_dir.resolve(), args.tag, args.target, args.output_dir.resolve())
    except (PackageError, OSError) as error:
        print(f"package-release: {error}", file=sys.stderr)
        return 1
    print(archive)
    return 0


if __name__ == "__main__":
    os.umask(0o022)
    sys.exit(main())
