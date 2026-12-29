#!/usr/bin/env python3
"""Pack the PlusCal test fixtures into one bundle per fixture directory.

Usage:
  python3 -I scripts/pluscal_fixture_bundles.py pack [FIXTURES]
  python3 -I scripts/pluscal_fixture_bundles.py unpack [FIXTURES] --into DIRECTORY
  python3 -I scripts/pluscal_fixture_bundles.py check [FIXTURES] --rev REV

`pack` moves the .tla, .ast, .json and .pcal files of FIXTURES/NAME/ into
FIXTURES/NAME.bundle. It adds them to a bundle that exists and replaces the
files of the same path. A directory with one such file and no bundle stays as it
is. `unpack` writes every fixture out as a file. `check` compares the fixtures,
packed or not, with those of a commit: the same paths and the same bytes.

A bundle is text. After one line about the format, each file is a line
`=== BYTES PATH`, the bytes of the file unchanged, and a newline. The files are
sorted by path. crates/dive-pluscal/tests/support/bundle.rs reads them.
Standard library only. Tests: scripts/test-pluscal-fixture-bundles.py.
"""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "crates/dive-pluscal/tests/fixtures"
TITLE = b"PlusCal test fixtures, packed by scripts/pluscal_fixture_bundles.py\n"
MARK = b"=== "
SUFFIX = ".bundle"
PACKED = frozenset({".tla", ".ast", ".json", ".pcal"})
# scripts/check-repo-budget.py allows no larger file.
MAX_BYTES = 1_000_000


def encode(files: dict[str, bytes]) -> bytes:
    """Returns the bundle that holds `files`, by path."""
    parts = [TITLE]
    for path, data in sorted(files.items()):
        if "\n" in path:
            raise ValueError(f"newline in the path {path!r}")
        data.decode()  # The reader takes text only.
        parts += [MARK, f"{len(data)} {path}\n".encode(), data, b"\n"]
    return b"".join(parts)


def decode(bundle: bytes) -> dict[str, bytes]:
    """Returns the files of `bundle`, by path; the inverse of [`encode`]."""
    if not bundle.startswith(TITLE):
        raise ValueError("not a fixture bundle")
    files: dict[str, bytes] = {}
    at = len(TITLE)
    while at < len(bundle):
        end = bundle.find(b"\n", at)
        if end < 0 or not bundle.startswith(MARK, at):
            raise ValueError(f"no file header at byte {at}")
        size, path = bundle[at + len(MARK) : end].decode().split(" ", 1)
        start, at = end + 1, end + 1 + int(size)
        if bundle[at : at + 1] != b"\n":
            raise ValueError(f"wrong length of {path}")
        if path in files:
            raise ValueError(f"{path} occurs twice")
        files[path] = bundle[start:at]
        at += 1
    return files


def expand(files: dict[str, bytes]) -> dict[str, bytes]:
    """Replaces each bundle in `files` by the files it holds."""
    found: dict[str, bytes] = {}
    for path, data in files.items():
        inside = {path: data}
        if path.endswith(SUFFIX):
            folder = path.removesuffix(SUFFIX)
            inside = {f"{folder}/{name}": held for name, held in decode(data).items()}
        for name, held in inside.items():
            if name in found:
                raise ValueError(f"{name} is both a file and in a bundle")
            found[name] = held
    return found


def on_disk(root: Path) -> dict[str, bytes]:
    """Returns the files under `root`, bundles unexpanded."""
    return {
        path.relative_to(root).as_posix(): path.read_bytes()
        for path in sorted(root.rglob("*"))
        if path.is_file()
    }


def at_revision(root: Path, revision: str) -> dict[str, bytes]:
    """Returns the files under `root` in the commit `revision`."""

    def git(*args: str, stdin: bytes | None = None) -> bytes:
        command = ["git", "-C", str(root), *args]
        return subprocess.run(command, input=stdin, capture_output=True, check=True).stdout

    paths, objects = [], []
    for line in git("ls-tree", "-r", "-z", revision, ".").split(b"\0"):
        if line:
            meta, path = line.split(b"\t", 1)
            paths.append(path.decode())
            objects.append(meta.split()[2])
    contents = git("cat-file", "--batch", stdin=b"".join(o + b"\n" for o in objects))
    files, at = {}, 0
    for path in paths:
        end = contents.index(b"\n", at)
        size = int(contents[at:end].split()[2])
        files[path] = contents[end + 1 : end + 1 + size]
        at = end + size + 2
    return files


def pack(root: Path) -> int:
    """Packs each directory of `root`; returns the number of files moved."""
    moved = 0
    for folder in sorted(path for path in root.iterdir() if path.is_dir()):
        loose = [p for p in sorted(folder.rglob("*")) if p.is_file() and p.suffix in PACKED]
        bundle = folder.with_name(folder.name + SUFFIX)
        if not loose or (len(loose) == 1 and not bundle.exists()):
            continue
        files = decode(bundle.read_bytes()) if bundle.exists() else {}
        files |= {path.relative_to(folder).as_posix(): path.read_bytes() for path in loose}
        data = encode(files)
        if len(data) > MAX_BYTES:
            raise ValueError(f"{bundle} would have {len(data)} bytes, over {MAX_BYTES}")
        bundle.write_bytes(data)
        for path in loose:
            path.unlink()
        for path in sorted(folder.rglob("*"), reverse=True):
            if path.is_dir() and not any(path.iterdir()):
                path.rmdir()
        if not any(folder.iterdir()):
            folder.rmdir()
        moved += len(loose)
    return moved


def unpack(root: Path, into: Path) -> int:
    """Writes every fixture of `root` as a file under `into`."""
    files = expand(on_disk(root))
    for path, data in files.items():
        target = into / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    return len(files)


def differences(before: dict[str, bytes], after: dict[str, bytes]) -> list[str]:
    """Names each path that is missing, extra or changed in `after`."""
    return (
        [f"missing {path}" for path in sorted(before.keys() - after.keys())]
        + [f"extra {path}" for path in sorted(after.keys() - before.keys())]
        + [f"changed {p}" for p in sorted(before.keys() & after.keys()) if before[p] != after[p]]
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("pack", "unpack", "check"):
        command = commands.add_parser(name)
        command.add_argument("fixtures", nargs="?", type=Path, default=FIXTURES)
        if name == "unpack":
            command.add_argument("--into", type=Path, required=True)
        if name == "check":
            command.add_argument("--rev", required=True)
    args = parser.parse_args(argv)
    if args.command == "pack":
        print(f"packed {pack(args.fixtures)} files")
        return 0
    if args.command == "unpack":
        print(f"unpacked {unpack(args.fixtures, args.into)} files")
        return 0
    before = expand(at_revision(args.fixtures, args.rev))
    found = differences(before, expand(on_disk(args.fixtures)))
    print("\n".join([*found, f"{len(before)} files at {args.rev}, {len(found)} differences"]))
    return 1 if found or not before else 0


if __name__ == "__main__":
    sys.exit(main())
