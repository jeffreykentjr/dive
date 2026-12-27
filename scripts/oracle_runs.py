#!/usr/bin/env python3
"""Pack the recorded output of oracle runs into a few JSON files, and unpack it.

A captured run is up to four files in one directory: ``<run>.stdout``,
``<run>.stderr``, ``<run>.exit`` and ``<run>.command``. ``pack DIR`` moves them
into ``DIR/runs.json``, or into ``DIR/runs-<group>.json`` with ``--group``:

    {"<run>": {"stdout": ["line 1\\n", "line 2\\n"], "stderr": [], "exit": ["0\\n"]}}

A stream is the list of its lines, each with its own newline, so joining the
list gives the recorded bytes. An empty file is ``[]``; an absent file has no
key. A run with a stream that is not UTF-8 stays unpacked, as do all other
files (``.trace.json``). ``pack`` replaces the packed runs it finds loose files
for and keeps the rest, in the groups the directory already has unless
``--group`` names others. It refuses to write a file over the repository's
1,000,000-byte limit.

Rust tests read either layout through ``crates/dive-api/tests/support/tlc_runs.rs``.

    python3 -I scripts/oracle_runs.py pack DIR [--group PREFIX ...]
    python3 -I scripts/oracle_runs.py unpack DIR --out NEW_DIR

Standard library only. Tests: python3 -I scripts/test-oracle-runs.py
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

STREAMS = ("stdout", "stderr", "exit", "command")
MAX_FILE_BYTES = 1_000_000

Run = dict[str, str]
Runs = dict[str, Run]


def split_lines(text: str) -> list[str]:
    """The lines of TEXT with their newlines; joining them gives TEXT."""
    parts = text.split("\n")
    lines = [part + "\n" for part in parts[:-1]]
    return lines + [parts[-1]] if parts[-1] else lines


def packed_files(directory: Path) -> list[Path]:
    """The packed files of DIRECTORY."""
    return sorted({*directory.glob("runs.json"), *directory.glob("runs-*.json")})


def load(directory: Path) -> Runs:
    """Every packed run of DIRECTORY. A run packed twice is an error."""
    runs: Runs = {}
    for file in packed_files(directory):
        for name, streams in json.loads(file.read_bytes()).items():
            if name in runs:
                raise ValueError(f"{directory}: run {name} is packed twice")
            unknown = set(streams) - set(STREAMS)
            if unknown:
                raise ValueError(f"{file}: run {name} has unknown streams {sorted(unknown)}")
            runs[name] = {stream: "".join(lines) for stream, lines in streams.items()}
    return runs


def group_file(name: str, groups: list[str]) -> str:
    """The packed file for run NAME: its longest matching group, or ``runs.json``."""
    matches = [group for group in groups if name.startswith(group)]
    return f"runs-{max(matches, key=len)}.json" if matches else "runs.json"


def write(directory: Path, runs: Runs, groups: list[str] | None = None) -> list[Path]:
    """Make RUNS the packed runs of DIRECTORY, and return the files written."""
    files: dict[str, dict[str, dict[str, list[str]]]] = {}
    for name in sorted(runs):
        files.setdefault(group_file(name, groups or []), {})[name] = {
            stream: split_lines(runs[name][stream]) for stream in STREAMS if stream in runs[name]
        }
    contents = {
        directory / file: (json.dumps(packed, indent=1, ensure_ascii=False) + "\n").encode()
        for file, packed in files.items()
    }
    for file, data in contents.items():
        if len(data) > MAX_FILE_BYTES:
            raise ValueError(f"{file}: {len(data)} bytes exceeds {MAX_FILE_BYTES}; split it with --group")
    for stale in set(packed_files(directory)) - set(contents):
        stale.unlink()
    for file, data in contents.items():
        file.write_bytes(data)
    return sorted(contents)


def loose_runs(directory: Path) -> tuple[Runs, list[str]]:
    """The unpacked runs of DIRECTORY, and the names of those that are not UTF-8."""
    raw: dict[str, dict[str, bytes]] = {}
    for file in sorted(directory.iterdir()):
        name, dot, stream = file.name.rpartition(".")
        if dot and stream in STREAMS and file.is_file():
            raw.setdefault(name, {})[stream] = file.read_bytes()
    runs: Runs = {}
    binary = []
    for name, streams in raw.items():
        try:
            runs[name] = {stream: data.decode("utf-8") for stream, data in streams.items()}
        except UnicodeDecodeError:
            binary.append(name)
    return runs, binary


def pack(directory: Path, groups: list[str]) -> str:
    """Move the loose runs of DIRECTORY into its packed files."""
    loose, binary = loose_runs(directory)
    merged = {**load(directory), **loose}
    if not merged:
        raise ValueError(f"{directory}: no recorded runs")
    if not groups:
        groups = [file.stem.removeprefix("runs-") for file in packed_files(directory) if file.name != "runs.json"]
    written = write(directory, merged, groups)
    if load(directory) != merged:
        raise ValueError(f"{directory}: the packed files do not read back as written")
    for name, streams in loose.items():
        for stream in streams:
            (directory / f"{name}.{stream}").unlink()
    kept = f"; left unpacked (not UTF-8): {', '.join(binary)}" if binary else ""
    return f"packed {len(loose)} runs into {', '.join(file.name for file in written)}{kept}"


def unpack(directory: Path, out: Path) -> str:
    """Write the packed runs of DIRECTORY as loose files into the new directory OUT."""
    runs = load(directory)
    if not runs:
        raise ValueError(f"{directory}: no packed runs")
    out.mkdir(parents=True)
    for name, streams in runs.items():
        for stream, text in streams.items():
            (out / f"{name}.{stream}").write_bytes(text.encode("utf-8"))
    return f"unpacked {len(runs)} runs into {out}"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    packing = commands.add_parser("pack", help="move a capture directory's loose files into packed files")
    packing.add_argument("directory", type=Path)
    packing.add_argument("--group", action="append", default=[], metavar="PREFIX",
                         help="put runs whose name starts with PREFIX in runs-PREFIX.json (repeatable)")
    unpacking = commands.add_parser("unpack", help="write packed runs as loose files")
    unpacking.add_argument("directory", type=Path)
    unpacking.add_argument("--out", type=Path, required=True, help="a directory that does not exist yet")
    args = parser.parse_args(argv)
    try:
        if args.command == "pack":
            print(pack(args.directory, args.group))
        else:
            print(unpack(args.directory, args.out))
    except (OSError, ValueError) as error:
        print(f"oracle_runs: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
