#!/usr/bin/env python3
"""Export and audit the documents of the frozen probe records of tests/probes.rs.

    probe_documents.py documents --out DIR [--exporter PATH] [--examples DIR] [--recomp DIR] [--jobs N]
    probe_documents.py refresh [--slice NAME]... [--exporter PATH] [--examples DIR] [--recomp DIR] [--jobs N]
    probe_documents.py check

The records in crates/dive-symbolic/tests/fixtures/probes/<slice>.json are
frozen digests of the Python engine's probe streams. Each names a corpus
entry of crates/dive-symbolic/tests/fixtures/probe-corpus/ and the SHA-256
of every document the exporter wrote for it. None of the commands runs an
engine.

`documents` materializes every entry a record names and runs the
symbolic_input exporter on each revision, writing DIR/<entry>/revision-N.json.
Then:

    cargo build -p dive-symbolic --example probe
    DIVE_PROBE_DOCUMENTS=DIR cargo test -p dive-symbolic --test probes

`refresh` rewrites only the `documents` digests of the records, from the
documents the exporter writes now; every other field stays as frozen.
tests/probes.rs asks for it when an entry's stream still matches its digests
but its document has changed (documents-only drift), which an exporter change
causes and which is not a behavior change. A stream that changed cannot be
refrozen: that is a behavior change of the Rust engine.

`check` fails when a record names an entry the corpus does not have or lacks
a document digest for some revision of its entry.

A corpus file names its sources as `repo:PATH`, `examples:PATH` (the pinned
Examples corpus) or `recomp:PATH` (scripts/symbolic/fetch-recomp-inputs.py),
optionally with `replace` edits, or gives the text inline.
Tests: scripts/symbolic/test_probe_documents.py.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
FIXTURES = REPO / "crates/dive-symbolic/tests/fixtures"
# The evidence policy's limit on one committed item.
LIMIT = 100 * 1024


class Refused(Exception):
    """The documents could not be written or the records are stale."""


def release_dir() -> Path:
    """Cargo's release directory: `$CARGO_TARGET_DIR/release` when it is set, as cargo builds there."""
    target = os.environ.get("CARGO_TARGET_DIR")
    return (Path(target).resolve() if target else REPO / "target") / "release"


def load_corpus(folder: Path = FIXTURES / "probe-corpus") -> dict:
    """Every corpus entry by id."""
    entries = {}
    for path in sorted(folder.glob("*.toml")):
        for entry in tomllib.loads(path.read_text()).get("entry", []):
            if entry["id"] in entries:
                raise Refused(f"{path.name}: duplicate corpus entry {entry['id']}")
            entries[entry["id"]] = entry
    return entries


def frozen_files(folder: Path = FIXTURES / "probes") -> list[Path]:
    """The digest files; vectors.json holds the digest's test vectors, not records."""
    return sorted(path for path in folder.glob("*.json") if path.name != "vectors.json")


def named_entries(paths: list[Path]) -> list[str]:
    return sorted({record["entry"] for path in paths for record in json.loads(path.read_text())["entries"]})


def examples_root() -> Path | None:
    pins = tomllib.loads((REPO / "conformance/corpora.toml").read_text())["corpus"]
    commit = next(item["commit"] for item in pins if item["id"] == "examples")
    cache = Path(os.environ.get("DIVE_CACHE_DIR", Path.home() / ".cache/dive"))
    folder = cache / "git/examples" / commit / "specifications"
    return folder if folder.is_dir() else None


def recomp_root() -> Path | None:
    fetched = subprocess.run([sys.executable, "-I", HERE / "fetch-recomp-inputs.py"], capture_output=True, text=True)
    return Path(fetched.stdout.strip()) if fetched.returncode == 0 else None


def roots_of(args: argparse.Namespace) -> dict:
    return dict(repo=REPO, examples=args.examples or examples_root(), recomp=args.recomp or recomp_root())


def materialize(entry: dict, folder: Path, roots: dict) -> None:
    """Write the entry's files into `folder`."""
    for name, source in entry.get("files", {}).items():
        target = folder / name
        target.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(source, dict) and "text" in source:
            text = source["text"]
        else:
            origin = source if isinstance(source, str) else source["from"]
            scheme, _, relative = origin.partition(":")
            if scheme not in roots:
                raise Refused(f"{entry['id']}: unknown file root {scheme!r}")
            if roots[scheme] is None:
                raise Refused(f"{entry['id']}: the {scheme} corpus is not available")
            text = (Path(roots[scheme]) / relative).read_text()
            for old, new in ([] if isinstance(source, str) else source.get("replace", [])):
                if text.count(old) != 1:
                    raise Refused(f"{entry['id']}: {name}: expected one occurrence of {old!r}")
                text = text.replace(old, new)
        target.write_text(text)


def export(entry: dict, folder: Path, roots: dict, exporter: str) -> list[Path]:
    """Materialize an entry in `folder` and export its revisions; the documents in revision order."""
    folder.mkdir(parents=True, exist_ok=True)
    materialize(entry, folder, roots)
    documents = []
    for number, (module, config) in enumerate(entry["revisions"]):
        exported = subprocess.run([exporter, module, config], cwd=folder, capture_output=True, text=True)
        if exported.returncode:
            raise Refused(f"{entry['id']}: the exporter refused {module} {config}: {exported.stderr.strip()}")
        document = folder / f"revision-{number}.json"
        document.write_text(exported.stdout)
        documents.append(document)
    return documents


def entries_of(names: list[str], corpus: dict) -> list[dict]:
    missing = [name for name in names if name not in corpus]
    if missing:
        raise Refused(f"the digest files name entries the corpus does not have: {', '.join(missing)}")
    return [corpus[name] for name in names]


def command_documents(args: argparse.Namespace) -> int:
    names = named_entries(frozen_files())
    entries = entries_of(names, load_corpus())
    out = args.out.resolve()
    roots = roots_of(args)
    with ThreadPoolExecutor(args.jobs) as pool:
        for job in [pool.submit(export, entry, out / entry["id"], roots, args.exporter) for entry in entries]:
            job.result()
    print(f"{len(names)} entries exported to {out}")
    return 0


def refresh_records(records: list[dict], digests: dict) -> tuple[list[dict], int]:
    """`records` with each `documents` replaced by `digests[entry]`; the number of records that moved."""
    moved = 0
    fresh = []
    for record in records:
        now = digests[record["entry"]]
        if len(now) != len(record["documents"]):
            raise Refused(f"{record['entry']}: {len(now)} documents for {len(record['documents'])} revisions")
        moved += now != record["documents"]
        fresh.append({**record, "documents": now})
    return fresh, moved


def render(header: dict, records: list[dict]) -> str:
    """Compact JSON, one record per line, as the files were frozen, so a refresh diffs by entry."""
    lines = [json.dumps(header, separators=(",", ":"))[:-1] + ',"entries":[']
    lines += [json.dumps(record, separators=(",", ":"), sort_keys=True) + ("," if n < len(records) - 1 else "")
              for n, record in enumerate(records)]
    text = "\n".join(lines) + "\n]}\n"
    if len(text.encode()) > LIMIT:
        raise Refused(f"{header.get('slice')}: {len(text.encode())} bytes; the evidence policy allows {LIMIT}")
    return text


def command_refresh(args: argparse.Namespace) -> int:
    paths = frozen_files()
    if args.slice:
        missing = [name for name in args.slice if not (FIXTURES / f"probes/{name}.json").is_file()]
        if missing:
            raise Refused(f"no digest file for {', '.join(missing)}")
        paths = [FIXTURES / f"probes/{name}.json" for name in args.slice]
    entries = entries_of(named_entries(paths), load_corpus())
    roots = roots_of(args)

    def digests(entry: dict, folder: Path) -> list[str]:
        return [hashlib.sha256(path.read_bytes()).hexdigest() for path in export(entry, folder, roots, args.exporter)]

    with tempfile.TemporaryDirectory(prefix="dive-probe-documents-") as work, ThreadPoolExecutor(args.jobs) as pool:
        jobs = {entry["id"]: pool.submit(digests, entry, Path(work) / entry["id"]) for entry in entries}
        now = {name: job.result() for name, job in jobs.items()}
    for path in paths:
        header = json.loads(path.read_text())
        records = header.pop("entries")
        fresh, moved = refresh_records(records, now)
        if not moved:
            print(f"{path.name}: documents current on all {len(records)} entries")
            continue
        path.write_text(render(header, fresh))
        print(f"{path.name}: documents refreshed on {moved} of {len(records)} entries")
    return 0


def stale_records(corpus: dict, files: list[tuple[str, list[dict]]]) -> list[str]:
    """What `check` reports: records of no corpus entry, or without a digest for every revision."""
    problems = []
    for slice_, records in files:
        for record in records:
            name = record["entry"]
            if name not in corpus:
                problems.append(f"{slice_}.json: {name} is not a corpus entry")
            elif len(record.get("documents", [])) != len(corpus[name]["revisions"]) or None in record["documents"]:
                problems.append(f"{slice_}.json: {name} lacks a document digest for some revision")
    return problems


def command_check(_args: argparse.Namespace) -> int:
    files = [(path.stem, json.loads(path.read_text())["entries"]) for path in frozen_files()]
    problems = stale_records(load_corpus(), files)
    for problem in problems:
        print(problem)
    if problems:
        print(f"probe_documents: {len(problems)} stale frozen records", file=sys.stderr)
        return 1
    print(f"probe_documents: all {sum(len(records) for _, records in files)} frozen records match the corpus")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    documents = commands.add_parser("documents", help="export the documents tests/probes.rs runs on")
    documents.add_argument("--out", required=True, type=Path)
    documents.set_defaults(function=command_documents)
    refresh = commands.add_parser("refresh", help="rewrite only the documents digests of the frozen records")
    refresh.add_argument("--slice", action="append", help="a digest file to refresh (repeatable; default: all)")
    refresh.set_defaults(function=command_refresh)
    for sub in (documents, refresh):
        sub.add_argument("--exporter", default=str(release_dir() / "examples/symbolic_input"))
        sub.add_argument("--examples", type=Path, help="specifications directory of the pinned Examples corpus")
        sub.add_argument("--recomp", type=Path, help="directory printed by fetch-recomp-inputs.py")
        sub.add_argument("--jobs", type=int, default=4)
    commands.add_parser("check", help="find records the corpus has outgrown").set_defaults(function=command_check)
    args = parser.parse_args(argv)
    try:
        return args.function(args)
    except Refused as error:
        print(f"probe_documents: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
