#!/usr/bin/env python3
"""Frozen digests of probe streams, so drift is found without the Python engine.

    digest.py write --slice NAME [--probe PATH] [--exporter PATH] [--examples DIR] [--recomp DIR]
    digest.py vectors
    digest.py documents --out DIR [--exporter PATH] [--examples DIR] [--recomp DIR]
    digest.py refresh [--slice NAME]... [--exporter PATH] [--examples DIR] [--recomp DIR]
    digest.py check

`write` freezes what slice NAME made the Rust engine reproduce. For every
corpus entry that a port gate of gates/NAME.toml names, it runs the Python
probe and the Rust probe, cuts the oracle's stream at that slice's own gate
position, checks that the Rust stream has the same digests up to there and
writes crates/dive-symbolic/tests/fixtures/probes/NAME.json. An entry is
frozen once, by the slice whose gate takes it furthest; a slice none of whose
entries goes furthest there has no file. A slice runs it when it merges; the
file is generated, never edited.

`vectors` writes fixtures/probes/vectors.json: synthetic streams and their
digests, which tests/probes.rs recomputes so the two implementations of the
digest cannot drift apart.

`documents` exports the revisions of every entry the digest files name into
DIR/<entry>/revision-N.json without running any engine. tests/probes.rs runs
the Rust probe on them when DIVE_PROBE_DOCUMENTS=DIR is set:

    scripts/symbolic/differential/digest.py documents --out target/probe-documents
    cargo build -p dive-symbolic --example probe
    DIVE_PROBE_DOCUMENTS=$PWD/target/probe-documents cargo test -p dive-symbolic --test probes

`check` runs no engine. It fails when a record names an entry its slice's
gates no longer name, was frozen at a gate text the gates no longer have,
or lacks a document digest, and when an entry some gate names has no record
at all, so a gate added without `write` cannot pass unnoticed.

`refresh` rewrites only the `documents` digests of the frozen records, from
the documents the exporter writes now, without running an engine; every
other field stays as frozen. tests/probes.rs asks for it when an entry's
stream still matches its digests but its document has changed since
freezing (documents-only drift), which an exporter change causes and which
is not a behavior change. A slice whose stream changed is refrozen with
`write` instead.

Digest
  The stream is cut into groups: maximal runs of consecutive events with the
  same stage, kind, revision, attempt and trial; each control event and `end`
  is a group of its own. The rolling state starts empty and takes, for each
  event, sha256(state || canonical event). A group is recorded as
  [stage, kind, revision, attempt, trial, events, hash], where hash is the
  first 16 hex digits of the state after its last event, and an eighth
  element "accidental" when the oracle words a refusal or retry of the group
  by accident (README.md, "Control events"): the comparison then drops their
  `reason` and `class` on both sides, as compare.py does.

  The canonical event is the event without `seq`, `note` and the `drop`
  fields of the file (`stage.field.key`, key a glob), serialized as
  json.dumps(sort_keys=True, separators=(",", ":"), ensure_ascii=True). The
  drop list is volatile.toml's [probe] list plus the fields that describe the
  exported document rather than the engine (`input.sha256`, `input.bytes` and
  the row digests of volatile.toml's [row] paths), so an exporter change does
  not move a frozen digest; the documents' digests are recorded beside the
  request and named when a group differs. A record whose entry a `[[mask]]`
  of normalize/*.toml names also carries `drop`: the masked keys in the same
  `stage.field.key` form, left out of that entry's events only.
"""

import argparse
import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import tomllib

import compare
from compare import HERE, REPO, Harness

FIXTURES = REPO / "crates/dive-symbolic/tests/fixtures/probes"
FORMAT = "dive-probe-digests-v1"
VECTORS_FORMAT = "dive-probe-digest-vectors-v1"
CONTROL = ("retry", "grow", "refusal", "unported")
SEGMENT = ("kind", "revision", "attempt", "trial")
LIMIT = 100 * 1024


def drop_list():
    """The `stage.field.key` patterns a digest leaves out."""
    table = tomllib.loads((HERE / "volatile.toml").read_text())
    document = ["input.sha256", "input.bytes"]
    document += [f"{stage}.row.{key}" for stage in ("result", "refusal") for key in table["row"]["paths"]]
    return [*table["probe"]["drop"], *(item for item in document if item not in table["probe"]["drop"])]


def scrub(event, drop, accidental):
    """The canonical event: compare.scrub with the file's drop list, and an accidental text left out."""
    patterns = [(stage, names, pattern) for stage, *names, pattern in (item.split(".") for item in drop)]
    event = compare.scrub(event, patterns)
    if accidental and event["stage"] in ("refusal", "retry"):
        event.pop("reason", None)
        event.pop("class", None)
    return event


def canonical(event, drop, accidental):
    return json.dumps(scrub(event, drop, accidental), sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True).encode()


def boundaries(events):
    """The groups of a stream as (first, last + 1) positions."""
    spans, start = [], 0
    for position in range(1, len(events) + 1):
        here = events[position - 1]
        if position == len(events) or here["stage"] in (*CONTROL, "end") \
                or events[position]["stage"] in (*CONTROL, "end") \
                or any(here.get(key) != events[position].get(key) for key in ("stage", *SEGMENT)):
            spans.append((start, position))
            start = position
    return spans


def digests(events, drop, flags=None):
    """The group records of a stream. `flags[i]` says whether group i drops accidental texts;
    by default the stream is the oracle's and decides it from its own events."""
    state, records = b"", []
    for number, (start, stop) in enumerate(boundaries(events)):
        group = events[start:stop]
        accidental = flags[number] if flags is not None and number < len(flags) else (
            flags is None and any(event.get("class") == "accidental" for event in group))
        for event in group:
            state = hashlib.sha256(state + canonical(event, drop, accidental)).digest()
        first = group[0]
        record = [first["stage"], *(first.get(key) for key in SEGMENT), len(group), state.hex()[:16]]
        records.append(record + (["accidental"] if accidental else []))
    return records


def label(record):
    stage, kind, revision, attempt, trial, count = record[:6]
    return f"{stage} ({kind}, revision {revision}, attempt {attempt}, trial {trial}, {count} events)"


def cut_at_unported(events):
    for position, event in enumerate(events):
        if event["stage"] == "unported":
            return events[:position]
    return events


def frozen_groups(oracle, port, position, drop):
    """The digests of the oracle's first `position` events, which the port must reproduce.

    Both streams are cut at `position`, so a gate inside a group (`index`, `events`) freezes the part of the
    group it covers, and tests/probes.rs cuts the Rust stream at the same count.
    """
    if not 0 < position <= len(oracle):
        raise Harness(f"position {position} is outside the oracle's {len(oracle)} events")
    frozen = digests(oracle[:position], drop)
    if sum(record[5] for record in frozen) != position:
        raise Harness(f"the frozen groups hold {sum(record[5] for record in frozen)} events, not {position}")
    flags = [len(record) > 7 for record in frozen]
    reproduced = digests(cut_at_unported(port)[:position], drop, flags)
    for record, theirs in zip(frozen, reproduced + [None] * len(frozen)):
        if theirs is None or theirs[:7] != record[:7]:
            raise Harness(f"the Rust probe does not reproduce {label(record)}: "
                          f"{theirs and label(theirs)} {theirs and theirs[6]} against {record[6]}")
    return frozen


def cases(ranks):
    """Self-test cases, run by compare.py selftest: a gate inside a group freezes the part it covers."""
    envelope = dict(entry="cases", kind="source", revision=0, attempt=0, trial=0)
    oracle = [dict(seq=0, stage="input", **envelope, sha256="00", bytes=1, options={}),
              *(dict(seq=1 + n, stage="assume", index=n, **envelope, name=f"A{n}", value={"bdd": "T"})
                for n in range(3)),
              dict(seq=4, stage="spec", **envelope, name=None),
              dict(seq=5, stage="end", **envelope, exit=0)]
    drop = drop_list()
    position = compare.gate_position(dict(through="assume", index=0, slice="cases"), oracle, ranks)

    def stops(events, count):
        return [*events[:count], dict(seq=count, stage="unported", at=compare.located(events[count]), **envelope),
                dict(seq=count + 1, stage="end", exit=2, **envelope)]

    def holds(port, at=position):
        try:
            return frozen_groups(oracle, port, at, drop)
        except Harness:
            return None

    frozen = holds(stops(oracle, position))
    yield "digest: a gate through assume[0] freezes that event of the assume group", (
        position == 2 and frozen is not None and [record[:6] for record in frozen] == [
            ["input", "source", 0, 0, 0, 1], ["assume", "source", 0, 0, 0, 1]])
    yield "digest: a port past the gate still reproduces it", holds(oracle) == frozen
    changed = [*oracle[:2], {**oracle[2], "value": {"bdd": "F"}}, *oracle[3:]]
    yield "digest: a difference past the gate inside its group is not frozen", holds(changed) == frozen
    wrong = [oracle[0], {**oracle[1], "value": {"bdd": "F"}}, *oracle[2:]]
    yield "digest: a port that differs in assume[0]", holds(wrong) is None
    yield "digest: a port that stops before assume[0]", holds(stops(oracle, 1)) is None
    yield "digest: an events gate inside a group", [record[5] for record in holds(oracle, 3) or []] == [1, 2]
    yield "digest: a position past the stream", holds(oracle, len(oracle) + 1) is None


# Building entries.


def roots_of(args):
    return dict(repo=REPO, examples=Path(args.examples) if args.examples else compare.examples_root(),
                recomp=Path(args.recomp) if args.recomp else compare.recomp_root())


def export(entry, folder, roots, exporter):
    """Materialize an entry in `folder` and export its revisions; the request as probe.py reads it."""
    folder.mkdir(parents=True, exist_ok=True)
    compare.materialize(entry, folder, roots)
    revisions = []
    for number, (module, config) in enumerate(entry["revisions"]):
        document = f"revision-{number}.json"
        exported = subprocess.run([exporter, module, config], cwd=folder, capture_output=True, text=True)
        if exported.returncode:
            raise Harness(f"{entry['id']}: the exporter refused {module} {config}: {exported.stderr.strip()}")
        (folder / document).write_text(exported.stdout)
        revisions.append(dict(module=module, config=config, document=document))
    request = dict(entry=entry["id"], kind=entry["kind"], options=entry.get("options", {}), revisions=revisions)
    (folder / "request.json").write_text(json.dumps(request, indent=1) + "\n")
    return request


def stream(command, folder, side):
    words, env = compare.command_of(command)
    done = subprocess.run([*words, "request.json"], cwd=folder, env=env, capture_output=True, text=True)
    if done.returncode:
        raise Harness(f"{folder.name}: {words[-1]} exited {done.returncode}: {done.stderr.strip()[-2000:]}")
    (folder / f"{side}.jsonl").write_text(done.stdout)
    return compare.read_stream(folder / f"{side}.jsonl")


def furthest_here(position, entry, every, oracle, ranks):
    """Whether no port gate of `every` takes the entry past `position` events of the oracle's stream."""
    return position >= compare.port_requirement(entry, every, oracle, ranks)[0]


def freeze(entry, gates, every, ranks, drop, args, roots, work):
    """The record of one entry: the oracle's groups through the slice's own gate, which the port reproduces.

    None when another slice's gate (`every` holds all port gates) takes the entry further: that slice's
    record covers this one's events, so the entry is frozen once, where it goes furthest.
    """
    folder = Path(work) / entry["id"]
    masked = compare.mask_drops(entry["id"], args.masks)
    drop = [*drop, *masked]
    request = export(entry, folder, roots, args.exporter)
    python = f"{shlex.quote(sys.executable)} {shlex.quote(str(HERE / 'probe.py'))}"
    oracle, port = stream(python, folder, "python"), stream(shlex.quote(args.probe), folder, "rust")
    compare.well_formed("oracle", oracle)
    position, gate = compare.port_requirement(entry, gates, oracle, ranks)
    if not furthest_here(position, entry, every, oracle, ranks):
        return None
    try:
        frozen = frozen_groups(oracle, port, position, drop)
    except Harness as error:
        raise Harness(f"{entry['id']}: {compare.gate_text(gate)}: {error}; "
                      f"run compare.py run --entry {entry['id']}") from error
    events = position
    # Every revision's document, read by the oracle or not, as `refresh` and tests/probes.rs digest them.
    documents = [hashlib.sha256((folder / item["document"]).read_bytes()).hexdigest()
                 for item in request["revisions"]]
    rows = [scrub(event, drop, False)["row"] for event in oracle[:events] if event["stage"] == "result"]
    record = dict(entry=entry["id"], kind=entry["kind"], options=request["options"],
                  revisions=[dict(module=item["module"], config=item["config"]) for item in request["revisions"]],
                  documents=documents, gate=compare.gate_text(gate), events=events, groups=frozen)
    if masked:
        record["drop"] = masked
    if rows:
        record["rows"] = rows
    return record


def write_file(path, header, records):
    """Compact JSON, one record per line, so a regenerated file diffs by entry."""
    lines = [json.dumps(header, separators=(",", ":"))[:-1] + ',"entries":[']
    lines += [json.dumps(record, separators=(",", ":"), sort_keys=True) + ("," if n < len(records) - 1 else "")
              for n, record in enumerate(records)]
    text = "\n".join(lines) + "\n]}\n"
    if len(text.encode()) > LIMIT:
        raise Harness(f"{path.name} would be {len(text.encode())} bytes; the evidence policy allows {LIMIT}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return len(text.encode())


def command_write(args):
    ranks, gates, _ = compare.load_gates()
    corpus = compare.load_corpus()
    own = [gate for gate in gates if gate["slice"] == args.slice and gate.get("mode", "port") == "port"]
    if not own:
        raise Harness(f"gates/{args.slice}.toml has no port gate")
    every = [gate for gate in gates if gate.get("mode", "port") == "port"]
    chosen = [entry for entry in corpus.values() if any(compare.gates_of(entry, own, "port"))]
    drop = drop_list()
    roots = roots_of(args)
    args.masks = compare.load_masks(ranks)
    with tempfile.TemporaryDirectory(prefix="dive-digest-") as work, ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(freeze, entry, own, every, ranks, drop, args, roots, work) for entry in chosen]
        records = [record for record in (job.result() for job in jobs) if record is not None]
    path = FIXTURES / f"{args.slice}.json"
    if not records:
        # Every entry the slice names goes further in another slice, whose record covers it.
        path.unlink(missing_ok=True)
        print(f"{path.name}: no entry goes furthest in {args.slice}; no file")
        return 0
    header = dict(format=FORMAT, slice=args.slice,
                  generator=f"scripts/symbolic/differential/digest.py write --slice {args.slice}", drop=drop)
    size = write_file(path, header, records)
    print(f"{path.name}: {len(records)} entries, {size} bytes")
    return 0


def frozen_files():
    """(slice, records) of every digest file."""
    return [(path.stem, json.loads(path.read_text())["entries"])
            for path in sorted(FIXTURES.glob("*.json")) if path.name != "vectors.json"]


def stale_records(corpus, gates, files, masks=()):
    """What `check` reports: the frozen records that no longer describe the corpus and gates, by entry.

    A record must name an entry its slice's port gates name, at the gate text one of them has, with a
    document digest for every revision, and drop exactly the keys the masks naming it give. Every entry
    some port gate names needs a record in a slice that names it.
    """
    port = [gate for gate in gates if gate.get("mode", "port") == "port"]
    named = {entry["id"]: sorted({gate["slice"] for gate in compare.gates_of(entry, port, "port")})
             for entry in corpus.values()}
    problems, recorded = [], set()
    for slice_, records in files:
        own = [gate for gate in port if gate["slice"] == slice_]
        for record in records:
            name = record["entry"]
            recorded.add(name)
            if name not in corpus:
                problems.append(f"{slice_}.json: {name} is not a corpus entry")
                continue
            texts = {compare.gate_text(gate) for gate in compare.gates_of(corpus[name], own, "port")}
            if not texts:
                problems.append(f"{slice_}.json: {name} is not named by gates/{slice_}.toml")
            elif record["gate"] not in texts:
                problems.append(f"{slice_}.json: {name} was frozen at {record['gate']}, "
                                f"but gates/{slice_}.toml now says {' or '.join(sorted(texts))}")
            if len(record["documents"]) != len(corpus[name]["revisions"]) or None in record["documents"]:
                problems.append(f"{slice_}.json: {name} lacks a document digest for some revision")
            masked = compare.mask_drops(name, masks)
            if record.get("drop", []) != masked:
                problems.append(f"{slice_}.json: {name} was frozen masking {record.get('drop', []) or 'nothing'}, "
                                f"but normalize/*.toml now masks {masked or 'nothing'}")
    for name, slices in sorted(named.items()):
        if slices and name not in recorded:
            problems.append(f"{name} has no frozen record; gates of {', '.join(slices)} name it")
    return problems


def command_check(args):
    ranks, gates, _ = compare.load_gates()
    problems = stale_records(compare.load_corpus(), gates, frozen_files(), compare.load_masks(ranks))
    for problem in problems:
        print(problem)
    if problems:
        print(f"digest: {len(problems)} stale frozen records; refreeze with digest.py write --slice NAME "
              "for the slices named", file=sys.stderr)
        return 1
    print("digest: every frozen record matches the corpus and gates")
    return 0


def vector_streams():
    """Synthetic streams that reach every rule of the digest."""
    envelope = dict(entry="vectors", kind="source", revision=0, attempt=0, trial=0)
    first = [
        dict(seq=0, stage="input", **envelope, sha256="ab" * 32, bytes=12, options={"type_invariant": "Inv"}),
        dict(seq=1, stage="constants", **envelope, note="ignored",
             constants=[{"members": [["'pé'", "T"], ["('int', 2)", {"hash": "00", "nodes": 2,
                                                                          "support": ["b10", "b2"]}]],
                         "enumeration": "UNIQUE"}], overrides=[[0, {"atom": [["\"q'\"", "F"]]}]]),
        *(dict(seq=2 + n, stage="assume", index=n, **envelope, name=f"A{n}", value={"bdd": "T"}) for n in range(3)),
        dict(seq=5, stage="layer", index=0, **envelope, frontier=2 ** 80, reached={"z": 1, "a": [True, None, 1.5]}),
        dict(seq=6, stage="result", **envelope, row={"verdict": "success", "distinct": 3 ** 60, "seconds": 0.25,
                                                     "solve_seconds": 1.0, "input_sha256": "cd" * 32,
                                                     "module": "M.tla", "text": "tab\there ☃ \U0001f600"}),
        dict(seq=7, stage="trace", index=0, **envelope, values={"x": "('int', -1)"}),
        dict(seq=8, stage="end", **envelope, exit=0),
    ]
    refused = [
        dict(seq=0, stage="input", **envelope, sha256="ef" * 32, bytes=3, options={}),
        dict(seq=1, stage="retry", **{**envelope, "kind": "whole"}, cause="whole-values", at="constants",
             reason="KeyError: 'x'", **{"class": "accidental"}),
        dict(seq=2, stage="refusal", **{**envelope, "kind": "whole"}, at="init", verdict="unsupported",
             reason="the constant x has no value", row={"seconds": 2.0, "verdict": "unsupported"},
             **{"class": "named"}),
        dict(seq=3, stage="end", **{**envelope, "kind": "whole"}, exit=2),
    ]
    return [first, refused]


def command_vectors(_args):
    drop = drop_list()
    first, refused = vector_streams()
    # The third stream is the first cut inside its assume group, as frozen_groups cuts at a gate position.
    streams = [dict(events=[json.dumps(event) for event in events], groups=digests(events[:limit], drop),
                    **({"limit": limit} if limit < len(events) else {}))
               for events, limit in ((first, len(first)), (refused, len(refused)), (first, 3))]
    path = FIXTURES / "vectors.json"
    text = json.dumps(dict(format=VECTORS_FORMAT, generator="scripts/symbolic/differential/digest.py vectors",
                           drop=drop, streams=streams), indent=1) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    print(f"vectors.json: {len(streams)} streams, {len(text.encode())} bytes")
    return 0


def command_documents(args):
    corpus = compare.load_corpus()
    names = sorted({record["entry"] for path in sorted(FIXTURES.glob("*.json")) if path.name != "vectors.json"
                    for record in json.loads(path.read_text())["entries"]})
    missing = [name for name in names if name not in corpus]
    if missing:
        raise Harness(f"the digest files name entries the corpus does not have: {', '.join(missing)}")
    out = Path(args.out).resolve()
    roots = roots_of(args)
    with ThreadPoolExecutor(args.jobs) as pool:
        for job in [pool.submit(export, corpus[name], out / name, roots, args.exporter) for name in names]:
            job.result()
    print(f"{len(names)} entries exported to {out}")
    return 0


def document_digests(entry, folder, roots, exporter):
    """The SHA-256 of each revision document the exporter writes for `entry` now."""
    request = export(entry, folder, roots, exporter)
    return [hashlib.sha256((folder / item["document"]).read_bytes()).hexdigest() for item in request["revisions"]]


def refresh_records(records, digests):
    """`records` with each `documents` replaced by `digests[entry]`; the number of records that moved."""
    moved = 0
    fresh = []
    for record in records:
        now = digests[record["entry"]]
        if len(now) != len(record["documents"]):
            raise Harness(f"{record['entry']}: {len(now)} documents for {len(record['documents'])} revisions")
        moved += now != record["documents"]
        fresh.append({**record, "documents": now})
    return fresh, moved


def command_refresh(args):
    corpus = compare.load_corpus()
    paths = sorted(path for path in FIXTURES.glob("*.json") if path.name != "vectors.json")
    if args.slice:
        missing = [name for name in args.slice if not (FIXTURES / f"{name}.json").is_file()]
        if missing:
            raise Harness(f"no digest file for {', '.join(missing)}")
        paths = [FIXTURES / f"{name}.json" for name in args.slice]
    files = [(path, path.read_text()) for path in paths]
    names = sorted({record["entry"] for _, text in files for record in json.loads(text)["entries"]})
    missing = [name for name in names if name not in corpus]
    if missing:
        raise Harness(f"the digest files name entries the corpus does not have: {', '.join(missing)}")
    roots = roots_of(args)
    with tempfile.TemporaryDirectory(prefix="dive-digest-") as work, ThreadPoolExecutor(args.jobs) as pool:
        jobs = {name: pool.submit(document_digests, corpus[name], Path(work) / name, roots, args.exporter)
                for name in names}
        digests = {name: job.result() for name, job in jobs.items()}
    for path, text in files:
        header = json.loads(text)
        records = header.pop("entries")
        fresh, moved = refresh_records(records, digests)
        if not moved:
            print(f"{path.name}: documents current on all {len(records)} entries")
            continue
        write_file(path, header, fresh)
        print(f"{path.name}: documents refreshed on {moved} of {len(records)} entries")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    exporter = str(compare.release_dir() / "examples/symbolic_input")
    write = commands.add_parser("write", help="freeze the digests of one slice's entries")
    write.add_argument("--slice", required=True)
    write.add_argument("--probe", default=str(compare.release_dir() / "examples/probe"))
    write.set_defaults(function=command_write)
    documents = commands.add_parser("documents", help="export the documents tests/probes.rs runs on")
    documents.add_argument("--out", required=True)
    documents.set_defaults(function=command_documents)
    refresh = commands.add_parser("refresh", help="rewrite only the documents digests of frozen records")
    refresh.add_argument("--slice", action="append", help="a slice to refresh (repeatable; default: every slice)")
    refresh.set_defaults(function=command_refresh)
    for sub in (write, documents, refresh):
        sub.add_argument("--exporter", default=exporter)
        sub.add_argument("--examples", help="specifications directory of the pinned Examples corpus")
        sub.add_argument("--recomp", help="directory printed by fetch-recomp-inputs.py")
        sub.add_argument("--jobs", type=int, default=4)
    commands.add_parser("vectors", help="write the digest vectors").set_defaults(function=command_vectors)
    commands.add_parser("check", help="find frozen records the corpus and gates have outgrown, running no engine"
                        ).set_defaults(function=command_check)
    args = parser.parse_args()
    try:
        return args.function(args)
    except Harness as error:
        print(f"digest: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
