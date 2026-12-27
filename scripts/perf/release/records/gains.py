#!/usr/bin/env python3
"""Render the gains-ledger tables (docs/developer/release-0.3-gains.md) from committed records.

  gains.py replay RECORD [--standing S]          dive-bdd against CUDD on the replay rungs
                                                 (a dive-symbolic-replay-race-v1 record)
  gains.py y2 RUST-RECORD [--python RECORD] [--standing S]
                                                 the Y2 ladder end to end: Rust engine rows against the
                                                 Python figure of the same row (a Python y2 record when
                                                 given, otherwise the manifest's recorded baseline)

The table goes to stdout. With --write LEDGER it replaces the lines between
`<!-- gains:replay -->` (or `gains:y2`) and `<!-- /gains:... -->` in LEDGER
instead, and stops if the markers are not there. The ledger changes only
through a reviewed PR, so --write is for a branch, never for main directly.
Rows whose counts did not match are never rendered: the command stops instead.
For a release ratio, supply a Python record for the same host, thread
count, workload and expected results. The manifest's historical wall times
are for directional comparisons only. A stage timing never supplies a ratio.
"""
import argparse
import json
import os
import re
import sys

import y2lib

# Ladder order and the ledger's names for the replay rungs.
RUNGS = {
    "kvs-small": "KVS Small", "kvs-medium": "KVS Medium", "kvs-large": "KVS Large",
    "kvs-2tx-7": "KVS, 7 keys, 2 txns", "kvs-3tx-4": "KVS, 4 keys, 3 txns",
    "tcommit-64": "TCommit, 64 managers", "tcommit-128": "TCommit, 128 managers",
    "tcommit-160": "TCommit, 160 managers", "ewd998-3": "EWD998, 3 nodes", "ewd998-4": "EWD998, 4 nodes",
    "emergency-f3": "EmergencyCall f3", "emergency-full": "EmergencyCall full Init",
    "emergency-local-1": "EmergencyCall local-1", "emergency-local-3": "EmergencyCall local-3",
}
NATIVE = {"native": 1, "native-t4": 4, "native-t8": 8}


def secs(x):
    return f"{x:,.2f} s"


def ratio(before, after):
    r = before / after
    return f"{r:.0f}x" if r >= 10 else f"{r:.1f}x"


def mib(kib):
    return "" if kib is None else f"{round(kib / 1024):,}"


def replay(record, standing):
    rows = record["rows"]
    if not all(r.get("matches_expected") for r in rows if r["engine"] == "cudd" or r["engine"] in NATIVE):
        sys.exit("a replay row does not match its expected counts; nothing is rendered")
    by = {(r["rung"], r["engine"]): r for r in rows}
    order = list(RUNGS) + sorted({r["rung"] for r in rows} - set(RUNGS))
    out = ["| Workload (rung) | CUDD | dive-bdd | Ratio | Threads | CUDD peak RSS, MiB | dive-bdd peak RSS, MiB | Standing |",
           "|---|---:|---:|---:|---:|---:|---:|---|"]
    for rung in order:
        before = by.get((rung, "cudd"))
        if not before:
            continue
        for engine, threads in NATIVE.items():
            after = by.get((rung, engine))
            if not after:
                continue
            if not after.get("same_counts_as_cudd"):
                sys.exit(f"{rung} {engine}: counts differ from CUDD; nothing is rendered")
            out.append(f"| {RUNGS.get(rung, rung)} (`{rung}`) | {secs(before['wall_s'])} | {secs(after['wall_s'])} | "
                       f"{ratio(before['wall_s'], after['wall_s'])} | {threads} | {mib(before['peak_rss_kib'])} | "
                       f"{mib(after['peak_rss_kib'])} | {standing} |")
    return out


def comparison(row, spec, rust, python, standing):
    """Keep the Rust result visible even when the older measurement covers a different question."""
    if python:
        selected = next((r for r in python["rows"] if r["id"] == row["id"]
                         and r["threads"] == row["threads"] and r["status"] == "ok"), None)
        if not selected:
            return None, "No Python result at this thread count"
        if standing == "release":
            if not rust.get("host") or rust["host"] != python.get("host"):
                return None, "Host settings differ or are missing"
            if rust.get("measured_host") != python.get("measured_host"):
                return None, "Measured host configurations differ or are missing"
            if any(run.get("workload") != spec["workload"]
                   or y2lib.compare(spec["expect"], run.get("observed", {})) for run in (row, selected)):
                return None, "Workload or expected results differ"
        return selected, "Python record"
    baseline = y2lib.process_baseline(spec)
    if not baseline:
        return None, "No whole-process baseline"
    if standing == "release":
        return None, "No paired Python record"
    width = baseline["threads"]
    unit = "thread" if width == 1 else "threads"
    return baseline, f"{baseline['host']}, `{baseline['record']}` ({width} {unit})"


def y2(rust, python, manifest, standing):
    for rec in filter(None, (rust, python)):
        if not rec["summary"]["counts_match"]:
            sys.exit(f"{rec['engine']} record has count mismatches; nothing is rendered")
    if rust["engine"] != "rust" or (python and python["engine"] != "python"):
        sys.exit("expected a rust record and, with --python, a python record")
    out = ["| Workload | Python | Rust | Ratio | Threads | Python peak RSS, MiB | Rust peak RSS, MiB | Python figure | Standing |",
           "|---|---:|---:|---:|---:|---:|---:|---|---|"]
    order = {r["id"]: i for i, r in enumerate(manifest["rows"])}
    specs = {r["id"]: r for r in manifest["rows"]}
    for row in sorted(rust["rows"], key=lambda r: (order.get(r["id"], 1e9), r["threads"])):
        if row["status"] != "ok":
            continue
        spec = specs[row["id"]]
        baseline, where = comparison(row, spec, rust, python, standing)
        prior = baseline.get("wall_s") if baseline else None
        current = row.get("wall_s")
        before = secs(prior) if prior is not None else ""
        after = secs(current) if current is not None else ""
        factor = ratio(prior, current) if prior and current else ""
        rss = mib(baseline.get("peak_rss_kib")) if baseline else ""
        out.append(f"| {spec['workload']} (`{row['id']}`) | {before} | {after} | "
                   f"{factor} | {row['threads']} | {rss} | {mib(row.get('peak_rss_kib'))} | "
                   f"{where} | {standing} |")
    return out


def write(ledger, section, lines):
    text = open(ledger).read()
    start, end = f"<!-- gains:{section} -->", f"<!-- /gains:{section} -->"
    pattern = re.compile(re.escape(start) + r"\n.*?" + re.escape(end), re.S)
    if not pattern.search(text):
        sys.exit(f"{ledger} has no {start} ... {end} section; add the markers in the ledger PR first")
    text = pattern.sub(lambda _: start + "\n" + "\n".join(lines) + "\n" + end, text)
    with open(ledger, "w") as f:
        f.write(text)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("table", choices=("replay", "y2"))
    p.add_argument("record")
    p.add_argument("--python", help="a Python-engine y2 record of the same campaign")
    p.add_argument("--standing", choices=("directional", "release"))
    p.add_argument("--manifest", default=y2lib.MANIFEST)
    p.add_argument("--write", metavar="LEDGER")
    args = p.parse_args()
    record = json.load(open(args.record))
    if args.table == "replay":
        lines = replay(record, args.standing or "directional")
    else:
        python = json.load(open(args.python)) if args.python else None
        lines = y2(record, python, y2lib.load_manifest(args.manifest), args.standing or record.get("standing", "directional"))
    if args.write:
        write(args.write, args.table, lines)
        print(f"{args.write}: {args.table} table, {len(lines) - 2} rows", file=sys.stderr)
    else:
        print("\n".join(lines))


if __name__ == "__main__":
    main()
