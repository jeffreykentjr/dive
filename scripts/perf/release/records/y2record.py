#!/usr/bin/env python3
"""Compact Y2 record from one `chains.py y2` output directory (or several, for runs split across nodes).

  DIVE_CAMPAIGN=<version|file> y2record.py --out conformance/reports/perf/<date>-y2-<engine>-<source8>.json
      [--standing directional|release] [--note TEXT]... DIR...

Each DIR holds runs.jsonl and hostinfo.json from one node/chains.py y2 run, all
with the same engine, host configuration, source and checker binary.
The record keeps, per row and thread count, the
status, wall seconds, peak RSS and the observed values of every expected key,
beside the manifest's Python baseline. Node paths and argv are dropped.

The record is written whatever the outcome, so a mismatch is kept as evidence,
but the exit status is 1 unless every run is ok or skipped: a count mismatch is
a soundness failure for the slice owner, not a slower number. A record over
100 KB is refused (AGENTS.md evidence policy).
"""
import argparse
import hashlib
import json
import os
import sys

import campaign
import y2lib

LIMIT = 100 * 1024


def requested(info, rows):
    """The model and thread pairs selected by one invocation, including serial rows."""
    if info["only"]:
        names = set(info["only"].split(","))
        if unknown := names - rows.keys():
            sys.exit(f"unknown rows in hostinfo: {sorted(unknown)}")
    else:
        names = {k for k, row in rows.items() if info["tier"] == "all" or row["tier"] == "short"}
    selected = set()
    for name in names:
        row = rows[name]
        widths = [t for t in info["threads"] if t in row.get("threads", info["threads"])]
        for t in (widths if row["command"] else widths[:1]):
            selected.add((name, t))
    if not selected:
        sys.exit("the recorded invocation selected no runs")
    return selected


def invocation(info, output):
    command = "scripts/perf/release/node/chains.py y2 --tier " + info["tier"]
    if info["only"]:
        command += " --only " + info["only"]
    return command + " --threads " + ",".join(map(str, info["threads"])) + " " + output


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--out", required=True)
    p.add_argument("--standing", choices=("directional", "release"), default="directional")
    p.add_argument("--note", action="append", default=[])
    p.add_argument("--manifest", default=y2lib.MANIFEST)
    p.add_argument("dirs", nargs="+")
    args = p.parse_args()
    c = campaign.load()
    manifest = y2lib.load_manifest(args.manifest)
    manifest_sha = hashlib.sha256(open(args.manifest, "rb").read()).hexdigest()
    by_id = {r["id"]: r for r in manifest["rows"]}
    infos, runs = [], []
    expected, binaries = set(), {}
    for d in args.dirs:
        with open(os.path.join(d, "hostinfo.json")) as f:
            info = json.load(f)
        infos.append(info)
        if info["host"] != infos[0]["host"]:
            sys.exit("the directories disagree on the measured host configuration")
        if not info["sha256"].get("dive"):
            sys.exit("missing dive binary digest")
        for name, digest in info["sha256"].items():
            if binaries.setdefault(name, digest) != digest:
                sys.exit(f"the directories disagree on the {name} binary")
        selected = requested(info, by_id)
        expected.update(selected)
        with open(os.path.join(d, "runs.jsonl")) as log:
            for line in log:
                row = json.loads(line)
                if (row["id"], row["threads"]) not in selected or row.get("engine") != info["engine"]:
                    sys.exit(f"unexpected run in log: {row['id']} at {row['threads']} threads")
                runs.append(row)
    for key in ("engine", "source", "manifest_sha256", "timeout_factor"):
        values = {i[key] for i in infos}
        if len(values) != 1:
            sys.exit(f"the directories disagree on {key}: {sorted(values)}")
    info = infos[0]
    if info["manifest_sha256"] != manifest_sha:
        sys.exit(f"the runs used a different manifest ({info['manifest_sha256']}) than {args.manifest}")
    if any(i["dirty"] for i in infos):
        sys.exit("a run came from a checkout with uncommitted changes; rerun from a clean source")
    rows = []
    for r in runs:
        m = by_id[r["id"]]
        row = {"id": r["id"], "workload": m["workload"], "threads": r["threads"], "status": r["status"]}
        for k in ("exit", "wall_s", "peak_rss_kib", "reason", "observed", "mismatches"):
            if k in r:
                row[k] = r[k]
        if row["status"] == "skipped" and m["command"]:
            row.update(status="incomplete", reason="runnable row was skipped")
        elif row["status"] == "ok" and not m["command"]:
            sys.exit(f"{row['id']} has no command in the manifest")
        elif row["status"] == "ok":
            diff = y2lib.compare(m["expect"], row.get("observed", {}))
            if diff:
                row.update(status="count-mismatch", mismatches=[
                    {"key": k, "expected": e, "observed": a} for k, e, a in diff])
            elif row.get("exit") != 0:
                row.update(status="failed", reason="missing or nonzero checker exit")
        b = y2lib.process_baseline(m)
        if b and r.get("wall_s") and row["status"] == "ok":
            row["python_baseline"] = {k: b[k] for k in ("wall_s", "host", "threads", "record", "path") if k in b}
        rows.append(row)
    seen = {}
    for row in rows:
        key = (row["id"], row["threads"])
        if key in seen:
            sys.exit(f"{row['id']} at {row['threads']} threads appears twice")
        seen[key] = row
    for name, threads in sorted(expected - seen.keys()):
        rows.append({"id": name, "workload": by_id[name]["workload"], "threads": threads,
                     "status": "incomplete", "reason": "no result in the requested runs"})
    by_status = {}
    for row in rows:
        by_status.setdefault(row["status"], []).append(f"{row['id']} t{row['threads']}")
    rec = {
        "schema": "dive-y2-record-v1",
        "gate": "Y2 (docs/RELEASE.md)",
        "standing": args.standing,
        "engine": info["engine"],
        "date": c.get("date") if args.standing == "release" else info["started"][:10],
        "source": info["source"],
        "dive_binary_sha256": binaries["dive"],
        "sha256": {k: v for k, v in binaries.items() if k != "dive"},
        "manifest": "scripts/perf/release/y2-manifest.json",
        "manifest_sha256": manifest_sha,
        "host": c.get("host") if args.standing == "release" else
        {k: info["host"][k] for k in ("cpu", "machine", "kernel")},
        "measured_host": info["host"],
        "y2": c.data.get("y2", {}),
        "command": "\n".join(invocation(i, "OUT" if len(infos) == 1 else f"OUT{n}")
                             for n, i in enumerate(infos, 1)),
        "timeout_factor": info["timeout_factor"],
        "notes": args.note,
        "summary": {"runs": len(rows), "counts_match": "count-mismatch" not in by_status,
                    "all_ok": set(by_status) <= {"ok", "skipped"},
                    **{status.replace("-", "_"): sorted(ids) for status, ids in by_status.items() if status != "ok"}},
        "rows": rows,
    }
    text = json.dumps(rec, indent=1) + "\n"
    if len(text) > LIMIT:
        sys.exit(f"record is {len(text)} bytes, over the 100 KB evidence limit")
    with open(args.out, "w") as f:
        f.write(text)
    print(args.out, len(text), json.dumps(rec["summary"]))
    return 0 if rec["summary"]["all_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
