#!/usr/bin/env python3
"""Run the Y2 scale ladder (y2-manifest.json) on the in-process engine and check every count.

Run from a dive checkout; `node/chains.py y2` is the usual entry point.

  y2run.py --out DIR [--tier short|all] [--only ID,...] [--threads 1,4,8]
           [--dive BIN] [--manifest FILE]

Each selected row runs once per supported thread count, one process at a time, pinned to
the first N CPUs of Y2_CPUS (default: NUMA node 0), under GNU time and a hard
timeout. The derived inputs are written to DIR/work/<row>-t<N>/ and checked
against the digests in the manifest before anything runs. Every run appends one
line to DIR/runs.jsonl:

  status ok              exit 0 and every expected value equal
  status count-mismatch  the run finished and some expected value differs (a soundness failure)
  status failed          no report, a nonzero exit, a digest mismatch or a missing input
  status timeout         the hard timeout killed it
  status skipped         the row has no command (its rust_pending reason is kept)

Nothing is retried. The exit status is 0 only when every run is ok or skipped.

Environment: DIVE_CACHE_DIR (pinned corpora, default ~/.cache/dive), Y2_SOURCES
(clones of the non-corpus sources, default ~/.cache/dive/y2-sources), Y2_CPUS
(comma list or ranges), Y2_TIMEOUT_FACTOR (multiplies timeout_s, default 1),
Y2_EWD998_RING (the ewd998_ring example, default target/release/examples/ewd998_ring),
Y2_NAMED_INDUCTION (the named_induction example, default target/release/examples/named_induction).
"""
import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "records"))
import y2lib  # noqa: E402

REPO = os.path.abspath(os.path.join(HERE, *[".."] * 4))
ENGINE = "rust"


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def cpus():
    spec = os.environ.get("Y2_CPUS")
    if not spec:
        try:
            spec = open("/sys/devices/system/node/node0/cpulist").read().strip()
        except OSError:
            spec = f"0-{os.cpu_count() - 1}"
    out = []
    for part in spec.split(","):
        lo, _, hi = part.partition("-")
        out.extend(range(int(lo), int(hi or lo) + 1))
    return out


class Failure(Exception):
    pass


def source_dir(name, spec, cache):
    """The directory of one pinned source, cloned and checked on first use."""
    if "cache" in spec:
        d = os.path.join(cache, "git", spec["cache"], spec["commit"], spec["subdir"])
        if not os.path.isdir(d):
            raise Failure(f"{name}: {d} is missing; run dive-conformance corpus fetch")
        return d
    root = os.path.join(os.environ.get("Y2_SOURCES", os.path.join(cache, "y2-sources")), f"{name}-{spec['commit']}")
    if not os.path.isdir(os.path.join(root, ".git")):
        partial = root + ".partial"
        shutil.rmtree(partial, ignore_errors=True)
        os.makedirs(partial)
        for cmd in (["git", "init", "-q"], ["git", "remote", "add", "origin", spec["repo"]],
                    ["git", "fetch", "-q", "--depth", "1", "origin", spec["commit"]],
                    ["git", "-c", "advice.detachedHead=false", "checkout", "-q", "FETCH_HEAD"]):
            subprocess.run(cmd, cwd=partial, check=True)
        os.rename(partial, root)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True).stdout.strip()
    if head != spec["commit"]:
        raise Failure(f"{name}: {root} is at {head}, not {spec['commit']}")
    d = os.path.join(root, spec["subdir"]) if spec["subdir"] else root
    for rel, want in spec.get("sha256", {}).items():
        if sha256(os.path.join(d, rel)) != want:
            raise Failure(f"{name}: {rel} differs from the pinned digest")
    return d


def expand(argv, values):
    out = []
    for a in argv:
        if a in ("{thread_args}", "{time_limit_args}"):
            out.extend(expand(values[a[1:-1]], values))
            continue
        for k, v in values.items():
            if isinstance(v, str):
                a = a.replace("{" + k + "}", v)
        if "{" in a and "}" in a and a.index("{") < a.index("}"):
            raise Failure(f"unknown placeholder in {a}")
        out.append(a)
    return out


def derive(row, values, work):
    for template, digest in row.get("inputs", {}).items():
        if sha256(expand([template], values)[0]) != digest:
            raise Failure(f"{row['id']}: {template} differs from the pinned digest")
    for d in row.get("derive", []):
        target = os.path.join(work, d["to"])
        if "write" in d:
            text = d["write"]
        else:
            source = expand([d["from"]], values)[0]
            with open(source) as stream:
                text = stream.read()
            for old, new in d["replace"]:
                if text.count(old) != 1:
                    raise Failure(f"{row['id']}: {d['to']}: {old!r} occurs {text.count(old)} times in {source}")
                if isinstance(new, dict):
                    new = ", ".join(f"{new['numbered']}{i}" for i in range(1, new["count"] + 1))
                text = text.replace(old, new)
            text += d.get("append", "")
        with open(target, "w") as f:
            f.write(text)
        if sha256(target) != d["sha256"]:
            raise Failure(f"{row['id']}: derived {d['to']} differs from the recorded digest {d['sha256']}")


def needed_sources(row):
    text = json.dumps([row.get("command"), row.get("derive"), row.get("inputs")])
    return [n for n in ("examples", "modules", "emergency", "i3dp", "scimitar") if "{" + n + "}" in text]


def widths(row, threads):
    """Schedule serial strategies only once and only at one thread."""
    selected = [t for t in threads if t in row.get("threads", threads)]
    return selected if row["command"] else selected[:1]


def run_one(row, threads, manifest, base, cache, out_dir, cpu_list):
    rec = {"id": row["id"], "engine": ENGINE, "threads": threads}
    command = row["command"]
    if command is None:
        return dict(rec, status="skipped", reason=row.get("rust_pending", "no command"))
    work = os.path.join(out_dir, "work", f"{row['id']}-t{threads}")
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    eng = manifest["engines"][ENGINE]
    factor = float(os.environ.get("Y2_TIMEOUT_FACTOR", "1"))
    limit = int(row["timeout_s"] * factor)
    values = dict(base, work=work, threads=str(threads), timeout_s=str(limit),
                  thread_args=eng["thread_args"],
                  time_limit_args=["--time-limit", f"{limit}s"])
    try:
        for name in needed_sources(row):
            values[name] = source_dir(name, manifest["sources"][name], cache)
        derive(row, values, work)
        argv = expand(command, values)
    except (Failure, OSError, subprocess.CalledProcessError) as e:
        return dict(rec, status="failed", reason=str(e))
    env = dict(os.environ, **eng["env"])
    pin = ",".join(str(c) for c in cpu_list[:threads])
    wrap = ["taskset", "-c", pin, "/usr/bin/time", "-f", "%e %M", "-o", os.path.join(work, "time.txt"),
            "timeout", "-k", "30", f"{limit + 60}s"]
    rec["argv"] = [a.replace(work, "{work}") for a in argv]
    start = time.monotonic()
    with open(os.path.join(work, "stdout.txt"), "w") as so, open(os.path.join(work, "stderr.txt"), "w") as se:
        rc = subprocess.run(wrap + argv, stdout=so, stderr=se, env=env, cwd=work).returncode
    rec["elapsed_s"] = round(time.monotonic() - start, 2)
    rec["exit"] = rc
    try:
        wall, rss = open(os.path.join(work, "time.txt")).read().split()[-2:]
        rec["wall_s"], rec["peak_rss_kib"] = float(wall), int(rss)
    except (OSError, ValueError):
        pass
    if rc == 124 or rc == 137:
        return dict(rec, status="timeout", reason=f"killed after {limit + 60} s")
    report = y2lib.parse_output(open(os.path.join(work, "stdout.txt")).read(), row.get("output"))
    if report is None or report == []:
        tail = open(os.path.join(work, "stderr.txt")).read()[-400:]
        return dict(rec, status="failed", reason=f"exit {rc}, no JSON report: {tail}")
    view = y2lib.report_view(report)
    outcome = next((view[k] for k in ("verdict", "result", "proof") if k in view), None)
    if outcome in ("stopped", "unsupported", "error", "inconclusive"):
        # No completed answer: a budget stop or a refusal is a failure to finish, not a count to compare.
        status = "timeout" if outcome == "stopped" else "failed"
        return dict(rec, status=status, reason=f"{outcome}: {view.get('reason', '')}"[:400])
    rec["observed"] = {k: view.get(k) for k in row["expect"]}
    for k in ("distinct", "generated"):
        if isinstance(rec["observed"].get(k), int):
            rec["observed"][k] = str(rec["observed"][k])
    diff = y2lib.compare(row["expect"], report)
    if diff:
        return dict(rec, status="count-mismatch", mismatches=[{"key": k, "expected": e, "observed": a} for k, e, a in diff])
    if rc != 0:
        return dict(rec, status="failed", reason=f"exit {rc} with the expected values")
    return dict(rec, status="ok")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--out", required=True)
    p.add_argument("--tier", choices=("short", "all"), default="short")
    p.add_argument("--only", help="comma-separated row ids (any tier)")
    p.add_argument("--threads", help="comma-separated thread counts (default: the engine's in the manifest)")
    p.add_argument("--dive", default=os.path.join(REPO, "target", "release", "dive"))
    p.add_argument("--manifest", default=y2lib.MANIFEST)
    args = p.parse_args()
    args.out = os.path.abspath(args.out)
    if any(os.path.exists(os.path.join(args.out, name)) for name in ("runs.jsonl", "hostinfo.json", "DONE")):
        sys.exit("output directory contains an earlier run; select a fresh directory")
    manifest = y2lib.load_manifest(args.manifest)
    dive = os.path.abspath(args.dive)
    cache = os.environ.get("DIVE_CACHE_DIR", os.path.expanduser("~/.cache/dive"))
    exporter = os.path.join(REPO, "target", "release", "examples", "symbolic_input")
    base = {"dive": dive, "repo": REPO, "exporter": exporter,
            "ewd998_ring": os.environ.get("Y2_EWD998_RING",
                                          os.path.join(REPO, "target", "release", "examples", "ewd998_ring")),
            "named_induction": os.environ.get("Y2_NAMED_INDUCTION",
                                              os.path.join(REPO, "target", "release", "examples", "named_induction")),
            "max_memory": manifest["max_memory"]}
    rows = manifest["rows"]
    if args.only:
        want = args.only.split(",")
        unknown = set(want) - {r["id"] for r in rows}
        if unknown:
            sys.exit(f"unknown row ids: {', '.join(sorted(unknown))}")
        rows = [r for r in rows if r["id"] in want]
    elif args.tier == "short":
        rows = [r for r in rows if r["tier"] == "short"]
    threads = [int(t) for t in args.threads.split(",")] if args.threads else manifest["engines"][ENGINE]["threads"]
    selected = {t for row in rows for t in widths(row, threads)}
    if not selected:
        sys.exit("no selected row supports the requested thread counts")
    cpu_list = cpus()
    if max(selected) > len(cpu_list):
        sys.exit(f"{max(selected)} threads but only {len(cpu_list)} CPUs in Y2_CPUS")
    os.makedirs(args.out, exist_ok=True)
    host = {"machine": platform.machine(), "kernel": platform.release(), "cpus": cpu_list,
            "cpu": next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "")}
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO, capture_output=True, text=True).stdout.strip()
    dirty = bool(subprocess.run(["git", "status", "--porcelain", "--untracked-files=no"], cwd=REPO,
                                capture_output=True, text=True).stdout.strip())
    files = {"dive": dive}
    for helper in ("exporter", "ewd998_ring", "named_induction"):
        if any("{" + helper + "}" in (row["command"] or []) for row in rows):
            files[helper] = base[helper]
    info = {"engine": ENGINE, "source": head, "dirty": dirty, "manifest_sha256": sha256(args.manifest),
            "tier": args.tier, "only": args.only, "threads": threads, "host": host,
            "timeout_factor": float(os.environ.get("Y2_TIMEOUT_FACTOR", "1")),
            "sha256": {k: sha256(v) for k, v in files.items() if os.path.exists(v)},
            "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    with open(os.path.join(args.out, "hostinfo.json"), "x") as f:
        json.dump(info, f, indent=1)
    bad = 0
    with open(os.path.join(args.out, "runs.jsonl"), "x") as log:
        for row in rows:
            for t in widths(row, threads):
                rec = run_one(row, t, manifest, base, cache, args.out, cpu_list)
                log.write(json.dumps(rec) + "\n")
                log.flush()
                print(f"{rec['id']} t{t} {rec['status']} {rec.get('wall_s', '')} {rec.get('reason', '')}"
                      f"{rec.get('mismatches', '')}", flush=True)
                bad += rec["status"] not in ("ok", "skipped")
    open(os.path.join(args.out, "DONE"), "w").close()
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
