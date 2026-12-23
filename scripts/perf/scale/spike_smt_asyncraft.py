#!/usr/bin/env python3
"""Spike S5 (throwaway): the AsyncRaft log proof's solver queries through Sail.

Runs ``raft_induction/check.py`` unchanged while recording every
``z3.Solver.check`` as SMT-LIB with its in-process answer, then solves the
same transcripts through ``sail runtime execute`` and compares. The encoding
is the by-hand checker's (hard-coded schemas and ranges), not dive's.
"""

import argparse
import json
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent
RAFT = HERE / "raft_induction"
SCIMITAR = "f1b902dc0801cf435cb9dd6e6be495d5ed121787"
TARGET = "H_PrimaryHasEntriesItCreated"
BATCH_BYTES = 14 * 1024 * 1024


def record(argv):
    """Run check.py with `argv`; return its result and the queries it asked."""
    queries = []
    original = z3.Solver.check

    def check(solver, *assumptions):
        start = time.monotonic()
        answer = original(solver, *assumptions)
        seconds = time.monotonic() - start
        text = solver.to_smt2()
        text = "".join(line + "\n" for line in text.splitlines() if not line.startswith("(set-info"))
        # z3py prints a name such as -2.vote bare, which the parser rejects.
        text = re.sub(r"(?<=[\s(])(-\d[^\s()|]*)(?=[\s)])", r"|\1|", text)
        queries.append((text, str(answer), seconds))
        return answer

    z3.Solver.check = check
    old = sys.argv
    sys.argv = [str(RAFT / "check.py"), *argv]
    sys.path.insert(0, str(RAFT))
    out = tempfile.TemporaryFile("w+")
    stdout, sys.stdout = sys.stdout, out
    start = time.monotonic()
    try:
        runpy.run_path(str(RAFT / "check.py"), run_name="__main__")
        code = 0
    except SystemExit as stop:
        code = stop.code
    finally:
        sys.stdout = stdout
        sys.argv = old
        z3.Solver.check = original
    out.seek(0)
    text = out.read().strip().splitlines()
    result = json.loads(text[-1]) if text else {}
    return {"exit": code, "result": result.get("result"), "reason": str(result.get("reason"))[:300],
            "check_s": round(time.monotonic() - start, 3)}, queries


def batches(queries):
    """Split queries into Sail requests: at most 64 queries and 16 MiB."""
    batch, size = [], 0
    for item in queries:
        if batch and (len(batch) == 64 or size + len(item[1]) > BATCH_BYTES):
            yield batch
            batch, size = [], 0
        batch.append(item)
        size += len(item[1])
    if batch:
        yield batch


def through_sail(sail, queries, work, resource_limit):
    """Solve every transcript through Sail; return its answers and figures."""
    answers = {}
    stats = {"requests": 0, "sail_s": 0.0, "max_script_bytes": 0, "total_script_bytes": 0,
             "refused": [], "solver": None}
    unique = list(dict.fromkeys(text for text, _, _ in queries))
    named = [(f"q{i:05}", text) for i, text in enumerate(unique)]
    stats["distinct_scripts"] = len(named)
    for text in unique:
        stats["max_script_bytes"] = max(stats["max_script_bytes"], len(text))
        stats["total_script_bytes"] += len(text)
    for batch in batches(named):
        request = work / "request.json"
        request.write_text(json.dumps({"version": 1, "input": {"kind": "smt", "queries": [{
            "obligation_id": name, "requirement_ids": [TARGET], "backend": "z3", "script": text,
            "limits": {"resource_limit": resource_limit, "wall_time_ms": 300_000,
                       "input_bytes": 16 * 1024 * 1024, "output_bytes": 65536}}
            for name, text in batch]}}))
        start = time.monotonic()
        done = subprocess.run([sail, "runtime", "execute", "--file", request, "--cache", work / "cache"],
                              capture_output=True, text=True, errors="replace", check=False)
        stats["sail_s"] += time.monotonic() - start
        stats["requests"] += 1
        try:
            results = json.loads(done.stdout)["output"]["results"]
        except (ValueError, KeyError):
            stats["refused"].append((done.stdout + done.stderr)[-600:])
            continue
        for (name, text), result in zip(batch, results, strict=True):
            checks = result.get("checks") or []
            answers[text] = checks[-1]["answer"] if checks else str(result.get("outcome"))
            if not checks and "failure" not in stats:
                stats["failure"] = {"error": result.get("error"), "stdout": bytes(result.get("stdout", []))[:600]
                                    .decode(errors="replace"), "stderr": bytes(result.get("stderr", []))[:600]
                                    .decode(errors="replace")}
                (work / "failed.smt2").write_text(text)
            stats["solver"] = (result.get("solver") or {}).get("version", stats["solver"])
    stats["sail_s"] = round(stats["sail_s"], 3)
    return answers, stats


def commands(text):
    """The top-level commands of a transcript."""
    found, depth, start = [], 0, 0
    for match in re.finditer(r"\|[^|]*\||;[^\n]*|[()]", text):
        token = match.group()
        if token == "(":
            if depth == 0:
                start = match.start()
            depth += 1
        elif token == ")":
            depth -= 1
            if depth == 0:
                found.append(text[start:match.end()])
    return found


def grouped(sail, queries, work, resource_limit, size):
    """Solve through one transcript per `size` queries: shared declarations
    and assertions once, the rest of each query under push/pop."""
    stats = {"size": size, "requests": 0, "sail_s": 0.0, "max_script_bytes": 0, "total_script_bytes": 0,
             "answers": {}, "differences": 0}
    for first in range(0, len(queries), size):
        group = [commands(text) for text, _, _ in queries[first:first + size]]
        shared = set(group[0]).intersection(*map(set, group[1:])) - {"(check-sat)"}
        lines = [c for c in group[0] if c in shared]
        for own in group:
            lines += ["(push 1)", *(c for c in own if c not in shared and c != "(check-sat)"),
                      "(check-sat)", "(pop 1)"]
        script = "\n".join(lines) + "\n"
        stats["max_script_bytes"] = max(stats["max_script_bytes"], len(script))
        stats["total_script_bytes"] += len(script)
        request = work / "grouped.json"
        request.write_text(json.dumps({"version": 1, "input": {"kind": "smt", "queries": [{
            "obligation_id": f"g{first:05}", "requirement_ids": [TARGET], "backend": "z3", "script": script,
            "limits": {"resource_limit": resource_limit, "wall_time_ms": 300_000,
                       "input_bytes": 16 * 1024 * 1024, "output_bytes": 1024 * 1024}}]}}))
        start = time.monotonic()
        done = subprocess.run([sail, "runtime", "execute", "--file", request, "--cache", work / "grouped-cache"],
                              capture_output=True, text=True, errors="replace", check=False)
        stats["sail_s"] += time.monotonic() - start
        stats["requests"] += 1
        try:
            checks = json.loads(done.stdout)["output"]["results"][0]["checks"]
        except (ValueError, KeyError, IndexError):
            checks = []
            stats.setdefault("failure", (done.stdout + done.stderr)[:600])
        got = [c["answer"] for c in checks] + ["missing"] * (len(group) - len(checks))
        for (_, native, _), answer in zip(queries[first:first + size], got, strict=True):
            stats["answers"][answer] = stats["answers"].get(answer, 0) + 1
            stats["differences"] += answer != native
    stats["sail_s"] = round(stats["sail_s"], 3)
    return stats


def follower_mutant(source, root):
    """The panel's follower-append mutant in a copy of the sources."""
    place = root / "mutant"
    shutil.copytree(source, place)
    module = place / "AsyncRaft.tla"
    text = module.read_text()
    old = "ClientRequest(i) ==\n    /\\ state[i] = Leader"
    if text.count(old) != 1:
        raise SystemExit("mutation site changed")
    module.write_text(text.replace(old, old.replace("state[i] = Leader", r"state[i] \in {Leader, Follower}")))
    return place


def main():
    """Record and re-solve each row."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--sail", type=Path, required=True)
    parser.add_argument("--exporter", type=Path, required=True)
    parser.add_argument("--resource-limit", type=int, default=4_000_000_000)
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    checkout = work / "scimitar"
    if not checkout.exists():
        git = lambda *a: subprocess.run(["git", "-C", checkout, *a], check=True, capture_output=True)
        checkout.mkdir()
        git("init", "-q")
        git("fetch", "-q", "--depth", "1", "https://github.com/will62794/scimitar", SCIMITAR)
        git("checkout", "-q", "FETCH_HEAD")
    source = checkout / "benchmarks"

    def sets(root, bound):
        """The published channel-set configurations."""
        sys.path.insert(0, str(RAFT))
        from check import config, graph_path

        place = work / f"sets-{bound}-{root.name}"
        place.mkdir(exist_ok=True)
        for item in (root / "AsyncRaft.tla", root / "AsyncRaft.cfg", graph_path(root)):
            shutil.copy(item, place / item.name)
        cfg = place / "RaftLog.cfg"
        cfg.write_text(config(place / "AsyncRaft.cfg", 3, 1000, bound, bound))
        return [str(place), "--config", str(cfg), "--message-sets"]

    mutant = follower_mutant(source, work) if not (work / "mutant").exists() else work / "mutant"
    rows = [(f"slots-s{s}-m{m}", [str(source), "--servers", str(s), "--max-messages", str(m)])
            for s, m in ((2, 2), (3, 2), (3, 3))]
    rows += [(f"sets-{b}", sets(source, b)) for b in (2, 3)]
    rows += [("mutant-slots-s3-m2", [str(mutant), "--servers", "3", "--max-messages", "2"]),
             ("mutant-sets-2", sets(mutant, 2))]
    report = []
    for name, argv in rows:
        if args.only not in name:
            continue
        with tempfile.TemporaryDirectory() as raw:
            row, queries = record([*argv, "--exporter", str(args.exporter.resolve()),
                                   "--save", f"{raw}/proof.json"])
        row["name"] = name
        row["queries"] = len(queries)
        row["native_solver_s"] = round(sum(q[2] for q in queries), 3)
        row["native"] = {a: sum(1 for q in queries if q[1] == a) for a in ("sat", "unsat", "unknown")}
        answers, stats = through_sail(args.sail, queries, work, args.resource_limit)
        row.update(stats)
        row["sail"] = {}
        differ = []
        for text, native, _ in queries:
            got = answers.get(text, "missing")
            row["sail"][got] = row["sail"].get(got, 0) + 1
            if got != native:
                differ.append([native, got, len(text)])
        row["differences"] = len(differ)
        row["difference_sample"] = differ[:10]
        row["refused"] = [re.sub(r"/tmp/\S+", "<tmp>", r) for r in row["refused"]][:3]
        row["grouped"] = [grouped(args.sail, queries, work, args.resource_limit, n) for n in (16, 64)]
        print(json.dumps(row), flush=True)
        report.append(row)
        args.output.write_text(json.dumps({"z3py": z3.get_full_version(), "rows": report}, indent=1) + "\n")


if __name__ == "__main__":
    main()
