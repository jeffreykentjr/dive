#!/usr/bin/env python3
"""Run declared checks through both engines and compare what they report.

    rowdiff.py --dive PATH --exporter PATH [--rust 'CMD ARGS' | --installed PATH]
               [--base REF] [--row ID]... [--work DIR]

Each `[[row]]` of rows/*.toml is one checker invocation on the files of a
corpus entry. The Python checker (`check.py`) and the Rust one (`--rust`) run
it in separate copies of those files; their exit codes, the rows they print
and the artifacts the row names must be equal once the fields of
volatile.toml and the declared differences of normalize/*.toml are dropped.
README.md describes the files.

A row is compared unless it says `compared = false`. A compared row fails
when the Rust checker is missing or answers `not ported to the Rust engine`.
A row that is not compared may be not ported, and fails once it agrees, until
its `compared = false` is removed. A row that the base commit compares must
still be there and compared. Exit status: 0 agreement, 1 a difference or a
row that is not where it is declared, 2 a harness failure.
"""

import argparse
from fnmatch import fnmatchcase
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import tomllib

import compare
from compare import HERE, REPO, Harness

NOT_PORTED = "not ported to the Rust engine: "
FAILING = ("DIFFERENT", "NOT PORTED", "AHEAD", "LOWERED")

# These worker rows have no equivalent public invocation. The installed
# regressions cover Core fallback and millisecond budget stops separately.
WORKER_ONLY = {
    "auto-cells-core": "pins the nested Core command independently of the selector",
    "budget-time-limit": "uses a one-microsecond budget",
    "path-time-limit": "uses a one-microsecond budget",
}
STRATEGY_FLAGS = {
    "--compiled": "compiled",
    "--finite-induction": "finite-induction",
    "--occupancy": "occupancy",
    "--symbolic-path": "symbolic-path",
}


def installed_args(row):
    module, config, *flags = row["argv"]
    strategy = "symbolic"
    args = [module, "--config", config, "--output", "json"]
    words = iter(flags)
    for flag in words:
        if flag in STRATEGY_FLAGS:
            strategy = STRATEGY_FLAGS[flag]
        elif flag == "--auto-core-args":
            core = json.loads(next(words))
            if core != [module, "--config", config, "--output", "json", "--seed", "0"]:
                raise Harness(f"{row['id']}: no equivalent installed arguments for the nested Core command")
            strategy = "auto"
        elif flag in ("--prove-inductive", "--refine-domains"):
            args.append(flag)
        elif flag == "--recheck":
            args.extend([flag, next(words), next(words)])
        else:
            value = next(words)
            args.extend([flag, f"{value}m" if flag == "--max-memory" else value])
    return ["check", "--strategy", strategy, *args]


def row_faults(row, corpus):
    """What is wrong with a `[[row]]` table, as text; empty when it can run."""
    faults = [f"no {key}" for key in ("id", "entry", "argv") if key not in row]
    if not faults and row["entry"] not in corpus:
        faults.append(f"no corpus entry {row['entry']}")
    if not all(isinstance(word, str) for word in row.get("argv", [])):
        faults.append("argv is a list of strings")
    if not isinstance(row.get("compared", True), bool):
        faults.append("compared is true or false")
    return faults


def rule_faults(rule):
    """What is wrong with a `[[rule]]` table. A rule drops fields of rows, never a whole side of the comparison."""
    faults = [f"no {key}" for key in ("id", "rows", "drop", "reason") if not rule.get(key)]
    for pattern in rule.get("drop", []):
        hit = [key for key in ("exit", "rows", "artifacts") if fnmatchcase(key, pattern)]
        if hit:
            faults.append(f"drop pattern {pattern!r} would drop {', '.join(hit)}")
    return faults


def load_rows(corpus):
    rows = {}
    for path, table in compare.load_tables("rows"):
        for row in table.get("row", []):
            faults = row_faults(row, corpus)
            if faults:
                raise Harness(f"{path.name}: row {row.get('id')}: {'; '.join(faults)}")
            if row["id"] in rows:
                raise Harness(f"{path.name}: duplicate row {row['id']}")
            rows[row["id"]] = {**row, "slice": path.stem}
    return rows


def load_rules():
    rules = []
    for path, table in compare.load_tables("normalize"):
        for rule in table.get("rule", []):
            faults = rule_faults(rule)
            if faults:
                raise Harness(f"{path.name}: rule {rule.get('id')}: {'; '.join(faults)}")
            rules.append(rule)
    return rules


def base_compared(base):
    """The ids of the rows the base commit compares."""
    commit = compare.resolve_base(base)
    return commit, {row["id"] for _, table in compare.base_tables(commit, "rows") for row in table.get("row", [])
                    if row.get("compared", True)}


def scrub(value, patterns):
    """Drop engine fields by key at any depth, except inside a trace, whose keys a specification chooses."""
    if isinstance(value, dict):
        return {key: item if key in ("trace", "values") else scrub(item, patterns)
                for key, item in value.items() if not any(fnmatchcase(key, pattern) for pattern in patterns)}
    if isinstance(value, list):
        return [scrub(item, patterns) for item in value]
    return value


def patterns_for(row, rules):
    volatile = tomllib.loads((HERE / "volatile.toml").read_text())["row"]
    # Each engine exports in its own copy of the files, so the path digests differ.
    drop = [*volatile["drop"], *volatile["paths"]]
    applied = []
    for rule in rules:
        if any(fnmatchcase(row["id"], pattern) for pattern in rule["rows"]):
            drop += rule.get("drop", [])
            applied.append(rule["id"])
    return drop, applied


def run(command, row, folder, argv):
    done = subprocess.run([*command, *argv], cwd=folder, capture_output=True, text=True,
                          stdin=subprocess.DEVNULL)
    lines = []
    for line in done.stdout.splitlines():
        try:
            lines.append(json.loads(line))
        except json.JSONDecodeError as error:
            raise Harness(f"{row['id']}: {command[0]} printed a line that is not JSON: {error}") from error
    artifacts = {}
    for name in row.get("artifacts", []):
        path = folder / name
        artifacts[name] = json.loads(path.read_text()) if path.exists() else None
    return dict(exit=done.returncode, rows=lines, artifacts=artifacts)


def installed_exit(result):
    """The installed CLI's status for the outcome the Python worker reports: Core's table (ADR 0173).

    The worker keeps its own statuses (1 violation, 2 refused or inconclusive, 3 error, 4 stopped);
    `dive check` exits 12 or 11 for the first counterexample's invariant or deadlock, 3, 4 and 5.
    A worker usage error (status 2 with no report row) stays 2. A proof row carries `proof`, not
    `verdict`: an inconclusive proof is a report, so it is the CLI's 3 like a refusal.
    """
    worker, rows = result["exit"], [item for item in result["rows"] if isinstance(item, dict)]
    if worker == 1:
        first = next((item["verdict"] for item in rows if item.get("verdict") in ("invariant-violation", "deadlock")),
                     None)
        return 11 if first == "deadlock" else 12
    if worker == 2 and not any("verdict" in item or "proof" in item for item in rows):
        return 2
    return {0: 0, 2: 3, 3: 4, 4: 5}.get(worker, worker)


def judge(row, oracle, port, rules, installed=False):
    """One row's result and its detail. `port` is None when there is no Rust checker.

    With `installed`, `port` is the public CLI, whose exit status is compared with the one
    `dive check` gives for the worker's outcome.
    """
    compared = row.get("compared", True)
    if "exit" in row and oracle["exit"] != row["exit"]:
        raise Harness(f"{row['id']}: the Python checker exited {oracle['exit']}, the row declares {row['exit']}")
    if installed:
        oracle = dict(oracle, exit=installed_exit(oracle))
    if port is None:
        if compared:
            raise Harness(f"{row['id']}: the row is compared and there is no Rust checker (--rust)")
        return "not ported", "no Rust checker"
    refusals = [item.get("reason", "") for item in port["rows"] if isinstance(item, dict)]
    missing = next((reason for reason in refusals if isinstance(reason, str) and reason.startswith(NOT_PORTED)), None)
    if missing is not None:
        return ("NOT PORTED" if compared else "not ported"), missing.removeprefix(NOT_PORTED)
    drop, applied = patterns_for(row, rules)
    found = compare.difference(scrub(oracle, drop), scrub(port, drop))
    if found:
        detail = f"{found[0]}: python {compare.short(found[1])}, rust {compare.short(found[2])}"
        return ("DIFFERENT", detail) if compared else ("not ported", f"differs at {found[0]}")
    if not compared:
        return "AHEAD", "the row agrees: remove its `compared = false`"
    return "agree", ", ".join(applied)


def lowered(rows, base_rows):
    """The rows the base compares that are gone or no longer compared."""
    return sorted(name for name in base_rows if name not in rows or not rows[name].get("compared", True))


def cases():
    """Self-test cases for `compare.py selftest`: what a row may and may not get away with."""
    row = dict(id="r", entry="e", argv=[])
    loose = {**row, "compared": False}
    python = dict(exit=0, rows=[{"verdict": "success", "distinct": 7, "seconds": 1.5}], artifacts={})
    same = dict(exit=0, rows=[{"verdict": "success", "distinct": 7, "seconds": 0.2}], artifacts={})
    other = dict(exit=0, rows=[{"verdict": "success", "distinct": 8}], artifacts={})
    refused = dict(exit=2, rows=[{"verdict": "unsupported", "reason": NOT_PORTED + "whole-values model"}],
                   artifacts={})

    def result(*arguments):
        try:
            return judge(*arguments, [])[0]
        except Harness:
            return "harness"

    yield "a report variant is exercised by a matching row", covers(python, {"verdict": "success"})
    yield "an empty result does not exercise a report variant", not covers({"rows": []}, {"verdict": "success"})
    yield "a Boolean is not an integer in a variant", not covers({"rows": [{"x": True}]}, {"x": 1})
    yield "a compared row that agrees passes", result(row, python, same) == "agree"
    yield "a compared row with another count", result(row, python, other) == "DIFFERENT"
    yield "a compared row that comes back not ported", result(row, python, refused) == "NOT PORTED"
    yield "a compared row without a Rust checker", result(row, python, None) == "harness"
    yield "a row not yet compared may be not ported", result(loose, python, refused) == "not ported"
    yield "a row not yet compared that agrees", result(loose, python, same) == "AHEAD"
    yield "a row the base compares that is no longer compared", lowered({"r": loose}, {"r"}) == ["r"]
    yield "a row the base compares that is gone", lowered({}, {"r"}) == ["r"]
    yield "a row without argv", bool(row_faults(dict(id="r", entry="e"), {"e": {}}))

    def worker(code, *verdicts):
        return dict(exit=code, rows=[{"verdict": verdict} for verdict in verdicts], artifacts={})

    yield "the CLI exits 12 for the worker's first invariant violation",\
        installed_exit(worker(1, "success", "invariant-violation", "deadlock")) == 12
    yield "the CLI exits 11 for the worker's first deadlock", installed_exit(worker(1, "deadlock")) == 11
    yield "a worker refusal is the CLI's 3, its stop the CLI's 5",\
        (installed_exit(worker(2, "unsupported")), installed_exit(worker(4, "stopped"))) == (3, 5)
    yield "a worker usage error stays 2", installed_exit(worker(2)) == 2
    inconclusive = dict(exit=2, rows=[{"proof": "inductive-safety"}, {"proof": "inconclusive"}], artifacts={})
    yield "a worker's inconclusive proof is the CLI's 3", installed_exit(inconclusive) == 3
    violation = worker(1, "invariant-violation")
    yield "an installed row that exits Core's status agrees",\
        judge(row, violation, dict(violation, exit=12), [], installed=True)[0] == "agree"
    yield "an installed row that keeps the worker's status differs",\
        judge(row, violation, violation, [], installed=True)[0] == "DIFFERENT"

    compiled = {
        **row,
        "argv": ["m.tla", "m.cfg", "--compiled", "--workers", "4", "--max-memory", "8"],
    }
    yield "installed rows use the public selector and memory units", installed_args(compiled) == [
        "check", "--strategy", "compiled", "m.tla", "--config", "m.cfg", "--output", "json",
        "--workers", "4", "--max-memory", "8m",
    ]
    recheck = {**row, "argv": ["m.tla", "m.cfg", "--recheck", "next.tla", "next.cfg"]}
    yield "installed rows keep the complete revision pair", installed_args(recheck)[-3:] == [
        "--recheck", "next.tla", "next.cfg",
    ]
    rule = dict(id="n", rows=["*"], reason="declared")
    yield "a rule that drops a row field loads", not rule_faults({**rule, "drop": ["reason", "*_digest"]})
    yield "a rule that drops everything", bool(rule_faults({**rule, "drop": ["*"]}))
    yield "a rule that drops the exit code", bool(rule_faults({**rule, "drop": ["exit"]}))
    yield "a rule that drops the rows", bool(rule_faults({**rule, "drop": ["row?"]}))
    yield "a rule that drops the artifacts", bool(rule_faults({**rule, "drop": ["art*"]}))


def covers(report, fields):
    """The expected shape must appear on a real row, including exact Boolean and numeric types."""
    return any(fields.keys() <= row.keys() and compare.difference(fields, {k: row[k] for k in fields}) is None
               for row in report["rows"] if isinstance(row, dict))


def diff_row(row, corpus, roots, python, rust, rules, work, variant=None, installed=False):
    results = {}
    for side, command in (("python", python), ("rust", rust)):
        if command is None:
            continue
        folder = Path(work) / row["id"] / side
        folder.mkdir(parents=True, exist_ok=True)
        try:
            compare.materialize(corpus[row["entry"]], folder, roots)
        except OSError as error:
            raise Harness(f"{row['id']}: {error}") from error
        argv = installed_args(row) if side == "rust" and installed else row["argv"]
        results[side] = run(command, row, folder, argv)
        if variant is not None and not covers(results[side], variant):
            raise Harness(f"{row['id']}: {side} did not exercise its report variant {variant}")
    return judge(row, results["python"], results.get("rust"), rules, installed)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dive", required=True)
    parser.add_argument("--exporter", required=True)
    checker = parser.add_mutually_exclusive_group()
    checker.add_argument("--rust", help="the Rust worker command; the row's arguments are appended")
    checker.add_argument("--installed", help="compare the public Rust CLI against the Python worker")
    parser.add_argument("--base", help="the commit whose compared rows must stay compared "
                                       "(default: where this branch left origin/main)")
    parser.add_argument("--row", action="append", default=[])
    parser.add_argument("--complete", action="store_true", help="require every report variant to have a compared row")
    parser.add_argument("--examples")
    parser.add_argument("--recomp")
    parser.add_argument("--work")
    args = parser.parse_args()
    try:
        corpus = compare.load_corpus()
        rows, rules = load_rows(corpus), load_rules()
        variants = {}
        if args.complete:
            if args.row or not args.rust:
                raise Harness("--complete requires both checkers and the full selection")
            variants = tomllib.loads((HERE / "report-variants.toml").read_text())
            for name, fields in variants.items():
                if name not in rows or not rows[name].get("compared", True) or not fields:
                    raise Harness(f"report variant {name} requires a compared row and expected fields")
        chosen = [rows[name] for name in args.row] if args.row else list(rows.values())

        if args.installed:
            if args.row and (blocked := sorted(set(args.row) & WORKER_ONLY.keys())):
                raise Harness(f"worker-only rows: {', '.join(blocked)}")
            for row in chosen:
                if row["id"] in WORKER_ONLY:
                    print(f"{row['id']}: worker-only ({WORKER_ONLY[row['id']]})")
            chosen = [row for row in chosen if row["id"] not in WORKER_ONLY]
        roots = dict(repo=REPO, examples=Path(args.examples) if args.examples else compare.examples_root(),
                     recomp=Path(args.recomp) if args.recomp else compare.recomp_root())
        tools = ["--dive", str(Path(args.dive).resolve()), "--exporter", str(Path(args.exporter).resolve())]
        python = [sys.executable, str(HERE.parent / "check.py"), *tools]
        rust = [*shlex.split(args.rust), *tools] if args.rust else None
        if args.installed:
            rust = [str(Path(args.installed).resolve())]
        status = compared = 0
        commit, base_rows = base_compared(args.base)
        for name in lowered(rows, base_rows):
            print(f"{name}: LOWERED ({commit[:12]} compares this row)", flush=True)
            status = 1
        with tempfile.TemporaryDirectory(prefix="dive-rows-") as scratch:
            for row in chosen:
                try:
                    result, detail = diff_row(row, corpus, roots, python, rust, rules, args.work or scratch,
                                              variants.get(row["id"]), installed=bool(args.installed))
                except Harness as error:
                    print(f"{row['id']}: FAILED: {error}", flush=True)
                    status = 2
                    continue
                print(f"{row['id']}: {result}" + (f" ({detail})" if detail else ""), flush=True)
                compared += result == "agree"
                if result in FAILING:
                    status = status or 1
        print(f"{len(chosen)} rows, {compared} agree" + ("" if compared else ": the checker is not ported"))
        return status
    except Harness as error:
        print(f"rowdiff: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
