#!/usr/bin/env python3
"""Grade the `dive check --strategy` engines against the committed TLC goldens.

Run on a build host, never in CI. From the repository root:

    python3 scripts/symbolic-lane.py run --out EMPTY_DIR [--strategy NAME]...

builds release `dive` and the harness, fetches the oracle and corpora, runs
`dive-conformance run --impl dive:<strategy>` over every corpus that has TLC
model goldens (at one worker), and writes DIR/record.json. To rebuild the
record from reports already on disk:

    python3 scripts/symbolic-lane.py summarize DIR/*/*.json --record FILE --sha SHA

The record holds, per strategy, the outcome totals, every disagreement, every
registered divergence, the timeouts and the refusal reasons ranked by models
affected. A refusal is never counted as agreement. Exit status: 0 when the
record was written (disagreements are its content), 1 when a run produced no
report, 2 on a usage error.
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import subprocess
import sys
from collections.abc import Iterable, Sequence
from pathlib import Path

STRATEGIES = ("symbolic", "symbolic-path", "compiled", "auto")
RECORD_LIMIT = 100_000
EXAMPLES = 3
NOT_GRADED = "not graded: "


def reason_class(detail: str) -> str:
    """A refusal reason with its names, paths, positions and numbers removed."""
    text = " ".join(detail.split())
    text = re.sub(r"^dive: auto selected Core \((.*?)\): ", r"auto to Core: ", text)
    text = re.sub(r"`[^`]*`|'[^']*'|\"[^\"]*\"", "_", text)
    text = re.sub(r"(?:\$CWD|/)[\w$./-]+", "_", text)
    text = re.sub(r"\b\d+(?::\d+)*(?:-\d+(?::\d+)*)?\b", "N", text)
    return text[:160]


def clip(text: str | None, limit: int = 240) -> str:
    """`text` on one line, cut to `limit` characters."""
    line = " ".join((text or "").split())
    return line if len(line) <= limit else line[: limit - 3] + "..."


def graded(model: dict) -> bool:
    """Whether the model has a golden and asks this implementation a question."""
    return (
        model.get("golden_verdict") is not None
        and model["outcome"] != "out-of-scope"
        and not (model.get("detail") or "").startswith(NOT_GRADED)
    )


def answered_by(model: dict) -> str:
    """Which engine answered an `auto` model."""
    if any(run.get("engine") == "core" for run in model["runs"]):
        return "core fallback"
    found = re.match(r"strategy ([\w-]+)", model.get("detail") or "")
    return found[1] if found else "finite strategy"


def summarize(report: dict) -> dict:
    """The record entry of one harness report."""
    models = [m for m in report["models"] if graded(m)]
    totals = collections.Counter(m["outcome"] for m in models)
    refusals: dict[str, list[str]] = collections.defaultdict(list)
    disagreements, divergences, timeouts, agreed_violations = [], [], [], 0
    for model in models:
        name = f"{model['corpus']}:{model['model']}"
        outcome = model["outcome"]
        if outcome == "unsupported":
            refusals[reason_class(model.get("detail") or "")].append(name)
        elif outcome == "timeout":
            timeouts.append(name)
        elif outcome == "expected-divergence":
            divergences.append({"model": name, "why": clip(model.get("detail"))})
        elif outcome == "agree":
            agreed_violations += model["golden_verdict"] != "success"
        else:
            run = next((r for r in model["runs"] if r["outcome"] == outcome), {})
            disagreements.append(
                {
                    "model": name,
                    "outcome": outcome,
                    "golden": model["golden_verdict"],
                    "diffs": {
                        d["field"]: [d["expected"], d["actual"]] for d in run.get("diffs", [])
                    },
                    "why": clip(model.get("detail")),
                }
            )
    ranked = sorted(refusals.items(), key=lambda item: (-len(item[1]), item[0]))
    skipped = collections.Counter(
        "no golden" if m.get("golden_verdict") is None
        else "out of scope" if m["outcome"] == "out-of-scope"
        else "not an exhaustive model"
        for m in report["models"] if not graded(m)
    )
    entry: dict = {}
    if report["implementation"] == "dive:symbolic-path":
        entry["agreement_is"] = "bounded: paths up to the golden's depth or counterexample length"
    if report["implementation"] == "dive:auto":
        entry["agree_answered_by"] = dict(sorted(collections.Counter(
            answered_by(m) for m in models if m["outcome"] in ("agree", "expected-divergence")
        ).items()))
        entry["core_fallbacks_are_graded"] = "from a second run with --seed 0 --fp 0"
    return {
        **entry,
        "ungraded": dict(sorted(skipped.items())),
        "models": len(models),
        "totals": dict(sorted(totals.items())),
        "examples_totals": dict(
            sorted(collections.Counter(m["outcome"] for m in models if m["corpus"] == "examples").items())
        ),
        "agreed_non_success": agreed_violations,
        "disagreements": disagreements,
        "expected_divergences": divergences,
        "timeouts": timeouts,
        "refusals": [
            {
                "reason": reason,
                "models": len(names),
                "in_examples_corpus": sum(n.startswith("examples:") for n in names),
                "such_as": sorted(names, key=lambda n: not n.startswith("examples:"))[:EXAMPLES],
            }
            for reason, names in ranked
        ],
    }


def merge(reports: Iterable[dict]) -> list[dict]:
    """One report per strategy from reports that each cover some corpora."""
    merged: dict[str, dict] = {}
    for report in reports:
        name = report["implementation"]
        if name not in merged:
            merged[name] = {**report, "models": [], "corpora": []}
        whole = merged[name]
        if whole["golden_oracle"] != report["golden_oracle"]:
            raise SystemExit(f"{name}: reports use different golden oracles")
        whole["models"] = whole["models"] + report["models"]
        whole["corpora"] = whole["corpora"] + report["corpora"]
    for whole in merged.values():
        keys = [(m["corpus"], m["model"]) for m in whole["models"]]
        if len(keys) != len(set(keys)):
            raise SystemExit(f"{whole['implementation']}: a model is in two reports")
    return list(merged.values())


def record(reports: Iterable[dict], sha: str) -> dict:
    """The record of several reports, one per strategy, measured at `sha`."""
    result: dict = {"head": sha, "strategies": {}}
    for report in merge(reports):
        name = report["implementation"].removeprefix("dive:")
        result["golden_oracle"] = report["golden_oracle"]
        result["dive"] = (report.get("implementation_dive") or {}).get("version")
        result["corpora"] = len(report["corpora"])
        result["settings"] = "workers 1, default profile"
        result["strategies"][name] = summarize(report)
    return result


def dump(value: dict) -> str:
    """Compact, stable JSON with one list item per line."""
    text = json.dumps(value, indent=1, sort_keys=False)
    if len(text) <= RECORD_LIMIT:
        return text + "\n"
    return json.dumps(value, separators=(",", ":")) + "\n"


def write_record(paths: Sequence[Path], target: Path, sha: str) -> None:
    """Summarize the reports at `paths` into `target`."""
    reports = [json.loads(p.read_text(encoding="utf-8")) for p in paths]
    reports = [r for r in reports if str(r.get("implementation", "")).startswith("dive:")]
    if not reports:
        raise SystemExit("no strategy report among the inputs")
    text = dump(record(reports, sha))
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    if len(text) > RECORD_LIMIT:
        print(f"warning: {target} is {len(text)} bytes, over the {RECORD_LIMIT} limit")


def golden_corpora(root: Path, oracle: str) -> list[str]:
    """Corpus ids with at least one model golden of `oracle`."""
    base = root / "conformance" / "golden" / oracle
    return sorted(p.name for p in base.iterdir() if p.is_dir() and any(p.rglob("*.cfg.json")))


def run(args: argparse.Namespace) -> int:
    """Build, fetch, run every strategy and write the record."""
    if args.out.exists() and any(args.out.iterdir()):
        print(f"--out {args.out} is not empty", file=sys.stderr)
        return 2
    root = Path.cwd()
    sha = args.sha or subprocess.run(
        ["git", "rev-parse", "HEAD"], check=True, capture_output=True, text=True
    ).stdout.strip()
    harness = root / "target" / "release" / "dive-conformance"
    subprocess.run(
        ["cargo", "build", "--release", "--locked", "-p", "dive-cli", "-p", "dive-conformance"],
        check=True,
    )
    goldens = root / "conformance" / "golden"
    oracle = args.oracle or max(p.name for p in goldens.glob("tlc-2*"))
    corpora = args.corpus or golden_corpora(root, oracle)
    subprocess.run([harness, "oracle", "fetch"], check=True)
    for corpus in corpora:
        subprocess.run([harness, "corpus", "fetch", "--corpus", corpus], check=True)
    select = [item for corpus in corpora for item in ("--corpus", corpus)]
    for pattern in args.filter:
        select += ["--filter", pattern]
    reports, failed = [], False
    for strategy in args.strategy or STRATEGIES:
        out = args.out / strategy
        out.mkdir(parents=True, exist_ok=True)
        command = [harness, "run", "--impl", f"dive:{strategy}", "--tier", "all", "--no-sany",
                   "--no-summary", "--report-dir", out, "--tlc-budgets", "--budget-cap",
                   str(args.budget_cap), "--jobs", str(args.jobs), "--xmx", args.memory, *select]
        with (out / "run.log").open("w", encoding="utf-8") as log:
            status = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT).returncode
        found = sorted(out.glob("*.json"))
        print(f"{strategy}: harness exit {status}, {len(found)} report(s)")
        failed |= status not in (0, 1) or not found
        reports += found[-1:]
    if reports:
        write_record(reports, args.out / "record.json", sha)
    return int(failed)


def main(argv: Sequence[str] | None = None) -> int:
    """Parse the command line and dispatch."""
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    commands = parser.add_subparsers(dest="command", required=True)
    running = commands.add_parser("run", help="run the strategies and write the record")
    running.add_argument("--out", type=Path, required=True)
    running.add_argument("--strategy", action="append", choices=STRATEGIES)
    running.add_argument("--corpus", action="append", help="default: all with model goldens")
    running.add_argument("--filter", action="append", default=[])
    running.add_argument("--oracle")
    running.add_argument("--sha", help="commit being measured (default: git HEAD)")
    running.add_argument("--budget-cap", type=int, default=300, help="seconds per model")
    running.add_argument("--jobs", type=int, default=5)
    running.add_argument("--memory", default="8g", help="memory budget per model")
    summarizing = commands.add_parser("summarize", help="write the record from reports")
    summarizing.add_argument("reports", type=Path, nargs="+")
    summarizing.add_argument("--record", type=Path, required=True)
    summarizing.add_argument("--sha", required=True, help="commit the reports measured")
    args = parser.parse_args(argv)
    if args.command == "run":
        return run(args)
    write_record(args.reports, args.record, args.sha)
    return 0


if __name__ == "__main__":
    sys.exit(main())
