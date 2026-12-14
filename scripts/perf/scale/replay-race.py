#!/usr/bin/env python3
"""Race dive-bdd against Python/CUDD on symbolic replay fixtures and write one JSON summary.

    replay-race.py FIXTURE-DIRECTORY SUMMARY.json

FIXTURE-DIRECTORY holds RUNG.json fixtures written by replay-fixtures.py. Runs
one process at a time, pinned with taskset under `/usr/bin/time`: the best of
three runs when the first takes under a minute, otherwise a single run. The
summary is a `dive-symbolic-replay-race-v1` document: per rung and engine the
best wall time, every wall time, the peak resident memory, whether every run
reproduced the fixture's expected results and, beside a `cudd` row, the
ratios against it; plus the fixture digests, the source commit and the host.

Environment:
  RUNGS       rungs to run (default: the headline ladder in DEFAULT_RUNGS)
  ENGINES     engines to run (default "native"). An engine is
                cudd             scripts/perf/scale/replay_reference.py --follow
                cudd-drop        the same with --drop-layers
                native           the Rust replay with --follow --cluster NODES
                native-plain     the Rust replay with --follow alone: the
                                 fixture's schedule operation for operation
                native-drop      native with --layers drop
                native-tN        native with --threads N (suffixes combine)
  CPUS        comma-separated CPUs to pin to (default 2,3,4,5,6,7,8,9); a run
              on N threads gets the first N. List one CPU per core.
  CLUSTER     node limit of BddManager::cluster (default 10000)
  MEMORY_MAX  cgroup memory cap per run (default 24G); needs `systemd-run
              --user`, otherwise runs are uncapped and the summary says so
  SLICE       systemd slice for the runs (optional)
  WORK        directory for per-run output (default target/replay-race/work);
              a run whose output is already there is not repeated
  PY          Python with dd==0.6.0 for the CUDD engines (default python3)
  REPLAY      the replay example (default target/release/examples/replay,
              built when missing)
  SUMMARIZE   when set, run nothing: summarize the runs WORK already holds,
              so that passes over different engines share one summary
  NOTE        free text stored in the summary, such as how busy the host was

Exits 0 when every row reproduced its expected results, 1 when one did not or
a fixture is missing, and 2 on a usage error or an unknown engine.
"""

from __future__ import annotations

import datetime
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
from collections.abc import Callable, Mapping, Sequence
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_RUNGS = ("kvs-medium kvs-small kvs-large kvs-2tx-7 kvs-3tx-4 tcommit-64 tcommit-128 tcommit-160 "
                 "ewd998-3 ewd998-4 emergency-f3 emergency-full emergency-local-1")
LONG_RUN = 60.0


class Usage(Exception):
    pass


class Settings:
    def __init__(self, env: Mapping[str, str]) -> None:
        self.rungs = (env.get("RUNGS") or DEFAULT_RUNGS).split()
        self.engines = (env.get("ENGINES") or "native").split()
        self.cpus = env.get("CPUS") or "2,3,4,5,6,7,8,9"
        self.cluster = env.get("CLUSTER") or "10000"
        self.memory_max = env.get("MEMORY_MAX") or "24G"
        self.work = Path(os.path.abspath(env.get("WORK") or ROOT / "target/replay-race/work"))
        self.py = env.get("PY") or "python3"
        self.replay = env.get("REPLAY") or str(ROOT / "target/release/examples/replay")
        self.slice = env.get("SLICE") or ""
        self.summarize = bool(env.get("SUMMARIZE"))
        self.note = env.get("NOTE", "")


def command_for(engine: str, fixture: Path, settings: Settings) -> tuple[list[str], str]:
    """The command of one engine on one fixture, and the CPUs it is pinned to."""
    reference = str(ROOT / "scripts/perf/scale/replay_reference.py")
    threads = 1
    if engine == "cudd":
        command = [settings.py, reference, str(fixture), "--follow"]
    elif engine == "cudd-drop":
        command = [settings.py, reference, str(fixture), "--follow", "--drop-layers"]
    else:
        name = engine.split("-", 1)[0]
        if name != "native":
            raise Usage(f"unknown engine {engine}")
        rest = engine[len(name):]
        command = [settings.replay, str(fixture), "--backend", name, "--follow"]
        if "-plain" not in rest:
            command += ["--cluster", settings.cluster]
        if "-drop" in rest:
            command += ["--layers", "drop"]
        found = re.search(r"-t([0-9]+)", rest)
        if found:
            threads = int(found.group(1))
            command += ["--threads", str(threads)]
    return command, ",".join(settings.cpus.split(",")[:threads])


def memory_cap(settings: Settings, run: Callable) -> list[str] | None:
    """The systemd-run prefix that caps a run's memory, or None when it is unavailable."""
    try:
        ok = run(["systemd-run", "--user", "--scope", "-q", "true"], stdout=subprocess.DEVNULL,
                 stderr=subprocess.DEVNULL).returncode == 0
    except OSError:
        ok = False
    if not ok:
        return None
    cap = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={settings.memory_max}", "-p", "MemorySwapMax=0"]
    if settings.slice:
        cap.append(f"--slice={settings.slice}")
    return cap + ["--"]


def wall_of(time_line: str) -> float:
    try:
        return float(time_line.split()[0])
    except (IndexError, ValueError):
        return 0.0


def race(fixtures: Path, settings: Settings, cap: list[str] | None, run: Callable = subprocess.run) -> None:
    """Run every rung and engine that WORK does not already hold."""
    for rung in settings.rungs:
        fixture = fixtures / f"{rung}.json"
        if not fixture.is_file():
            raise FileNotFoundError(f"missing {fixture}")
    for rung in settings.rungs:
        fixture = fixtures / f"{rung}.json"
        (settings.work / rung).mkdir(parents=True, exist_ok=True)
        for engine in settings.engines:
            command, pinned = command_for(engine, fixture, settings)
            for number in (1, 2, 3):
                out = settings.work / rung / f"{engine}.{number}"
                times = out.with_name(out.name + ".time")
                if not (times.is_file() and times.stat().st_size > 0):
                    if settings.summarize:
                        break
                    partial = out.with_name(out.name + ".time.partial")
                    argv = [*(cap or []), "taskset", "-c", pinned, "/usr/bin/time", "-f", "%e %M", "-o", str(partial), *command]
                    with open(out.with_name(out.name + ".json"), "wb") as stdout, open(out.with_name(out.name + ".err"), "wb") as stderr:
                        try:
                            run(argv, stdout=stdout, stderr=stderr, env={**os.environ, "LC_ALL": "C"})
                        except OSError as error:
                            stderr.write(f"{error}\n".encode())
                    # /usr/bin/time writes an exit-status line first when the run failed.
                    lines = partial.read_text(encoding="utf-8").splitlines() if partial.exists() else []
                    times.write_text((lines[-1] + "\n") if lines else "", encoding="utf-8")
                    partial.unlink(missing_ok=True)
                line = times.read_text(encoding="utf-8").strip()
                print(f"{rung} {engine} {number} {line}", file=sys.stderr)
                if wall_of(line) >= LONG_RUN:
                    break


def output(*command: str) -> str:
    try:
        return subprocess.run(command, capture_output=True, text=True, cwd=ROOT).stdout.strip()
    except OSError:
        return ""


def cpu_model() -> str:
    try:
        with open("/proc/cpuinfo", encoding="ascii", errors="replace") as file:
            for line in file:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return ""


def rows_of(settings: Settings) -> list[dict]:
    rows = []
    for rung in settings.rungs:
        reference = None
        for engine in settings.engines:
            runs = []
            for path in sorted((settings.work / rung).glob(engine + ".[0-9].time")):
                fields = path.read_text().split()
                if len(fields) < 2:
                    continue
                try:
                    report = json.loads(path.with_suffix(".json").read_text())
                except (OSError, ValueError):
                    report = {}
                runs.append((float(fields[0]), int(fields[1]), report))
            if not runs:
                continue
            wall, _, report = min(runs, key=lambda item: item[0])
            row = dict(
                rung=rung, engine=engine, runs=len(runs), wall_s=wall, walls_s=[item[0] for item in runs],
                peak_rss_kib=max(item[1] for item in runs),
                matches_expected=all(item[2].get("matches_expected") is True for item in runs),
                fixpoint_s=round(report.get("fixpoint_seconds", 0), 3), count_s=round(report.get("count_seconds", 0), 3),
                peak_nodes=report.get("peak_nodes", report.get("cudd_peak_live_nodes")), gc_runs=report.get("gc_runs"),
                distinct=str(report.get("distinct")), generated=str(report.get("generated")), depth=report.get("depth"),
            )
            if "image_seconds" in report:
                row["image_s"] = round(report["image_seconds"], 3)
            if engine == "cudd":
                reference = row
            elif reference:
                row["wall_vs_cudd"] = round(wall / reference["wall_s"], 3)
                row["rss_vs_cudd"] = round(row["peak_rss_kib"] / reference["peak_rss_kib"], 3)
                row["same_counts_as_cudd"] = all(row[key] == reference[key] for key in ("distinct", "generated", "depth"))
            rows.append(row)
    return rows


def document(fixtures: Path, settings: Settings, capped: bool) -> dict:
    return dict(
        schema="dive-symbolic-replay-race-v1",
        date=datetime.date.today().isoformat(),
        issue="https://github.com/jeffreykentjr/dive/issues/1408",
        note=settings.note,
        source=dict(commit=output("git", "rev-parse", "HEAD"),
                    dirty=bool(output("git", "status", "--porcelain", "--untracked-files=no"))),
        host=dict(cpu=cpu_model(), logical_cpus=os.cpu_count(), kernel=platform.release(), rustc=output("rustc", "--version")),
        method=dict(
            script="scripts/perf/scale/replay-race.py",
            pinned_cpus=settings.cpus,
            memory_max=settings.memory_max if capped else None,
            cluster_nodes=int(settings.cluster),
            selection="best wall of three runs when the first is under 60 s, otherwise one run",
            wall="whole process, /usr/bin/time; fixpoint_s and count_s are the replay's own timers",
            peak_rss="largest /usr/bin/time maximum resident set over the runs",
            peak_nodes="Rust: decision nodes held, garbage included, summed over image workers; CUDD: peak live nodes",
        ),
        fixtures={rung: hashlib.sha256((fixtures / f"{rung}.json").read_bytes()).hexdigest() for rung in settings.rungs},
        rows=rows_of(settings),
    )


def main(argv: Sequence[str] | None = None, run: Callable = subprocess.run) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args[:1] in (["-h"], ["--help"]):
        print(__doc__)
        return 0
    if len(args) != 2:
        print("usage: replay-race.py FIXTURE-DIRECTORY SUMMARY.json", file=sys.stderr)
        return 2
    settings = Settings(os.environ)
    try:
        fixtures = Path(args[0]).resolve(strict=True)
        summary = Path(os.path.abspath(args[1]))
        for engine in settings.engines:
            command_for(engine, fixtures / "x.json", settings)
        if any(not e.startswith("cudd") for e in settings.engines) and not os.access(settings.replay, os.X_OK):
            built = run(["cargo", "build", "--release", "--locked", "-p", "dive-bdd", "--example", "replay"],
                        cwd=ROOT, env={**os.environ, "CARGO_TARGET_DIR": "target"})
            if built.returncode != 0:
                print("replay-race: building the replay example failed", file=sys.stderr)
                return 1
        cap = memory_cap(settings, run)
        if cap is None:
            print("systemd-run --user is unavailable: runs are not memory-capped", file=sys.stderr)
        race(fixtures, settings, cap, run)
        summary.parent.mkdir(parents=True, exist_ok=True)
        result = document(fixtures, settings, cap is not None)
    except Usage as error:
        print(error, file=sys.stderr)
        return 2
    except OSError as error:
        print(f"replay-race: {error}", file=sys.stderr)
        return 1
    summary.write_text(json.dumps(result, indent=1) + "\n")
    failed = [f"{row['rung']} {row['engine']}" for row in result["rows"] if not row["matches_expected"]]
    if failed:
        print("did not reproduce the expected results: " + ", ".join(failed), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
