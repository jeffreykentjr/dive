#!/usr/bin/env python3
"""Grade the complete S7 run, with the timing gate on fresh latency and loops."""

from collections import defaultdict
import json
import math
from pathlib import Path
from statistics import median
import sys

LATENCY_FIXTURES = {
    "DieHard", "EWD840", "MCRealTimeHourClock", "MCLiveInternalMemory",
    "MCDisruptor_MPMC_liveliness", "MCLamportMutex",
}
LOOP_FIXTURES = {"DieHard", "EWD840", "MCRealTimeHourClock", "MCLiveInternalMemory"}
RATIO_FIXTURES = {
    "SlushSmall", "MCDisruptor_MPMC", "CoffeeCan1000Beans", "ElevatorLivenessMedium", "MCLamportMutex",
}
VALIDATIONS = ("DieHard-validate", "SlidingPuzzles-validate", "MCRealTimeHourClock-validate")
SAIL_PATHS = ("embedded", "execute", "serve", "mcp")
REPLAY_PATHS = SAIL_PATHS[1:]
LATENCY_PATHS = ("tlc", "dive", *SAIL_PATHS)
LOOP_PATHS = ("tlc", "dive", "execute", "serve", "mcp")
REPETITIONS = {1, 2, 3, 4, 5}
BUSY_DIAGNOSTICS = {
    "error[SAIL6201]: busy: runtime connection limit reached",
    "error[SAIL6201]: busy: SAIL6201: active execution limit reached",
}


def read_rows(directory, part, label):
    return [json.loads(line) for line in (directory / f"s7-{part}-{label}.jsonl").read_text().splitlines()]


def require_repetitions(rows, name):
    if len(rows) != 5 or {row["rep"] for row in rows} != REPETITIONS:
        raise ValueError(f"{name} does not have all five repetitions")


def per_fixture(directory, part, label, expected):
    groups = defaultdict(list)
    for row in read_rows(directory, part, label):
        groups[row["fixture"]].append(row)
    if set(groups) != expected:
        raise ValueError(f"{label} {part} fixture selection differs from S7")
    for name, rows in groups.items():
        require_repetitions(rows, f"{label} {part} {name}")
    return groups


def positive(value):
    return type(value) in (int, float) and math.isfinite(value) and value > 0


def grade(directory, label, replay=None):
    failures = []

    def compare(name, paths, records, time_key, fresh):
        times = {}
        for path in paths:
            samples = [row[path][time_key] for row in records]
            if not all(map(positive, samples)):
                raise ValueError(f"{name}: {path} has an invalid {time_key} sample")
            times[path] = median(samples)
        if fresh:
            for path in paths:
                if path not in ("tlc", "dive") and times[path] >= times["tlc"]:
                    failures.append(f"{name}: {path} did not beat TLC")
        return times

    def through(run, fresh):
        rows = read_rows(directory, "through", run)
        require_repetitions(rows, f"{run} throughput")
        for row in rows:
            if row["n"] != 100:
                raise ValueError(f"{run} throughput job count differs from S7")
            for path in ("tlc-c2", "serve-c2", "serve-c8"):
                result = row[path]
                counts = [result[key] for key in ("agreed", "busy", "disagreements")]
                diagnostics = result["busy_diagnostics"]
                if (result["jobs"] != 100 or any(type(n) is not int or n < 0 for n in counts)
                        or sum(counts) != 100 or result["disagreements"] != len(result["failures"])
                        or not diagnostics.keys() <= BUSY_DIAGNOSTICS
                        or any(type(n) is not int or n <= 0 for n in diagnostics.values())
                        or result["busy"] != sum(diagnostics.values())):
                    raise ValueError(f"{run} throughput {path} counts do not account for all jobs")
                if (result["disagreements"] or (path != "serve-c8" and result["busy"])
                        or not positive(result["total_ms"])
                        or (path != "serve-c8" and not positive(result.get("jobs_per_s")))
                        or (path != "tlc-c2" and not positive(result.get("daemon_hwm_kb")))
                        or (fresh and result.get("cache_hits", 0))):
                    failures.append(f"{run} throughput {row['rep']}: {path} disagrees or lacks evidence")

    def core(run, fresh):
        latency = per_fixture(directory, "latency", run, LATENCY_FIXTURES)
        loop = read_rows(directory, "loop", run)
        require_repetitions(loop, f"{run} agent loop")
        medians = {}
        for name, records in sorted(latency.items()):
            fixture = json.loads((directory / "fixtures" / name / "fixture.json").read_text())
            outcome = "holds" if fixture["golden"]["verdict"] == "success" else "refuted"
            for path in LATENCY_PATHS:
                for row in records:
                    result = row[path]
                    hit = result.get("cache_hit")
                    expected_hit = not fresh and path in ("serve", "mcp")
                    memory = {"tlc": "rss_kb", "dive": "rss_kb", "execute": "rss_kb",
                              "serve": "daemon_hwm_kb", "mcp": "daemon_hwm_kb"}.get(path)
                    if (result["agrees"] is not True
                            or (path in REPLAY_PATHS and hit is not expected_hit)
                            or (memory is not None and not positive(result.get(memory)))):
                        failures.append(f"{run} {name} repetition {row['rep']}: {path} disagrees or lacks evidence")
                    elif path in SAIL_PATHS and (result["outcome"] != outcome
                            or (outcome == "refuted" and result.get("trace_validated") is not True)):
                        failures.append(f"{run} {name} repetition {row['rep']}: {path} lacks the expected result")
            medians[name] = compare(f"{run} {name}", LATENCY_PATHS, records, "wall_ms", fresh)

        for row in loop:
            if row["n"] != 100 or len(row["mix"]) != 4 or set(row["mix"]) != LOOP_FIXTURES:
                raise ValueError(f"{run} agent loop fixture selection differs from S7")
            for path in LOOP_PATHS:
                result = row[path]
                hits = result["cache_hits"]
                if (result["jobs"] != 100 or result["disagreements"]
                        or not 0 <= hits <= 100 or (fresh and hits)
                        or (not fresh and path in REPLAY_PATHS and not hits)
                        or not all(positive(result[k]) for k in ("median_ms", "p90_ms", "max_ms"))
                        or (path in ("serve", "mcp") and not positive(result.get("daemon_hwm_kb")))):
                    failures.append(f"{run} loop {row['rep']}: {path} incomplete, disagrees or lacks evidence")
        through(run, fresh)
        return medians, compare(f"{run} agent loop", LOOP_PATHS, loop, "total_ms", fresh)

    latency, loop = core(label, True)
    first = read_rows(directory, "first", label)
    require_repetitions(first, f"{label} first-job control")
    for row in first:
        for path in ("first", "second"):
            result = row[path]
            if (row["fixture"] != "DieHard" or result["agrees"] is not True
                    or result["outcome"] != "refuted" or result["cache_hit"] is not False
                    or result.get("trace_validated") is not True or not positive(result["wall_ms"])
                    or not positive(result.get("rss_kb"))):
                failures.append(f"{label} first-job control {row['rep']}: {path} failed")

    only = read_rows(directory, "only", label)
    require_repetitions(only, f"{label} Sail-only controls")
    for row in only:
        bounded = row["bounded"]
        if (bounded["execution"] != "completed" or bounded["outcome"] != "stopped"
                or bounded["native_verdict"] != "stopped" or bounded["completion"] != "none"
                or bounded.get("stopped_resource") != "states"
                or bounded["distinct"] != 1_000_000 or not positive(bounded["wall_ms"])
                or not positive(bounded.get("rss_kb"))):
            failures.append(f"{label} Sail-only control {row['rep']}: state ceiling did not stop as specified")
        for name in VALIDATIONS:
            result = row[name]
            if (result["rc"] != 0 or result["execution"] != "completed" or result["outcome"] != "valid"
                    or not positive(result["wall_ms"]) or not positive(result.get("rss_kb"))):
                failures.append(f"{label} Sail-only control {row['rep']}: {name} failed")

    ratios = per_fixture(directory, "ratio", label, RATIO_FIXTURES)
    for name, rows in ratios.items():
        for row in rows:
            embedded, dive = row["embedded"], row["dive"]
            if (embedded["agrees"] is not True or dive["agrees"] is not True
                    or not positive(embedded["worker_body_ms"]) or not positive(dive["wall_ms"])):
                failures.append(f"{label} worker-body ratio {name} repetition {row['rep']}: disagreement")

    result = {"latency_median_ms": latency, "loop_median_ms": loop, "failures": failures}
    if replay is not None:
        core(replay, False)
        result["replay_label"] = replay
    return result


if __name__ == "__main__":
    result = grade(Path(sys.argv[1]), *sys.argv[2:])
    print(json.dumps(result, indent=2))
    sys.exit(bool(result["failures"]))
