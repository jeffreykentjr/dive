#!/usr/bin/env python3
"""Grade the fresh S7 latency and agent-loop records against their TLC peers."""

from collections import defaultdict
import json
from pathlib import Path
from statistics import median
import sys

# The latency and loop runners record the independent result checks per job.
LATENCY_FIXTURES = {
    "DieHard", "EWD840", "MCRealTimeHourClock", "MCLiveInternalMemory",
    "MCDisruptor_MPMC_liveliness", "MCLamportMutex",
}
LOOP_FIXTURES = {"DieHard", "EWD840", "MCRealTimeHourClock", "MCLiveInternalMemory"}
SAIL_PATHS = ("embedded", "execute", "serve", "mcp")
REPLAY_PATHS = SAIL_PATHS[1:]
LATENCY_PATHS = ("tlc", "dive", *SAIL_PATHS)
LOOP_PATHS = ("tlc", "dive", "execute", "serve", "mcp")
REPETITIONS = {1, 2, 3, 4, 5}


def read_rows(directory, part, label):
    return [json.loads(line) for line in (directory / f"s7-{part}-{label}.jsonl").read_text().splitlines()]


def grade(directory, label):
    latency = defaultdict(list)
    for row in read_rows(directory, "latency", label):
        latency[row["fixture"]].append(row)
    if set(latency) != LATENCY_FIXTURES:
        raise ValueError("latency fixture selection differs from S7")
    loop = read_rows(directory, "loop", label)
    failures = []

    def compare(name, paths, records, time_key):
        if len(records) != 5 or {row["rep"] for row in records} != REPETITIONS:
            raise ValueError(f"{name} does not have all five repetitions")
        times = {path: median(row[path][time_key] for row in records) for path in paths}
        if any(not 0 < value < float("inf") for value in times.values()):
            raise ValueError(f"{name} has an invalid median")
        # Dive CLI is reported as a comparator. The required speed result is
        # Sail with linked Dive against the fresh TLC sessions.
        for path in paths:
            if path not in ("tlc", "dive") and times[path] >= times["tlc"]:
                failures.append(f"{name}: {path} did not beat TLC")
        return times

    medians = {}
    for name, records in sorted(latency.items()):
        fixture = json.loads((directory / "fixtures" / name / "fixture.json").read_text())
        outcome = "holds" if fixture["golden"]["verdict"] == "success" else "refuted"
        for path in LATENCY_PATHS:
            for row in records:
                result = row[path]
                hit = result.get("cache_hit")
                if result["agrees"] is not True or hit or (path in REPLAY_PATHS and hit is not False):
                    failures.append(f"{name} repetition {row['rep']}: {path} disagreement or freshness unproved")
                elif path in SAIL_PATHS and result["outcome"] != outcome:
                    failures.append(f"{name} repetition {row['rep']}: {path} lacks the expected verdict")
        medians[name] = compare(name, LATENCY_PATHS, records, "wall_ms")

    for row in loop:
        if row["n"] != 100 or set(row["mix"]) != LOOP_FIXTURES:
            raise ValueError("loop fixture selection differs from S7")
        for path in LOOP_PATHS:
            result = row[path]
            if result["jobs"] != 100 or result["disagreements"] or result["cache_hits"]:
                failures.append(f"loop {row['rep']}: {path} incomplete, disagrees or reused a cached result")
    return {"latency_median_ms": medians,
            "loop_median_ms": compare("agent loop", LOOP_PATHS, loop, "total_ms"),
            "failures": failures}


if __name__ == "__main__":
    result = grade(Path(sys.argv[1]), sys.argv[2])
    print(json.dumps(result, indent=2))
    sys.exit(bool(result["failures"]))
