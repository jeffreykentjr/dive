#!/usr/bin/env python3
"""Check the two `dive check` reports of smoke-release-archive.py.

Writes the counterexample trace of the violation report to TRACE.
"""

import json
import sys


def main() -> int:
    success_path, violation_path, trace_path = sys.argv[1:]
    with open(success_path, encoding="utf-8") as file:
        success = json.load(file)
    with open(violation_path, encoding="utf-8") as file:
        violation = json.load(file)
    statistics = success.get("statistics") or {}
    actual = (success.get("verdict"), success.get("engine"), statistics.get("distinct"), statistics.get("generated"))
    if actual != ("success", "core", 5, 6):
        sys.exit(f"smoke: Counter gave {actual}")
    found = (violation.get("verdict"), violation.get("property"))
    if found != ("invariant-violation", "StrictBound"):
        sys.exit(f"smoke: CounterViolation gave {found}")
    with open(trace_path, "w", encoding="utf-8") as file:
        json.dump(violation["counterexample"]["trace"], file)
    return 0


if __name__ == "__main__":
    sys.exit(main())
