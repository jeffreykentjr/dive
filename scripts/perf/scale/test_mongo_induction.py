"""Compare the named-induction CLI with the published I3DP MongoDB proof."""

import json
import os
from pathlib import Path
import subprocess
import tempfile

from certify_reconfiguration import MODEL, PINS, ensure, sha, write_input


REPO = Path(__file__).resolve().parents[3]
RECORD = REPO / "conformance/reports/perf/2026-11-22-mongo-reconfiguration-induction.json"


def check(dive, directory, expected):
    command = [
        dive, "check", "ProofTrial.tla", "--config", "ProofTrial.cfg",
        "--strategy", "symbolic", "--prove-inductive", "--type-invariant", "Layout",
        "--candidate", "IndAuto", "--property", "Safety", "--output", "json",
        "--max-memory", "4g", "--time-limit", "120s",
    ]
    run = subprocess.run(command, cwd=directory, text=True, capture_output=True, timeout=135)
    ensure(run.returncode == expected, (run.returncode, run.stdout[-800:], run.stderr[-800:]))
    return json.loads(run.stdout)


def main():
    source = Path(os.environ["I3DP"])
    dive = Path(os.environ.get("DIVE_BIN", REPO / "target/release/dive")).resolve()
    ensure(all(sha(source / name) == pin for name, pin in PINS.items()), "source pin mismatch")
    settings = json.loads((source / (MODEL + ".config.json")).read_text())
    expected = {row["servers"]: row["proof"] for row in json.loads(RECORD.read_text())["rows"]}
    for size in (2, 3):
        with tempfile.TemporaryDirectory() as fresh:
            directory = Path(fresh)
            model, _ = write_input(source, settings, directory, size)
            row = check(dive, directory, 0)
            ensure(row["verdict"] == "inductive-safety" and row["property_proved"] is True, row)
            for field in ("format", "layout", "property", "candidate", "clauses",
                          "initial_valuations", "admitted_valuations", "actions"):
                ensure(row["proof"][field] == expected[size][field], (size, field, row["proof"]))
            print(size, "servers proved", row["proof"]["admitted_valuations"], "valuations")
            if size == 3:
                guard = r"/\ currentTerm[i] < term"
                text = model.read_text()
                ensure(text.count(guard) == 1, "missing or ambiguous voting guard")
                model.write_text(text.replace(guard, r"/\ TRUE"))
                failure = check(dive, directory, 3)
                ensure(failure["verdict"] == "induction-inconclusive"
                       and failure["property_proved"] is False
                       and failure["obligation"] == "consecution"
                       and failure["failed_predicate"] == "Safety"
                       and failure["action"] == "BecomeLeaderAction"
                       and len(failure["states"]) == 2
                       and failure["witness_validated"] is True, failure)
                print("guard mutant", failure["action"], "step validated")


if __name__ == "__main__":
    main()
