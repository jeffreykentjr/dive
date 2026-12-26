"""Compare the original EWD998 specification on the symbolic CLI with pinned TLC."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


REPO = Path(__file__).resolve().parents[3]
RECORD = REPO / "conformance/reports/perf/2026-11-21-ewd998-fair-ring.json"


def verify(data, digest, name):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"source pin mismatch for {name}")
    return data


def check(dive, directory, config, expected):
    nodes = expected["nodes"]
    trial = config.replace(b"N = 4", f"N = {nodes}".encode())
    verify(trial, expected["cfg_sha256"], f"{nodes}-node trial")
    (directory / "EWD998.cfg").write_bytes(trial)
    command = [
        dive, "check", "EWD998.tla", "--strategy", "symbolic",
        "--output", "json", "--workers", "1", "--max-memory", "4g", "--time-limit", "120s",
    ]
    run = subprocess.run(command, cwd=directory, text=True, capture_output=True, timeout=135)
    if run.returncode:
        raise ValueError((nodes, run.returncode, run.stdout[-800:], run.stderr[-800:]))
    row = json.loads(run.stdout)
    if (row["verdict"] != "success"
            or row["invariants"] != ["TerminationDetection", "Inv", "TypeOK"]
            or row["temporal_properties"] != ["Liveness", "TDSpec"]
            or any(row[key] != expected["statistics"][key]
                   for key in ("generated", "distinct", "depth"))):
        raise ValueError((nodes, row))
    print(nodes, "nodes", row["generated"], "generated", row["distinct"], "distinct")


def main():
    dive = Path(os.environ.get("DIVE_BIN", REPO / "target/release/dive")).resolve()
    source = Path(os.environ["EWD998"])
    modules = Path(os.environ["COMMUNITY_MODULES"])
    record = json.loads(RECORD.read_text())
    with tempfile.TemporaryDirectory() as fresh:
        directory = Path(fresh)
        for name, pin in record["source_sha256"].items():
            original = (modules if name == "Functions.tla" else source) / name
            (directory / name).write_bytes(verify(original.read_bytes(), pin, name))
        config = (directory / "EWD998.cfg").read_bytes()
        trials = {case["nodes"]: case for case in record["explicit"]}
        for size in (2, 3):
            check(dive, directory, config, trials[size])


if __name__ == "__main__":
    main()
