#!/usr/bin/env python3
"""Run the packaged compiled CLI through success, refusal, replay and budget stops.

The compiled strategy exits as Core does for each outcome (ADR 0173): 12 for an
invariant violation, 11 for a deadlock, 3 for a refusal and 5 for a stop.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


INVARIANT, DEADLOCK, STOPPED = 12, 11, 5


def check(command, status=0, **kwargs):
    """Run ``command``; require ``status``, or ``status[verdict]`` when it maps verdicts to statuses."""
    result = subprocess.run(command, text=True, capture_output=True, check=False, timeout=30, **kwargs)
    want = status[json.loads(result.stdout)["verdict"]] if isinstance(status, dict) else status
    assert result.returncode == want, (result.returncode, result.stdout, result.stderr)
    if "--strategy=compiled" in command:
        assert not result.stderr, result.stderr
    return json.loads(result.stdout)


def check_wide(root, dive):
    module = root / "WideReceipts.tla"
    module.write_text(r'''---- MODULE WideReceipts ----
EXTENDS TLC
CONSTANT IDs
VARIABLE got
Tokens == {"red", "blue", "a", "b", "c", "d", "e", "f", "g", "h", "i", "j"}
TypeInvariant == got \in [IDs -> SUBSET Tokens]
OnlyRed == \A id \in IDs : got[id] \subseteq {"red"}
OnlyBlue == \A id \in IDs : got[id] \subseteq {"blue"}
OnlyColors == \A id \in IDs : got[id] \subseteq {"red", "blue"}
SomeEmpty == \E id \in IDs : got[id] = {}
Never == \E id \in IDs : got[id] = {"red"} /\ got[id] = {"blue"}
Symmetric == Permutations(IDs)
Init == got = [id \in IDs |-> {}]
Receive(token) == \E id \in IDs :
    /\ got[id] = {}
    /\ got' = [got EXCEPT ![id] = {token}]
Next == \/ Receive("red")
        \/ Receive("red")
        \/ UNCHANGED got
NextBad == \/ Next
           \/ Receive("blue")
Mixed == \/ /\ \A id \in IDs : got[id] = {}
            /\ Receive("red")
         \/ /\ \A id \in IDs : got[id] = {}
            /\ Receive("blue")
         \/ /\ ~(\A id \in IDs : got[id] /= {"red"})
            /\ Receive("a")
====
''')
    cfg = module.with_suffix(".cfg")
    base = 'CONSTANT IDs = {p1, p2, p3}\nINIT Init\nINVARIANT TypeInvariant\nSYMMETRY Symmetric\n'
    compiled = [dive, "check", module, "--strategy=compiled", "--output", "json"]
    core = [dive, "check", module, "--compat=tlc", "--store", "exact", "--seed", "0", "--fp", "0",
            "--workers", "1", "--output", "json"]
    cfg.write_text(base + 'NEXT Next\nINVARIANT OnlyRed\n')
    row = check([*compiled, "--workers", "8"])
    assert row["state_bits"] == 36 and row["membership_bits"] == 4
    ordinary = check(core)["statistics"]
    keys = ("initial_generated", "distinct", "generated", "depth", "left_on_queue")
    assert tuple(row[k] for k in keys) == tuple(ordinary[k] for k in keys) == (1, 4, 17, 4, 0)

    # Blue is excluded by the lane projection, as is the initial row if
    # the invariant is identically false. Both findings must survive ranking.
    for next_op, invariant, depth, ranks in (("NextBad", "OnlyRed", 2, 4),
                                            ("Next", "OnlyBlue", 2, 4),
                                            ("Next", "Never", 1, 0)):
        cfg.write_text(base + f'NEXT {next_op}\nINVARIANT {invariant}\n')
        row = check(compiled, INVARIANT)
        assert row["trace_validated"] and row["ending"]["name"] == invariant
        assert row["witness_strategy"] == "compiled"
        assert row["depth"] == depth and row["membership_bits"] == ranks

    # Each lane of the final row has a rank, but the combination still
    # violates the cross-lane predicate.
    cfg.write_text(base + 'NEXT Next\nINVARIANT OnlyRed\nINVARIANT SomeEmpty\n')
    row = check(compiled, INVARIANT)
    assert row["trace_validated"] and row["ending"]["name"] == "SomeEmpty" and row["depth"] == 4
    assert row["witness_strategy"] == "compiled"
    parallel = check([*compiled, "--workers", "8"], INVARIANT)
    assert row["trace"] == parallel["trace"]

    # Two different property names occur on the same first failing layer.
    cfg.write_text(base + 'NEXT NextBad\nINVARIANT OnlyRed\nINVARIANT OnlyBlue\n')
    row = check(compiled, INVARIANT)
    assert row["trace_validated"] and row["witness_strategy"] == "core" and row["depth"] == 2
    assert row["ending"] == check([*core, "--exit-codes", "native"], 10)["counterexample"]["trace"]["ending"]

    # The same expansion wave can expose a deadlock and a bad successor.
    cfg.write_text(base + 'NEXT Mixed\nINVARIANT OnlyColors\n')
    row = check(compiled, {"deadlock": DEADLOCK, "invariant-violation": INVARIANT})
    assert row["trace_validated"] and row["witness_strategy"] == "core"
    assert (row["verdict"], row["depth"]) in (("deadlock", 2), ("invariant-violation", 3))

    cfg.write_text(base.replace('SYMMETRY Symmetric\n', '') + 'NEXT Next\nINVARIANT OnlyRed\n')
    row = check(compiled)
    ordinary = check(core)["statistics"]
    assert row["membership_bits"] == 0
    assert tuple(row[k] for k in keys) == tuple(ordinary[k] for k in keys)


def run(root, dive, native):
    check_wide(root, dive)
    module = root / "Receipts.tla"
    module.write_text(r'''---- MODULE Receipts ----
CONSTANT IDs
VARIABLE got
TypeInvariant == got \subseteq IDs
Init == got = {}
Receive == \E i \in IDs \ got : got' = got \union {i}
Next == \/ Receive
        \/ Receive
        \/ UNCHANGED got
Empty == got = {}
DeadEnd == Receive
Restricted == got = {}
====
''')
    cfg = module.with_suffix(".cfg")
    base = 'CONSTANT IDs = {red, green, blue}\nINIT Init\nINVARIANT TypeInvariant\n'
    cfg.write_text(base + 'NEXT Next\n')
    compiled = [dive, "check", module, "--strategy=compiled", "--output", "json"]
    core = [dive, "check", module, "--compat=tlc", "--store", "exact", "--seed", "0", "--fp", "0",
            "--workers", "1", "--output", "json"]
    ordinary = check(core)["statistics"]
    keys = ("initial_generated", "distinct", "generated", "depth", "left_on_queue")
    for workers in (1, 8):
        row = check([*compiled, "--workers", str(workers)])
        assert row["verdict"] == "success" and row["workers_requested"] == workers
        assert tuple(row[key] for key in keys) == tuple(ordinary[key] for key in keys) == (1, 8, 33, 4, 0)
    cfg.write_text(base + 'NEXT Next\nINVARIANT Empty\n')
    trace = root / "witness.json"
    row = check([*compiled, "--trace", trace], INVARIANT)
    assert row["trace_validated"] and row["depth"] == 2 and row["ending"]["name"] == "Empty"
    assert row["witness_strategy"] == "compiled"
    validate = [dive, "validate-trace", module, "--compat=tlc", "--trace", trace, "--output", "json"]
    assert check(validate)["result"] == "valid"
    bad = json.loads(trace.read_text())
    bad["states"].pop(0)
    trace.write_text(json.dumps(bad))
    invalid = subprocess.run(validate, text=True, capture_output=True, check=False, timeout=10)
    assert invalid.returncode and json.loads(invalid.stdout)["result"] != "valid"

    cfg.write_text(base + 'NEXT DeadEnd\n')
    row = check([*compiled, "--workers", "8"], DEADLOCK)
    assert row["trace_validated"] and row["verdict"] == "deadlock" and row["depth"] == 4
    assert row["witness_strategy"] == "core"
    cfg.write_text(base + 'NEXT Next\nCONSTRAINT Restricted\n')
    ordinary = check(core)["statistics"]
    row = check(compiled)
    assert row["verdict"] == "success"
    assert tuple(row[key] for key in keys) == tuple(ordinary[key] for key in keys) == (1, 1, 8, 1, 0)
    # A powerset of 28 values exceeds the packed membership budget. The
    # same question cannot finish before the short wall limit.
    domain = ", ".join(f"p{index}" for index in range(28))
    cfg.write_text(base.replace("red, green, blue", domain) + 'NEXT Next\n')
    row = check([*compiled, "--time-limit", "1ms"], STOPPED)
    assert row["verdict"] == "stopped" and row["reason"] == "time limit" and "distinct" not in row
    row = check([*compiled, "--max-memory", "1m" if native else "32m"], STOPPED)
    assert row["verdict"] == "stopped" and "distinct" not in row
    if native:
        assert row["reason"] == "memory exhausted", row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dive", type=Path)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.native:
        os.environ["PATH"] = "/nonexistent"
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.dive.resolve(), args.native)
