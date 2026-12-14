#!/usr/bin/env python3
"""Partial operators in action position, on the checker under test (#1659).

TLC's getNextStates explores every disjunct of an action-position
disjunction, so `2 % x` behind `x = 0 \\/` is read at x = 0 and is an
evaluation error. The checker refuses it by name on the search and in
--property-proof; in an expression, where TLC stops at `x = 0`, it succeeds.
"""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from checker_command import checker


MODULE = r"""---- MODULE Partial ----
EXTENDS Naturals
VARIABLES x
TypeInvariant == x \in {0, 1}
Q == x = 0 \/ (2 % x) = 0
P(c) == c /\ x' = x
Init == x = 0
Next == NEXT
====
"""
CFG = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nCHECK_DEADLOCK FALSE\n"
EXPLORED = [
    r"(x = 0 \/ (2 % x) = 0) /\ x' = x",
    r"\E i \in {2} : (x = 0 \/ (i % x) = 0) /\ x' = 1",
    r"Q /\ x' = x",
    r"LET R == x = 0 \/ (2 % x) = 0 IN R /\ x' = x",
    r"P(x = 0 \/ (2 % x) = 0)",
]
SHORT_CIRCUIT = r"x' = (IF (x = 0 \/ (2 % x) = 0) THEN x ELSE 0)"
# x' \in S binds x' to each member, as TLC does.
PRIMED_CHOICE = r"x' \in {0, 1}"


def check(dive, exporter, folder, next_action, *options):
    module, config = folder / "Partial.tla", folder / "Partial.cfg"
    module.write_text(MODULE.replace("Next == NEXT", "Next == " + next_action))
    config.write_text(CFG)
    result = subprocess.run([*checker(), module, config, "--dive", dive, "--exporter", exporter,
                             "--type-invariant", "TypeInvariant", *options],
                            capture_output=True, text=True, check=False)
    try:
        return result.returncode, json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise AssertionError((result.returncode, result.stdout, result.stderr)) from error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dive", type=Path, default=Path("target/release/dive"))
    parser.add_argument("--exporter", type=Path, default=Path("target/release/examples/symbolic_input"))
    args = parser.parse_args()
    dive, exporter = args.dive.resolve(), args.exporter.resolve()
    with tempfile.TemporaryDirectory(prefix="dive-symbolic-partial-") as directory:
        folder = Path(directory)
        for next_action in EXPLORED:
            for options in ((), ("--property-proof", "TypeInvariant")):
                code, row = check(dive, exporter, folder, next_action, *options)
                assert row["verdict"] == "unsupported", (next_action, options, code, row)
                assert row["reason"] == "modulus must be a positive integer", (next_action, options, row)
        code, row = check(dive, exporter, folder, SHORT_CIRCUIT)
        assert code == 0 and row["verdict"] == "success", (code, row)
        assert (row["distinct"], row["depth"]) == (1, 1), row
        code, row = check(dive, exporter, folder, SHORT_CIRCUIT, "--property-proof", "TypeInvariant")
        assert code == 0 and row.get("proof") == "inductive-safety", (code, row)
        code, row = check(dive, exporter, folder, PRIMED_CHOICE)
        assert code == 0 and row["verdict"] == "success", (code, row)
        assert (row["distinct"], row["generated"], row["depth"]) == (2, 5, 2), row


if __name__ == "__main__":
    main()
