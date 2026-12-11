#!/usr/bin/env python3
"""Quantified action guards on the checker under test, against Core.

While a variable is unassigned, TLC's getNextStates walks a state-level
quantifier in an action: \\E as one arm per element and \\A as the
conjunction of its bodies, with each body's disjunctions split. The checker's
counts must equal Core's, duplicate witnesses included.
"""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from checker_command import checker


MODULE = r"""---- MODULE Quant ----
EXTENDS Naturals
VARIABLES r, c
P == {1, 2}
Beats(p, q) == \/ r[q] = 0
               \/ r[p] < r[q]
               \/ r[p] = r[q] /\ p < q
Full(q) == r[q] = 2
Either == r[1] = 0 \/ r[2] = 0
Idle == Either /\ UNCHANGED <<r, c>>
TypeOK == r \in [P -> 0..2] /\ c \in SUBSET P
Init == r = [p \in P |-> 0] /\ c = {}
Bump(p) == r[p] < 2 /\ r' = [r EXCEPT ![p] = (@ + 1) % 3] /\ UNCHANGED c
Enter(p) == /\ r[p] > 0
            /\ \A q \in P \ {p} : Beats(p, q)
            /\ c' = c \cup {p}
            /\ UNCHANGED r
Leave == /\ \E q \in c : r[q] > 0
         /\ c' = {}
         /\ UNCHANGED r
Reset == /\ c # {}
         /\ \A q \in c : Full(q)
         /\ r' = [p \in P |-> 0]
         /\ c' = {}
Next == (\E p \in P : Bump(p) \/ Enter(p)) \/ Leave \/ Reset \/ Idle
====
"""
CFG = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"

# \A over 1500 elements, with an operator body and with a LET body: the walk's
# nesting does not grow with the number of elements.
WIDE = r"""---- MODULE Quant ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in {0}
Init == x = 0 /\ y = 0
Op(q) == x < q + 100
Next == BODY /\ x' = (x + 1) % 3 /\ y' = y
====
"""
WIDE_BODIES = (r"(\A q \in 1..1500 : Op(q))", r"(\A q \in 1..1500 : LET b == q + 100 IN x < b)")


def counts(dive, exporter, text):
    """Core's (distinct, generated, depth) and the checker's row for text."""
    with tempfile.TemporaryDirectory(prefix="dive-symbolic-quantifiers-") as directory:
        module, config = Path(directory) / "Quant.tla", Path(directory) / "Quant.cfg"
        module.write_text(text)
        config.write_text(CFG)
        core = subprocess.run([dive, "check", module, "--config", config, "--workers", "1",
                               "--output", "json"], capture_output=True, text=True, check=False)
        report = json.loads(core.stdout)
        assert report["verdict"] == "success", report
        result = subprocess.run([*checker(), module, config, "--dive", dive, "--exporter", exporter,
                                 "--type-invariant", "TypeOK"], capture_output=True, text=True, check=False)
        row = json.loads(result.stdout)
        stats = report["statistics"]
        assert (row["verdict"], row["distinct"], row["generated"], row["depth"]) == (
            "success", stats["distinct"], stats["generated"], stats["depth"]), (row, stats)
        return stats["distinct"], stats["generated"], stats["depth"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dive", type=Path, default=Path("target/release/dive"))
    parser.add_argument("--exporter", type=Path, default=Path("target/release/examples/symbolic_input"))
    args = parser.parse_args()
    dive, exporter = args.dive.resolve(), args.exporter.resolve()
    counts(dive, exporter, MODULE)
    for body in WIDE_BODIES:
        found = counts(dive, exporter, WIDE.replace("BODY", body))
        assert found == (3, 4, 3), (body, found)


if __name__ == "__main__":
    main()
