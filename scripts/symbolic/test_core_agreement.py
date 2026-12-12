#!/usr/bin/env python3
"""Check fragment models with Core and with the symbolic path worker, and require one answer.

A Core violation must be a symbolic violation of the same invariant at the
same depth whose word replays; a Core success must be a bounded-safe answer.
"""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from checker_command import checker


# name, module, cfg, bound. TypeOK is the layout.
MODELS = [
    ("flags", r"""---- MODULE Model ----
EXTENDS Naturals
VARIABLES b, n
Init == b \in BOOLEAN /\ n = 0
Next == \/ b = TRUE /\ n' = (n + 1) % 4 /\ \E v \in BOOLEAN : b' = v
        \/ b = FALSE /\ b' = TRUE /\ n' = n
TypeOK == b \in BOOLEAN /\ n \in 0..3
Safe == ~(n = 2 /\ ~b)
Some == \E v \in BOOLEAN : v = b
====
""", "INIT Init\nNEXT Next\nINVARIANT TypeOK Some Safe\n", 6),
    ("flags-hold", None, "INIT Init\nNEXT Next\nINVARIANT TypeOK Some\n", 6),
]


def core(dive, module, config):
    result = subprocess.run([dive, "check", module, "--config", config, "--workers", "1",
                             "--output", "json"], capture_output=True, text=True, check=False)
    report = json.loads(result.stdout)
    if report["verdict"] == "success":
        return None
    assert report["verdict"] == "invariant-violation", (result.returncode, result.stdout[:2000])
    return report["property"], len(report["counterexample"]["trace"]["states"]) - 1


def agree(dive, exporter, folder, name, source, cfg, bound):
    module, config, word = folder / "Model.tla", folder / "Model.cfg", folder / "word.json"
    module.write_text(source)
    config.write_text(cfg)
    word.unlink(missing_ok=True)
    expected = core(dive, module, config)
    result = subprocess.run([*checker(), module, config, "--dive", dive, "--exporter", exporter,
                             "--type-invariant", "TypeOK", "--symbolic-path",
                             "--path-bound", str(bound), "--trace", word],
                            capture_output=True, text=True, check=False)
    row = json.loads(result.stdout)
    if expected is None:
        assert row["verdict"] == "bounded-safe", (name, row)
        return
    prop, depth = expected
    assert row["verdict"] == "invariant-violation", (name, row)
    assert row["path_depth"] == depth and row["ending"]["name"] == prop, (name, expected, row)
    assert row["trace_validated"], (name, row)
    checked = subprocess.run([dive, "validate-trace", module, "--trace", word, "--config", config,
                              "--compat=tlc", "--output", "json"],
                             capture_output=True, text=True, check=False)
    assert checked.returncode == 0, (name, checked.stdout, checked.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dive", type=Path, default=Path("target/release/dive"))
    parser.add_argument("--exporter", type=Path, default=Path("target/release/examples/symbolic_input"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="dive-fragment-") as directory:
        source = None
        for name, text, cfg, bound in MODELS:
            source = text or source
            agree(args.dive.resolve(), args.exporter.resolve(), Path(directory), name, source, cfg, bound)


if __name__ == "__main__":
    main()
