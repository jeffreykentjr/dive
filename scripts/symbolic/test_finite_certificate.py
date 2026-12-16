#!/usr/bin/env python3
"""Check boundary revalidation and the owned deadline through an installed CLI.

finite-induction exits as Core does (ADR 0173): 3 for a refusal or an
inconclusive proof and 5 for a stop.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
# Far past the readers' 1000-level bound, so a reader that recursed per level
# would overflow its stack instead of refusing (#1859).
DEEP = 100_000


def deep_documents():
    """Certificates nested DEEP levels: arrays, objects, and arrays left open."""
    return {
        "arrays": "[" * DEEP + "]" * DEEP,
        "objects": '{"a": ' * DEEP + "1" + "}" * DEEP,
        "unclosed": "[" * DEEP,
    }


def oracle_reads(path):
    """What the Python oracle's `induction.read` does with `path`, in a child process so that a crash shows."""
    probe = ("import pathlib, sys; sys.path.insert(0, sys.argv[1]); import induction\n"
             "try:\n    induction.read(pathlib.Path(sys.argv[2]))\n"
             "except RecursionError:\n    print('RecursionError')\n"
             "else:\n    print('read')\n")
    completed = subprocess.run([sys.executable, "-I", "-c", probe, HERE, path],
                               capture_output=True, text=True, timeout=60)
    return completed.returncode, completed.stdout.strip()


def run(dive, root):
    module = root / "Bounded.tla"
    module.write_text(r"""---- MODULE Bounded ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Stop == x' = 1
InDomain == x < 2
Nonnegative == x >= 0
NoBoundary == x < 2
====
""")
    cfg = module.with_suffix(".cfg")
    base = "INIT Init\nNEXT Next\nCONSTRAINT InDomain\nCHECK_DEADLOCK FALSE\n"
    cfg.write_text(base + "INVARIANT Nonnegative\n")
    artifact = root / "certificate.json"
    key = root / "key"
    with open(key, "xb", opener=lambda path, flags: os.open(path, flags, 0o600)) as stream:
        stream.write(os.urandom(32))
    command = [dive, "check", module, "--config", cfg, "--strategy", "finite-induction", "--output", "json"]

    def checked(option, status, sign=True, deadline="10s", profile="dive"):
        env = dict(os.environ)
        env.pop("DIVE_SYMBOLIC_PROOF_KEY", None)
        env["DIVE_COMPAT"] = profile
        if sign:
            env["DIVE_SYMBOLIC_PROOF_KEY"] = str(key)
        result = subprocess.run([*command, option, artifact, "--time-limit", deadline],
                                capture_output=True, text=True, env=env, timeout=12)
        if result.returncode != status:
            raise ValueError((result.returncode, result.stdout, result.stderr))
        return json.loads(result.stdout)

    assert checked("--write-predicate", 0)["proof"] == "inductive-safety"
    first = artifact.read_bytes()
    assert checked("--write-predicate", 0)["proof"] == "inductive-safety"
    assert artifact.read_bytes() == first
    data = json.loads(first)["predicate"]
    assert len(data["inside"]) == 2 and len(data["boundary"]) == 1
    assert checked("--verify-predicate", 0)["authorized_closure"]
    assert checked("--verify-predicate", 5, deadline="1ms")["verdict"] == "stopped"
    for name, text in deep_documents().items():
        artifact.write_text(text)
        refused = checked("--verify-predicate", 3)
        assert refused["failed_obligation"] == "JSON document nests deeper than 1000 levels", (name, refused)
        # The oracle refuses the same document without crashing: `json.loads` raises RecursionError,
        # which the engine reports as an unsupported result.
        oracle = oracle_reads(artifact)
        assert oracle == (0, "RecursionError"), (name, oracle)
    artifact.write_bytes(first)
    cfg.write_text(base + "INVARIANT Nonnegative NoBoundary\n")
    for sign in (True, False):
        result = checked("--verify-predicate", 3, sign)
        assert result["proof"] == "inconclusive" and "NoBoundary" in result["failed_obligation"]

    cfg.write_text(base.replace("NEXT Next", "NEXT Stop") + "INVARIANT NoBoundary\n")
    stopped_relation = checked("--verify-predicate", 0)
    assert stopped_relation["proof"] == "inductive-safety"
    assert stopped_relation["reused_obligations"] == 0

    source = module.read_text()
    module.write_text(source.replace("EXTENDS Naturals", "EXTENDS Naturals, TLC")
                      .replace("x' = x + 1", "x' = RandomElement({0, 1})"))
    cfg.write_text(base + "INVARIANT Nonnegative\n")
    report = checked("--write-predicate", 3)
    assert report["verdict"] == "unsupported" and "RandomElement" in report["reason"]
    assert artifact.read_bytes() == first

    module.write_text(r"""---- MODULE Bounded ----
EXTENDS Naturals
VARIABLE x
Init == x = 2147483647
Next == IF x = 2147483647 THEN x' = x + 1 ELSE UNCHANGED x
Nonnegative == x >= 0
====
""")
    cfg.write_text("INIT Init\nNEXT Next\nINVARIANT Nonnegative\n")
    assert checked("--write-predicate", 0)["proof"] == "inductive-safety"
    for operation in ("--write-predicate", "--verify-predicate"):
        refusal = checked(operation, 3, profile="tlc")
        assert refusal["verdict"] == "unsupported" and "profile" in refusal["reason"]

    module.write_text(r"""---- MODULE Bounded ----
VARIABLE x
Step == 0
Init == x = 0
Next == x' = Step
Safety == x = 0
====
""")
    original_cfg = "INIT Init\nNEXT Next\nINVARIANT Safety\nCONSTANT Step = 0\n"
    cfg.write_text(original_cfg)
    assert checked("--write-predicate", 0)["proof"] == "inductive-safety"
    cfg.write_text(original_cfg.replace("Step = 0", "Step = 1"))
    assert "Safety" in checked("--verify-predicate", 3)["failed_obligation"]
    cfg.write_text(original_cfg)
    assert checked("--verify-predicate", 0)["authorized_closure"]

    module.write_text(r"""---- MODULE Bounded ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 1..2
Next == UNCHANGED x
Baseline == x = {1,2}
Rendered == ToString(x) = "{1, 2}"
====
""")
    cfg.write_text("INIT Init\nNEXT Next\nINVARIANT Baseline Rendered\n")
    assert "ToString" in checked("--write-predicate", 3)["reason"]
    assert "ToString" in checked("--verify-predicate", 3)["failed_obligation"]

    module.write_text(r"""---- MODULE Bounded ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = (SUBSET {1, 2}) \ {{}}
Next == UNCHANGED x
Safety == IsFiniteSet(x)
====
""")
    cfg.write_text("INIT Init\nNEXT Next\nINVARIANT Safety\n")
    expected_refusal = "representation-sensitive FiniteSets!IsFiniteSet"
    assert expected_refusal in checked("--write-predicate", 3)["reason"]
    assert expected_refusal in checked("--verify-predicate", 3)["failed_obligation"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dive", type=Path)
    options = parser.parse_args()
    with TemporaryDirectory() as work:
        run(options.dive.resolve(), Path(work))
