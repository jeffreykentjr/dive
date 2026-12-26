#!/usr/bin/env python3
"""Offline tests for scripts/symbolic/installed-smoke.py.

A fake runner answers each named dive run with a canned exit status and
report, and records the command, environment and the files the smoke wrote,
so no dive binary is needed. The tests pin the command sequence of the shell
script it replaces, the exact exit statuses it now requires (where the shell
version accepted any status), the file edits between runs, and how a failure
is named. Run: python3 -I scripts/symbolic/test-installed-smoke.py
"""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("installed_smoke", HERE / "installed-smoke.py")
assert SPEC and SPEC.loader
smoke = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(smoke)

OK = {"verdict": "success"}
PROOF = {"proof": "inductive-safety"}


def canned() -> dict[str, tuple[int, object]]:
    """A report per run that satisfies every check, with the status each run must exit with."""
    violation = {"trace_validated": True}
    path = {"verdict": "inductive-safety", "model_proved": True,
            "induction": {"bound": 2, "base": "unsat", "step": "unsat"}}
    return {
        "fresh": (0, dict(OK, distinct=8, generated=21, depth=4)),
        "parallel": (0, dict(OK, distinct=8, generated=21, depth=4)),
        "compiled": (0, dict(OK, distinct=8, generated=21, depth=4)),
        "bounded": (0, {"verdict": "bounded-safe", "model_proved": False, "completed_bounds": [{"admitted_states": 7}]}),
        "proof": (0, PROOF),
        "tlc-profile": (0, dict(OK, profile="tlc", distinct=8, generated=21, depth=4)),
        "direct": (0, PROOF),
        "path-proof": (0, path),
        "path-recheck": (0, dict(path, receipt_rechecked=True)),
        "path-wrong-k": (3, {"verdict": "unsupported", "reason": "path receipt does not match the bound query"}),
        "edit-session": (12, [{"distinct": 8}, {"reused": True, "generated": 21},
                             {"trace_validated": True, "ending": {"name": "Empty"}, "reused": False}]),
        "saved-traces": (12, [{"trace_file": "Keep.json"}, {"trace": {"ending": {"name": "Empty"}}}]),
        "trace-onto-input": (2, "error: --trace would overwrite an input"),
        "false-row": (12, dict(violation, depth=2, ending={"name": "Empty"})),
        "false-row-native": (10, dict(violation, ending={"name": "Empty"})),
        "whole": (0, dict(OK, encoding="whole-values", distinct=2, generated=2, depth=2)),
        "whole-recheck": (0, dict(PROOF, encoding="whole-values", authorized_closure=False)),
        "population": (0, dict(OK, distinct=4, generated=9, depth=3, occupancies=3)),
        "verified-support": (0, PROOF),
        "unproved-support": (3, {"proof": "inconclusive", "failed_obligation": "AllOff"}),
        "population-bad": (12, dict(violation, depth=2, ending={"name": "AllOff"}, trace_file="population-trace.json")),
        "induction": (0, PROOF),
        "established": (0, PROOF),
        "key-0700": (0, dict(PROOF, reused_obligations=0)),
        "key-0400": (0, dict(PROOF, reused_obligations=2)),
        "damaged-receipt": (0, dict(PROOF, reused_obligations=0)),
        "other-key": (0, dict(PROOF, reused_obligations=0)),
        "partial": (3, {"proof": "inconclusive", "failed_obligation": "Next closure"}),
        "broken": (12, dict(violation, depth=3, ending={"name": "Safe"})),
        "auto-population": (12, dict(violation, strategy="occupancy", ending={"name": "AllOff"})),
        "auto-receipts": (12, dict(violation, strategy="symbolic", ending={"name": "Empty"})),
        "auto-temporal": (13, {"verdict": "liveness-violation", "counterexample": {"validation": "valid"}}),
        "auto-limit": (5, {"verdict": "stopped"}),
        "auto-duplicate": (2, "error: --strategy given twice"),
        "memory-stop": (5, {"verdict": "stopped", "reason": "memory exhausted"}),
        "auto-time-stop": (5, {"verdict": "stopped", "reason": "time limit"}),
        "broken-repair": (12, dict(violation, depth=3)),
        "repair": (0, dict(PROOF, closure_sweeps=2)),
        "repaired": (0, dict(PROOF, closure_sweeps=0)),
        "rechecked": (0, PROOF),
    }


class Fake:
    """A runner that answers from `answers` and records each call and the files it saw."""

    def __init__(self, answers: dict[str, tuple[int, object]]):
        self.answers = answers
        self.calls: list[tuple[str, list[str], dict[str, str]]] = []
        self.files: dict[str, dict[str, str]] = {}

    def __call__(self, name: str, argv: list[str], env: dict[str, str], cwd: Path) -> tuple[int, str, str]:
        self.calls.append((name, argv, env))
        self.files[name] = {p.name: p.read_text() for p in cwd.iterdir() if p.suffix in (".cfg", ".tla")}
        if name == "established":
            (cwd / "proven.json").write_text(json.dumps({"closure_receipt": {"actions": [1, 2], "mac": "m"}}))
        if name == "induction":
            (cwd / "finite.json").write_text("{}")
        if name == "fresh":
            (cwd / "closed.json").write_text("{}")
        status, report = self.answers[name]
        if isinstance(report, str):
            return status, "", report
        if isinstance(report, list):
            return status, "".join(json.dumps(row) + "\n" for row in report), ""
        return status, json.dumps(report) + "\n", ""


def run(answers: dict[str, tuple[int, object]]) -> tuple[Fake, Exception | None]:
    fake = Fake(answers)
    with tempfile.TemporaryDirectory() as work:
        try:
            smoke.Smoke(Path(work), fake, key_bytes=lambda: b"k" * 32).run()
        except smoke.Failure as failure:
            return fake, failure
    return fake, None


class Passing(unittest.TestCase):
    def setUp(self) -> None:
        self.fake, self.failure = run(canned())

    def test_every_run_passes(self) -> None:
        self.assertIsNone(self.failure)
        self.assertEqual([name for name, _, _ in self.fake.calls], list(canned()))

    def test_commands_match_the_shell_script(self) -> None:
        argv = {name: args for name, args, _ in self.fake.calls}
        self.assertEqual(argv["fresh"], ["check", "Receipts.tla", "--strategy", "symbolic", "--output", "json",
                                         "--write-predicate", "closed.json"])
        self.assertEqual(argv["compiled"], ["check", "Receipts.tla", "--strategy", "compiled", "--workers", "2"])
        self.assertEqual(argv["edit-session"][-6:], ["--recheck", "Receipts.tla", "Receipts.cfg",
                                                     "--recheck", "Receipts.tla", "OnlyEmpty.cfg"])
        self.assertEqual(argv["broken"], ["check", "Imported.tla", "--config", "Imported.cfg", "--strategy",
                                          "symbolic", "--property-proof", "Safe"])
        self.assertEqual(argv["auto-limit"], ["check", "Machines.tla", "--config", "Machines.cfg", "--max-states",
                                              "1", "--strategy", "auto", "--output", "json"])
        self.assertEqual(argv["memory-stop"], ["check", "MCKVS.tla", "--strategy", "symbolic", "--max-memory", "1m"])

    def test_only_receipt_runs_get_the_proof_key(self) -> None:
        keyed = {name: env.get("DIVE_SYMBOLIC_PROOF_KEY", "") for name, _, env in self.fake.calls}
        proofs = {"established", "key-0700", "key-0400", "damaged-receipt", "other-key", "partial", "broken",
                  "broken-repair", "repair", "repaired", "rechecked"}
        for name, key in keyed.items():
            if name in proofs:
                self.assertTrue(key.endswith("other.key" if name == "other-key" else "proof.key"), name)
            else:
                self.assertEqual(key, "", name)

    def test_proof_inputs(self) -> None:
        argv = {name: args for name, args, _ in self.fake.calls}
        self.assertIn("--compat=tlc", argv["tlc-profile"])
        self.assertIn("--prove-inductive", argv["direct"])
        self.assertEqual(argv["path-proof"][-4:], ["--k-induction", "2", "--write-path-receipt", "path.json"])
        self.assertEqual(argv["path-recheck"][-4:], ["--k-induction", "2", "--verify-path-receipt", "path.json"])
        self.assertEqual(argv["path-wrong-k"], [*argv["path-recheck"][:-3], "1", "--verify-path-receipt", "path.json"])
        self.assertEqual(argv["whole"][-2:], ["--write-predicate", "whole.json"])
        self.assertEqual(argv["whole-recheck"][-2:], ["--verify-predicate", "whole.json"])

    def test_file_edits_between_runs(self) -> None:
        files = self.fake.files
        self.assertNotIn("INVARIANT Empty", files["trace-onto-input"]["Receipts.cfg"])
        self.assertTrue(files["false-row"]["Receipts.cfg"].endswith("INVARIANT Empty\n"))
        self.assertNotIn("AllOff", files["verified-support"]["Machines.cfg"])
        self.assertIn("INVARIANT AllOff", files["unproved-support"]["Machines.cfg"])
        self.assertIn("x' = 2", files["partial"]["Steps.tla"])
        self.assertIn("x' = 0", files["repair"]["Steps.tla"])
        self.assertIn("EventuallyEmpty == []<>(got = {})\n====\n", files["auto-temporal"]["Receipts.tla"])
        self.assertTrue(files["auto-temporal"]["Temporal.cfg"].endswith("PROPERTY EventuallyEmpty\n"))
        self.assertNotIn("INVARIANT Empty", files["auto-temporal"]["Temporal.cfg"])


class Strict(unittest.TestCase):
    """Statuses the shell script let through now fail, by name."""

    def fails(self, name: str, status: int, report: object | None = None) -> str:
        answers = canned()
        answers[name] = (status, answers[name][1] if report is None else report)
        _, failure = run(answers)
        self.assertIsNotNone(failure, name)
        self.assertTrue(str(failure).startswith(f"{name}: "), str(failure))
        return str(failure)

    def test_violations_exit_with_cores_invariant_status(self) -> None:
        self.assertIn("exit status 0, expected 12", self.fails("auto-population", 0))
        self.assertIn("exit status 1, expected 12", self.fails("auto-receipts", 1))
        self.assertIn("exit status 1, expected 12", self.fails("false-row", 1))

    def test_symbolic_stops_and_inconclusive_proofs_use_cores_statuses(self) -> None:
        self.assertIn("exit status 4, expected 5", self.fails("memory-stop", 4))
        self.assertIn("exit status 4, expected 5", self.fails("auto-time-stop", 4))
        self.assertIn("exit status 2, expected 3", self.fails("partial", 2))

    def test_liveness_violation_exits_thirteen(self) -> None:
        self.assertIn("expected 13", self.fails("auto-temporal", 1))

    def test_a_stop_exits_with_its_verdicts_status(self) -> None:
        self.assertIn("exit status 0, expected 5", self.fails("auto-limit", 0))
        self.assertIn("exit status 4, expected 5", self.fails("auto-limit", 4))
        self.assertIn("expected 3", self.fails("auto-limit", 5, {"verdict": "resource-limit"}))
        _, failure = run(dict(canned(), **{"auto-limit": (3, {"verdict": "resource-limit"})}))
        self.assertIsNone(failure)

    def test_false_proofs_and_wrong_modes(self) -> None:
        self.fails("path-proof", 0, {"verdict": "bounded-safe", "model_proved": False})
        self.fails("path-recheck", 0, canned()["path-proof"][1])
        self.fails("path-wrong-k", 3, {"verdict": "unsupported", "reason": "unknown option"})
        self.fails("whole-recheck", 0, dict(PROOF, encoding="whole-values", authorized_closure=True))
        self.fails("whole", 0, dict(OK, distinct=2, generated=2, depth=2))
        self.fails("tlc-profile", 0, dict(OK, profile="dive", distinct=8, generated=21, depth=4))
        self.fails("direct", 0, OK)

    def test_a_missing_field_is_named(self) -> None:
        message = self.fails("population", 0, dict(OK, distinct=4, generated=9, depth=3))
        self.assertIn("expected occupancies == 3", message)
        self.assertIn("command: dive check Machines.tla --strategy occupancy", message)

    def test_unparsable_report_is_named(self) -> None:
        self.assertIn("not JSON", self.fails("fresh", 0, "oops"))


class Command(unittest.TestCase):
    def test_refuses_an_installation_with_the_worker(self) -> None:
        with tempfile.TemporaryDirectory() as root:
            dive = Path(root) / "dive"
            dive.write_text("#!/bin/sh\nexit 0\n")
            dive.chmod(dive.stat().st_mode | stat.S_IXUSR)
            (Path(root) / "libexec").mkdir()
            (Path(root) / "libexec/dive-symbolic").write_text("")
            done = subprocess.run([sys.executable, "-I", str(HERE / "installed-smoke.py"), str(dive)],
                                  capture_output=True, text=True)
            self.assertEqual(done.returncode, 1)
            self.assertIn("without the companion worker", done.stderr)

    def test_process_runner_empties_the_environment(self) -> None:
        with tempfile.TemporaryDirectory() as root:
            dive = Path(root) / "dive"
            dive.write_text(f"#!{sys.executable}\nimport json, os, sys\n"
                            "print(json.dumps({'env': dict(os.environ), 'argv': sys.argv[1:]}))\n")
            dive.chmod(dive.stat().st_mode | stat.S_IXUSR)
            code, out, _ = smoke.process_runner(dive)("x", ["check", "A.tla"], {"K": "v"}, Path(root))
            seen = json.loads(out)
            self.assertEqual(code, 0)
            self.assertEqual(seen["argv"], ["check", "A.tla"])
            self.assertEqual({k: v for k, v in seen["env"].items() if k not in ("LC_CTYPE", "PWD")},
                             {"PATH": "/nonexistent", "K": "v"})


if __name__ == "__main__":
    os.environ.pop("DIVE_SYMBOLIC_PROOF_KEY", None)
    unittest.main()
