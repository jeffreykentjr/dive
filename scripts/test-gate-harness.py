#!/usr/bin/env python3
"""Offline tests for scripts/conformance-gate.py and scripts/test-rust-consumer.py.

conformance-gate: the gate-list parsing (comments, blank lines, whitespace),
the harness command, and every failure path the shell gate had: a model that
does not agree, `agree-pending-trace-validation`, fewer models run than
listed, a nonzero harness exit and an empty selection. A fake harness, a
small Python program, prints progress lines and exits as told.

test-rust-consumer: the rustfmt, build and run steps, the empty PATH, the
one-binary rule, and the failing step's status, with a recording runner in
place of cargo. Run: python3 -I scripts/test-gate-harness.py
"""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(name: str, file: str):
    spec = importlib.util.spec_from_file_location(name, HERE / file)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


gate = load("conformance_gate", "conformance-gate.py")
consumer = load("rust_consumer", "test-rust-consumer.py")

FAKE_HARNESS = """import json, os, sys
open(os.environ["ARGV_LOG"], "w").write(json.dumps(sys.argv[1:]))
for line in json.loads(os.environ["FAKE_LINES"]):
    print(line)
print("a diagnostic on stderr", file=sys.stderr)
sys.exit(int(os.environ.get("FAKE_EXIT", "0")))
"""


class Gate(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(lambda: __import__("shutil").rmtree(self.tmp))
        harness = self.tmp / "harness"
        harness.write_text(f"#!{sys.executable}\n" + FAKE_HARNESS)
        harness.chmod(0o755)
        self.list = self.tmp / "gate.txt"
        self.list.write_text("# header\nspecifications/A/A.cfg   # trailing\n\n  specifications/B/ B.cfg\n#specifications/C.cfg\n")
        self.env = {"HARNESS": str(harness), "ARGV_LOG": str(self.tmp / "argv.json")}

    def gate(self, lines, code=0, extra=(), **env):
        environment = {**os.environ, **self.env, "FAKE_LINES": json.dumps(lines), "FAKE_EXIT": str(code), **env}
        out = io.StringIO()
        with unittest.mock.patch.dict(os.environ, environment), contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = gate.gate(self.list, list(extra), environment)
        return rc, out.getvalue()

    def test_selection(self):
        self.assertEqual(gate.selection(self.list.read_text()), ["specifications/A/A.cfg", "specifications/B/B.cfg"])

    def test_passes_and_builds_the_command(self):
        rc, out = self.gate(["[1/2] agree specifications/A/A.cfg", "[2/2] expected-divergence specifications/B/B.cfg"],
                            extra=["--workers", "1,4"], DIVE_GATE_PROFILE="dive")
        self.assertEqual(rc, 0, out)
        self.assertIn("gate: 2 of 2 models run in ", out)
        self.assertTrue(out.endswith("gate: passed\n"))
        self.assertIn("a diagnostic on stderr", out)
        argv = json.loads((self.tmp / "argv.json").read_text())
        self.assertEqual(argv[:16], ["run", "--impl", "dive:core", "--impl-profile", "dive", "--corpus", "examples", "--tier", "all",
                                     "--no-sany", "--no-summary", "--tlc-budgets", "--budget-cap", "900", "--report-dir", argv[15]])
        self.assertEqual(argv[16:], ["--filter", "specifications/A/A.cfg", "--filter", "specifications/B/B.cfg", "--workers", "1,4"])

    def test_failures(self):
        cases = (
            (["[1/2] agree a", "[2/2] disagree b"], 0, "gate: not agreeing:\n[2/2] disagree b\n"),
            (["[1/2] agree a", "[2/2] agree-pending-trace-validation b"], 0, "[2/2] agree-pending-trace-validation b"),
            (["[1/2] agree a", "[2/2] unsupported b"], 0, "[2/2] unsupported b"),
            (["[1/2] agree a"], 0, "gate: 1 of 2 models run"),
            (["[1/2] agree a", "[2/2] agree b"], 3, "gate: FAILED (harness exit 3)"),
        )
        for lines, code, message in cases:
            with self.subTest(lines=lines, code=code):
                rc, out = self.gate(lines, code)
                self.assertEqual(rc, 1, out)
                self.assertIn(message, out)
                self.assertIn("gate: FAILED", out)

    def test_progress_needs_a_space_after_the_outcome(self):
        self.assertFalse(gate.verdict(["[1/1] agreeing x"], 1, 0)[0])
        self.assertTrue(gate.verdict(["noise", "[1/1] agree x", "more"], 1, 0)[0])

    def test_empty_selection_and_missing_list(self):
        self.list.write_text("# only comments\n\n")
        rc, out = self.gate([])
        self.assertEqual((rc, out), (2, "gate: empty selection\n"))
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(gate.main([str(self.tmp / "missing.txt")]), 2)
            self.assertEqual(gate.main([]), 2)

    def test_a_missing_harness_fails(self):
        rc, out = self.gate([], HARNESS=str(self.tmp / "none"))
        self.assertEqual(rc, 1)
        self.assertIn("harness exit 127", out)


class Consumer(unittest.TestCase):
    def runner(self, codes=None, binaries=1):
        codes = codes or {}
        calls = []
        messages = "\n".join(
            [json.dumps({"reason": "compiler-artifact", "target": {"kind": ["lib"]}, "executable": None})]
            + [json.dumps({"reason": "compiler-artifact", "target": {"kind": ["test"]}, "executable": f"/t/workflows-{i}"}) for i in range(binaries)]
            + ["not json", json.dumps({"reason": "build-finished"})])

        def run(argv, *, cwd, env, stdout=None, text=None):
            calls.append((list(argv), env))
            step = "fmt" if argv[1:2] == ["fmt"] else "build" if argv[1:2] == ["test"] else "tests"
            return subprocess.CompletedProcess(argv, codes.get(step, 0), messages if step == "build" else None)
        return run, calls

    def test_steps_and_empty_path(self):
        run, calls = self.runner()
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(consumer.consumer(["--features", "x"], run, Path("/repo")), 0)
        (fmt, fmt_env), (build, build_env), (tests, tests_env) = calls
        self.assertEqual(fmt, ["cargo", "fmt", "--manifest-path", consumer.MANIFEST, "--all", "--check"])
        self.assertEqual(build, ["cargo", "test", "--manifest-path", consumer.MANIFEST, "--locked", "--no-run",
                                 "--message-format=json-render-diagnostics", "--target-dir", "/repo/target", "--features", "x"])
        self.assertEqual(fmt_env["CARGO_TARGET_DIR"], "/repo/target")
        self.assertEqual(tests, ["/t/workflows-0", "--test-threads=1"])
        self.assertEqual(tests_env["PATH"], "")

    def test_failing_steps(self):
        for codes, expected, message in (({"fmt": 1}, 1, "rustfmt"), ({"build": 101}, 101, "building the consumer failed"),
                                         ({"tests": 101}, 101, "tests failed")):
            with self.subTest(codes=codes):
                run, calls = self.runner(codes)
                err = io.StringIO()
                with contextlib.redirect_stderr(err):
                    self.assertEqual(consumer.consumer([], run, Path("/repo")), expected)
                self.assertIn(message, err.getvalue())
        run, calls = self.runner({"build": 101})
        with contextlib.redirect_stderr(io.StringIO()):
            consumer.consumer([], run, Path("/repo"))
        self.assertEqual(len(calls), 2)

    def test_exactly_one_binary(self):
        for count in (0, 2):
            run, calls = self.runner(binaries=count)
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(consumer.consumer([], run, Path("/repo")), 1)
            self.assertIn("expected one independent consumer test binary", err.getvalue())
            self.assertEqual(len(calls), 2)


if __name__ == "__main__":
    unittest.main()
