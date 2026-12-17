#!/usr/bin/env python3
"""Offline CLI contract tests shared by the original runner and its port."""

import argparse
import contextlib
import importlib.util
import io
import os
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest.mock import patch

RUNNER = Path(__file__).resolve().with_name("run-differential.py")
SLOW = (
    "check_source",
    "test_learning_switch_i4",
    "test_checked_orbit",
    "test_certified_orbit",
    "check_source_large",
)
FAST = (
    "check_occupancy",
    "check_occupancy_installed",
    "check_transaction_commit",
    "check_property_proof",
    "test_auto",
    "test_bounded_path",
    "test_core_agreement",
    "test_action_quantifiers",
    "test_partial_operators",
    "test_compiled",
    "test_hash_order",
    "test_finite_certificate",
    "test_inferred_layout",
    "test_learning_switch",
    "test_named_induction",
    "test_property_relations",
    "test_whole_value_predicate",
    "test_installed",
)


class RegressionRunner(unittest.TestCase):
    def call(self, *args: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="dive runner test ") as directory:
            return subprocess.run(
                [RUNNER, *args], cwd=directory, text=True, capture_output=True, check=False,
            )

    def rows(self, *args: str) -> list[list[str]]:
        result = self.call("--list", *args)
        self.assertEqual(result.returncode, 0, result.stderr)
        header, *rows = [line.split() for line in result.stdout.splitlines()]
        self.assertEqual(header, ["TEST", "TIER", "ENTRY"])
        return rows

    def test_tiers_keep_every_driver(self) -> None:
        self.assertEqual(tuple(name for name, _, _ in self.rows()), FAST)
        self.assertEqual(tuple(name for name, _, _ in self.rows("--tier", "slow")), SLOW)
        full = self.rows("--impl", "native", "--tier", "all")
        self.assertEqual(tuple(name for name, tier, _ in full if tier == "fast"), FAST)
        self.assertEqual(tuple(name for name, tier, _ in full if tier == "slow"), SLOW)
        self.assertEqual(len(full), len(FAST) + len(SLOW))

    def test_names_select_across_tiers_in_suite_order(self) -> None:
        self.assertEqual(
            self.rows("test_auto", "--tier", "slow", "check_source", "test_auto"),
            [["check_source", "slow", "worker"], ["test_auto", "fast", "cli"]],
        )

    def test_bad_inputs_report_usage_error(self) -> None:
        for args, diagnostic in (
            (("--list", "missing-driver"), "no regression named missing-driver"),
            (("--list", "--tier", "unknown"), "unknown tier"),
            (("--list", "--impl", "both"), "only native remains"),
            (("--dive", "./absent binary"), "missing"),
        ):
            with self.subTest(args=args):
                result = self.call(*args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(diagnostic, result.stderr)
                self.assertFalse(result.stdout)

    def test_driver_failure_is_logged_and_remaining_drivers_run(self) -> None:
        spec = importlib.util.spec_from_file_location("regression_runner", RUNNER)
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        pin = next(
            item["commit"] for item in tomllib.loads(
                (runner.ROOT / "conformance/corpora.toml").read_text(),
            )["corpus"] if item["id"] == "examples"
        )
        with tempfile.TemporaryDirectory(prefix="dive mocked runner ") as directory:
            root = Path(directory)
            (root / "git/examples" / pin / "specifications/KeyValueStore").mkdir(parents=True)
            release = root / "release"
            release.mkdir()
            for name in ("dive", "symbolic_input"):
                (release / name).touch()
                (release / name).chmod(0o755)
            args = argparse.Namespace(
                dive=release / "dive", exporter=release / "symbolic_input", install=release,
                logs=root / "logs with spaces", python=None, rust_checker="custom-worker --flag",
            )
            drivers = [
                runner.Driver(name, "fast", "worker", ("{installed}", name))
                for name in ("fails", "continues")
            ]
            visited = []

            def invoke(command, **kwargs):
                self.assertNotIn("PYTHONPATH", kwargs["env"])
                if len(command) < 7:
                    return subprocess.CompletedProcess(command, 0)
                self.assertEqual(command[5], str(release / "dive"))
                self.assertEqual(kwargs["env"]["DIVE_SYMBOLIC_CHECKER"], args.rust_checker)
                name = command[6]
                visited.append(name)
                Path(command[3]).write_text("0.01 2\n")
                kwargs["stdout"].write(f"{name} output\n".encode())
                return subprocess.CompletedProcess(command, int(name == "fails"))

            report = root / "summary"
            with (
                patch.dict(os.environ, {
                    "DIVE_CACHE_DIR": directory, "GITHUB_STEP_SUMMARY": str(report),
                    "PYTHONPATH": "to be cleared",
                }),
                patch.object(runner.subprocess, "run", side_effect=invoke),
                patch.object(runner.subprocess, "check_output", return_value=directory),
                contextlib.redirect_stdout(io.StringIO()) as output,
                contextlib.redirect_stderr(io.StringIO()) as diagnostics,
            ):
                self.assertEqual(runner.run_drivers(drivers, args, root, root), 1)
            self.assertEqual(visited, ["fails", "continues"])
            for name in visited:
                self.assertEqual((args.logs / f"{name}.log").read_text(), f"{name} output\n")
            self.assertIn("fails output", diagnostics.getvalue())
            self.assertIn("continues", output.getvalue())
            self.assertEqual(report.read_text(), f"```\n{output.getvalue()}```\n")


if __name__ == "__main__":
    unittest.main()
