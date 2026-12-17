#!/usr/bin/env python3
"""Offline CLI contract tests shared by the original runner and its port."""

import subprocess
import tempfile
import unittest
from pathlib import Path

RUNNER = Path(__file__).resolve().with_name("run-differential.sh")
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


if __name__ == "__main__":
    unittest.main()
