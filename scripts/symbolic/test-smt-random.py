#!/usr/bin/env python3
"""Offline tests of smt-random.py's models and judgment."""

from __future__ import annotations

import importlib.util
import unittest
from pathlib import Path

SPEC = importlib.util.spec_from_file_location(
    "smt_random", Path(__file__).with_name("smt-random.py"))
assert SPEC and SPEC.loader
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)

NONE = (3, "inconclusive")
SAFE = (0, "bounded-safe")


class Judgment(unittest.TestCase):
    def test_success_needs_tlc_to_succeed(self) -> None:
        for code in (11, 12, 75, 150):
            self.assertIn("wrong", MODULE.judge(code, NONE, (0, "inductive")))
            self.assertIn("wrong", MODULE.judge(code, SAFE, NONE))

    def test_a_counterexample_needs_tlc_to_fail(self) -> None:
        self.assertIn("wrong", MODULE.judge(0, (12, "invariant-violation"), NONE))
        self.assertEqual(MODULE.judge(11, (11, "deadlock"), NONE), "agree")
        self.assertEqual(MODULE.judge(11, NONE, NONE), "conservative")

    def test_an_internal_failure_is_wrong(self) -> None:
        self.assertIn("exits 4", MODULE.judge(12, (4, "error"), NONE))
        self.assertIn("exits 150", MODULE.judge(0, (150, None), NONE))
        self.assertEqual(MODULE.judge(150, (150, None), (150, None)), "conservative")

    def test_a_seed_gives_one_model(self) -> None:
        self.assertEqual(MODULE.model(7), MODULE.model(7))


if __name__ == "__main__":
    unittest.main()
