#!/usr/bin/env python3
"""Offline tests of smt-definedness.py's cases and judgment."""

from __future__ import annotations

import importlib.util
import unittest
from pathlib import Path

SPEC = importlib.util.spec_from_file_location(
    "smt_definedness", Path(__file__).with_name("smt-definedness.py"))
assert SPEC and SPEC.loader
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class Judgment(unittest.TestCase):
    def test_success_where_tlc_errors_is_wrong(self) -> None:
        self.assertEqual(MODULE.judge(75, "inconclusive", "unsupported"), "agree")
        self.assertIn("bounded-safe", MODULE.judge(75, "bounded-safe", "inconclusive"))
        self.assertIn("inductive", MODULE.judge(75, "inconclusive", "inductive"))

    def test_an_answer_must_match_tlc(self) -> None:
        self.assertEqual(MODULE.judge(0, "bounded-safe", "inductive"), "agree")
        self.assertEqual(MODULE.judge(0, "bounded-safe", "inconclusive"), "conservative")
        self.assertIn("violation", MODULE.judge(0, "invariant-violation", "inductive"))
        self.assertIn("bounded-safe", MODULE.judge(12, "bounded-safe", "inconclusive"))

    def test_a_broken_case_is_wrong(self) -> None:
        self.assertIn("broken", MODULE.judge(150, None, None))

    def test_an_action_case_guards_the_step(self) -> None:
        text, _ = MODULE.module(MODULE.ACTION + "x = 2")
        self.assertIn("Inv == TRUE", text)
        self.assertIn("Next == ((x = 2) /\\ x' = x) \\/ x' = x", text)

    def test_a_replaced_case_reads_the_predicate_through_a_constant(self) -> None:
        text, config = MODULE.module(MODULE.REPLACED + "1 = 2")
        self.assertIn("Bad == 1 = 2\nInv == K\n", text)
        self.assertIn("CONSTANT K <- Bad", config)
        text, config = MODULE.module(MODULE.CONSTRAINT + "1 = 2")
        self.assertIn("Inv == TRUE", text)
        self.assertIn("CONSTRAINT Bad", config)

    def test_the_cases_are_distinct(self) -> None:
        cases = MODULE.cases()
        self.assertEqual(len(cases), len(set(cases)))
        self.assertIn('<<x>> # <<"a">>', cases)


if __name__ == "__main__":
    unittest.main()
