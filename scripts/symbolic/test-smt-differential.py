#!/usr/bin/env python3
"""Offline tests of smt-differential.py's reading of goldens and rows."""

from __future__ import annotations

import importlib.util
import unittest
from pathlib import Path

SPEC = importlib.util.spec_from_file_location(
    "smt_differential", Path(__file__).with_name("smt-differential.py"))
assert SPEC and SPEC.loader
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class Reading(unittest.TestCase):
    def test_a_violation_carries_its_depth(self) -> None:
        golden = {"result": {"verdict": "safety-violation", "trace": {"length": 4}}}
        self.assertEqual(MODULE.expected(golden), ("invariant-violation", 12, 4))

    def test_an_evaluation_error_must_be_inconclusive(self) -> None:
        golden = {"result": {"verdict": "other-error"}}
        self.assertEqual(MODULE.expected(golden), ("inconclusive", 3, None))

    def test_the_last_line_is_the_row(self) -> None:
        stdout = 'note\n{"verdict": "deadlock", "depth": 3}\n'
        self.assertEqual(MODULE.observed(stdout, 11), ("deadlock", 11, 3))
        self.assertEqual(MODULE.observed("", 4), (None, 4, None))

    def test_every_corpus_model_has_an_induction_answer(self) -> None:
        self.assertEqual(sorted(MODULE.models(MODULE.ROOT)), sorted(MODULE.INDUCTION))

    def test_the_infinite_set_answers_need_the_error_tlc_gives_there(self) -> None:
        corpora = MODULE.models(MODULE.ROOT)
        names = [name for name, corpus in corpora.items() if corpus == MODULE.UNBOUNDED]
        self.assertEqual(sorted(names), sorted(MODULE.D077))
        for name in names:
            golden = MODULE.golden_of(MODULE.ROOT, name, MODULE.UNBOUNDED)
            self.assertEqual(MODULE.unbounded(name, golden), MODULE.D077[name])
            for field, other in [("verdict", "success"), ("error_class", "GENERAL?"), ("exit_code", 0)]:
                changed = {"result": {**golden["result"], field: other}}
                with self.assertRaises(SystemExit):
                    MODULE.unbounded(name, changed)


if __name__ == "__main__":
    unittest.main()
