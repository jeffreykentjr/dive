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
        corpus = MODULE.ROOT / "conformance/corpus" / MODULE.CORPUS / "specifications"
        self.assertEqual(sorted(path.name for path in corpus.iterdir()), sorted(MODULE.INDUCTION))


if __name__ == "__main__":
    unittest.main()
