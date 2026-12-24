#!/usr/bin/env python3
"""Offline tests of lowering-differential.py with a fake interpreter."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

SPEC = importlib.util.spec_from_file_location(
    "differential", Path(__file__).with_name("lowering-differential.py")
)
differential = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(differential)

SUCCESS = {"verdict": "success", "counts": {"distinct_states": 3, "states_generated": 4, "depth": 3}}
RIGHT = "ok distinct=3 generated=4 depth=3"


def run(answer: str) -> int:
    """The script's exit status when the interpreter answers `answer`."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        corpus = root / "corpus"
        golden = root / "conformance/golden" / differential.ORACLE / "c"
        corpus.mkdir()
        golden.mkdir(parents=True)
        (root / "conformance/corpora.toml").write_text('[[corpus]]\nid = "c"\npath = "corpus"\n')
        (corpus / "M.tla").write_text("")
        (corpus / "M.cfg").write_text("")
        (golden / "M.cfg.json").write_text(json.dumps(
            {"kind": "tlc-model", "corpus": "c", "model": {"id": "M.cfg"}, "result": SUCCESS}
        ))
        fake = root / "fake"
        fake.write_text(f"#!{sys.executable}\nprint({('R ' + answer)!r})\n")
        fake.chmod(0o755)
        with contextlib.redirect_stdout(io.StringIO()):
            return differential.main(["--root", str(root), "--interpreter", str(fake)])


class Differential(unittest.TestCase):
    def test_the_golden_answer_passes(self):
        self.assertEqual(run(RIGHT), 0)

    def test_a_mutant_that_loses_an_error_or_a_state_fails(self):
        for wrong in ("ok distinct=3 generated=5 depth=3", "eval-error", "crash"):
            self.assertEqual(run(wrong), 1, wrong)

    def test_a_refusal_is_counted_outside_the_strict_corpus_only(self):
        self.assertEqual(run("refused construct"), 0)
        self.assertEqual(differential.judge("x", differential.STRICT, "refused", "refused y"), "differ")

    def test_an_expected_difference_is_pinned_to_its_answer(self):
        name, (answer, _) = next(iter(differential.EXPECTED.items()))
        self.assertEqual(differential.judge(name, "c", "differ", answer), "expected")
        for other in ("crash exit 1", answer + " x"):
            self.assertEqual(differential.judge(name, "c", "differ", other), "differ")

    def test_a_violation_is_compared_by_verdict(self):
        golden = {"result": {"verdict": "safety-violation"}}
        self.assertEqual(differential.compare(golden, "invariant Inv"), "agree")
        self.assertEqual(differential.compare(golden, RIGHT), "differ")


if __name__ == "__main__":
    unittest.main()
