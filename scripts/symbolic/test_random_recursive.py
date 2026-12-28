"""Offline tests of the generator and the comparison in ``random_recursive``."""

import tempfile
import unittest
from pathlib import Path

import random_recursive as r

SUCCESS = {"verdict": "success", "distinct": "4", "generated": "7"}
VIOLATION = {"verdict": "violation", "name": "Inv", "depth": 2}
ERROR = {"verdict": "none"}


class GenerateTest(unittest.TestCase):
    def test_a_seed_gives_one_model(self) -> None:
        self.assertEqual(r.Model(7).source(), r.Model(7).source())
        self.assertNotEqual(r.Model(7).source(), r.Model(8).source())

    def test_the_seeds_cover_every_shape(self) -> None:
        text = "\n".join(r.Model(seed).source() for seed in range(300))
        for shape in (
            "SUBSET (1..3)] ==", "LET g[n ", "h == g IN h[a]", "\\div", "EXCEPT", "[x']", "|-> 7]",
            "\\in Nat] ==", "\\in Int] ==",
        ):
            self.assertIn(shape, text)

    def test_files_are_written(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            r.generate(Path(folder), 3, 2)
            self.assertEqual(
                sorted(p.name for p in Path(folder).iterdir()), ["R3.cfg", "R3.tla", "R4.cfg", "R4.tla"]
            )


class CompareTest(unittest.TestCase):
    def test_counts_must_agree(self) -> None:
        self.assertEqual(r.compare(SUCCESS, dict(SUCCESS), 0), ("success", False))
        self.assertTrue(r.compare(SUCCESS, {**SUCCESS, "generated": 8}, 0)[1])

    def test_a_refusal_never_disagrees(self) -> None:
        for tlc in (SUCCESS, VIOLATION, ERROR):
            self.assertEqual(r.compare(tlc, {"verdict": "unsupported"}, 3), ("refused", False))

    def test_no_verdict_where_tlc_stops(self) -> None:
        self.assertTrue(r.compare(ERROR, dict(SUCCESS), 0)[1])
        self.assertTrue(r.compare(ERROR, {"verdict": "violation", "depth": 2}, 1)[1])
        self.assertFalse(r.compare(ERROR, {"verdict": "evaluation-error"}, 1)[1])

    def test_an_internal_error_always_disagrees(self) -> None:
        self.assertTrue(r.compare(SUCCESS, {"verdict": "unsupported"}, 4)[1])
        self.assertTrue(r.compare(SUCCESS, {}, 101)[1])

    def test_a_violation_has_the_same_depth(self) -> None:
        self.assertFalse(r.compare(VIOLATION, {"verdict": "violation", "depth": 2}, 1)[1])
        self.assertTrue(r.compare(VIOLATION, {"verdict": "violation", "depth": 3}, 1)[1])
        self.assertTrue(r.compare(SUCCESS, {"verdict": "violation", "depth": 2}, 1)[1])

    def test_only_the_registered_differences_of_core_pass(self) -> None:
        outside = {"verdict": "none", "output": "In applying the function (0 :> TRUE), the first argument is: -1"}
        self.assertTrue(r.registered(outside, SUCCESS))
        self.assertFalse(r.registered(ERROR, SUCCESS))
        self.assertFalse(r.registered(outside, VIOLATION))
        shown = {"verdict": "invariant-violation", "counterexample": {"validation": "valid"}}
        self.assertTrue(r.registered(outside, shown))
        self.assertFalse(r.registered(ERROR, shown))
        self.assertFalse(r.registered(SUCCESS, shown))
        self.assertTrue(r.registered({"verdict": "none", "output": "a Java StackOverflowError"}, SUCCESS))
        self.assertTrue(r.registered(SUCCESS, {**SUCCESS, "generated": 6}))
        self.assertFalse(r.registered(SUCCESS, {**SUCCESS, "generated": 8}))
        self.assertFalse(r.registered(SUCCESS, {**SUCCESS, "distinct": 3, "generated": 6}))

    def test_core_reports_nest_their_counts(self) -> None:
        row = r.flat({"verdict": "success", "statistics": {"distinct": 4, "generated": 7}})
        self.assertEqual(r.compare(SUCCESS, row, 0), ("success", False))


if __name__ == "__main__":
    unittest.main()
