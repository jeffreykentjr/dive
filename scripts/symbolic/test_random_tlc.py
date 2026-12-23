"""Offline tests of the TLC output parser in ``random_tlc``."""

import unittest

import random_tlc


class ParseTest(unittest.TestCase):
    def test_success_takes_the_final_counts(self) -> None:
        output = (
            "Model checking completed. No error has been found.\n"
            "7 states generated, 4 distinct states found, 0 states left on queue.\n"
        )
        self.assertEqual(
            random_tlc.parse(output),
            {"verdict": "success", "distinct": "4", "generated": "7"},
        )

    def test_violation_counts_the_trace_states(self) -> None:
        output = "Error: Invariant Inv is violated.\nState 1: <Initial>\nState 2: <A>\n"
        self.assertEqual(
            random_tlc.parse(output), {"verdict": "violation", "name": "Inv", "depth": 2}
        )

    def test_initial_state_violation_has_depth_one(self) -> None:
        output = "Error: Invariant Inv is violated by the initial state:\nx = 0\n"
        self.assertEqual(random_tlc.parse(output)["depth"], 1)

    def test_deadlock(self) -> None:
        output = "Error: Deadlock reached.\nState 1: <Initial>\n"
        self.assertEqual(random_tlc.parse(output)["name"], "deadlock")

    def test_evaluation_error_is_no_verdict(self) -> None:
        self.assertEqual(random_tlc.parse("Error: Attempted to ...\n"), {"verdict": "none"})

    def test_disagreement_compares_counts_and_depth(self) -> None:
        core = {"verdict": "success", "distinct": "4", "generated": "7"}
        self.assertFalse(random_tlc.disagrees(core, dict(core)))
        self.assertTrue(random_tlc.disagrees(core, {**core, "generated": "8"}))
        self.assertTrue(random_tlc.disagrees(core, {"verdict": "none"}))
        self.assertFalse(random_tlc.disagrees({"verdict": "none", "kind": "x"}, {"verdict": "none"}))


if __name__ == "__main__":
    unittest.main()
