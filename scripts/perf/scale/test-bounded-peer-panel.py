"""Offline checks for the installed symbolic CLI's bounded-panel rows."""

from pathlib import Path
import runpy
import unittest


OUTCOME = runpy.run_path(Path(__file__).with_name("bounded-peer-panel.py"))["dive_outcome"]


class InstalledExitCodes(unittest.TestCase):
    def test_a_stopped_run_is_inconclusive(self):
        report = {"verdict": "stopped", "reason": "memory limit"}
        self.assertEqual(OUTCOME(report, 5, {}, None, None), ("inconclusive", "memory limit"))
        self.assertEqual(OUTCOME(report, 4, {}, None, None)[0], "unclassified")
        self.assertEqual(OUTCOME({}, 124, {}, None, None)[0], "inconclusive")

    def test_a_named_refusal_is_distinct_from_a_usage_error(self):
        report = {"verdict": "unsupported", "reason": "symbolic function index or binder element"}
        self.assertEqual(OUTCOME(report, 3, {}, None, None), ("unsupported", report["reason"]))
        self.assertEqual(OUTCOME(report, 2, {}, None, None)[0], "unclassified")

    def test_an_invariant_violation_still_requires_independent_replay(self):
        row = {"module_sha256": "m", "cfg_sha256": "c", "invariants": ["Inv"], "properties": []}
        ending = {"kind": "invariant", "name": "Inv"}
        report = {"verdict": "invariant-violation", "strategy": "symbolic-path",
                  "query": {"bounds": [5], "source_sha256": ["m", "c"]}, "model_proved": False,
                  "active_properties": ["Inv"], "path_depth": 2, "ending": ending, "trace_validated": True}
        replay = {"exit": 0, "result": "valid", "states": 3}
        self.assertEqual(OUTCOME(report, 12, row, replay, ending), ("Error Inv 3", None))
        self.assertEqual(OUTCOME(report, 12, row, None, ending)[0], "unclassified")
        self.assertEqual(OUTCOME(report, 1, row, replay, ending)[0], "unclassified")


if __name__ == "__main__":
    unittest.main()
