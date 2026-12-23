#!/usr/bin/env python3
"""Offline tests of `symbolic-lane.py`."""

from __future__ import annotations

import importlib.util
import json
import unittest
from pathlib import Path

SPEC = importlib.util.spec_from_file_location(
    "symbolic_lane", Path(__file__).with_name("symbolic-lane.py")
)
assert SPEC is not None and SPEC.loader is not None
lane = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(lane)


def model(name: str, outcome: str, detail: str | None = None, verdict: str | None = "success") -> dict:
    runs = [{"outcome": outcome, "diffs": [{"field": "verdict", "expected": "a", "actual": "b"}]}]
    return {"corpus": "c", "model": name, "outcome": outcome, "detail": detail,
            "golden_verdict": verdict, "runs": runs}


class Summaries(unittest.TestCase):
    def test_reasons_drop_names_and_positions(self) -> None:
        self.assertEqual(lane.reason_class("no layout for `x` at 12:3-14"), "no layout for _ at N")
        self.assertEqual(
            lane.reason_class("operator `A` is recursive"), lane.reason_class("operator `B` is recursive")
        )

    def test_refusals_are_ranked_and_never_agreement(self) -> None:
        report = {"implementation": "dive:symbolic", "models": [
            model("one", "unsupported", "no `x`"),
            model("two", "unsupported", "no `y`"),
            model("three", "unsupported", "other"),
            model("four", "agree"),
            model("five", "disagree"),
            model("six", "unsupported", "not graded: not an exhaustive model"),
            model("seven", "oracle-error", "no golden", None),
        ]}
        entry = lane.summarize(report)
        self.assertEqual(entry["models"], 5)
        self.assertEqual(entry["ungraded"], {"no golden": 1, "not an exhaustive model": 1})
        self.assertEqual(entry["totals"], {"agree": 1, "disagree": 1, "unsupported": 3})
        self.assertEqual([r["models"] for r in entry["refusals"]], [2, 1])
        self.assertEqual([d["model"] for d in entry["disagreements"]], ["c:five"])

    def test_auto_agreements_are_split_by_engine(self) -> None:
        core = model("one", "agree", "dive: auto selected Core (x)")
        core["runs"][0]["engine"] = "core"
        report = {"implementation": "dive:auto",
                  "models": [core, model("two", "agree", "strategy compiled")]}
        self.assertEqual(
            lane.summarize(report)["agree_answered_by"], {"compiled": 1, "core fallback": 1}
        )

    def test_reports_of_one_strategy_are_merged(self) -> None:
        def part(corpus: str) -> dict:
            one = model("m", "agree", "strategy compiled")
            return {"implementation": "dive:symbolic", "golden_oracle": "o", "corpora": [corpus],
                    "models": [{**one, "corpus": corpus}]}

        entry = lane.record([part("a"), part("b")], "sha")
        self.assertEqual(entry["strategies"]["symbolic"]["models"], 2)
        self.assertEqual(entry["corpora"], 2)
        with self.assertRaises(SystemExit):
            lane.record([part("a"), part("a")], "sha")

    def test_a_large_record_is_written_compactly(self) -> None:
        value = {"x": list(range(20_000))}
        self.assertEqual(json.loads(lane.dump(value)), value)
        self.assertNotIn("\n ", lane.dump(value))


if __name__ == "__main__":
    unittest.main()
