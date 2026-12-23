#!/usr/bin/env python3
"""Offline tests of `scoreboard.py`."""

import importlib.util
import json
import re
import tempfile
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("scoreboard", ROOT / "scripts/scoreboard.py")
board = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(board)
TABLE = tomllib.loads((ROOT / "conformance/scoreboard/rows.toml").read_text(encoding="utf-8"))

MODULE = r"""---- MODULE M ----
EXTENDS Naturals
\* Nat in a comment
(* (* nested *) CHOOSE y : TRUE *)
VARIABLE x
Unused == CHOOSE z : z \notin Nat
NoVal == CHOOSE v : v \notin {1}
Init == x = NoVal
Next == x' \in UNION {{x}}
THEOREM Init => Unused
====
"""
CFG = "INIT Init\nNEXT Next\nCONSTANT NoVal = NoVal\nINVARIANT TypeOK\n"


class Census(unittest.TestCase):
    def test_reads_only_what_the_configuration_reaches(self):
        text = board.reachable([board.strip_comments(MODULE)], CFG)
        found = board.constructs(TABLE["row"], text)
        self.assertIn("union", found)
        self.assertNotIn("nat-int", found)

    def test_a_replaced_choose_stays_in_scope(self):
        text = board.reachable([board.strip_comments(MODULE)], CFG)
        self.assertEqual(board.scope(set(), text, CFG), "in")
        self.assertEqual(board.scope(set(), text, "INIT Init"), "in")
        self.assertEqual(board.scope(set(), text, "INIT Init", False), "unbounded-choose")
        self.assertEqual(board.scope({"Reals"}, "", ""), "reals")

    def test_configuration_forms(self):
        source = "P == [][x' = x]_x\nQ == <>(x = 1)\nOp(a) == a\n"
        cfg = "PROPERTIES P Q\nSYMMETRY S\nCONSTANT Op <- Other\nCONSTANT N = {a_1, a_2}\n"
        found = board.cfg_features(cfg, source, [source])
        for row in ("action-property", "liveness-violated", "symmetry", "operator-override",
                    "typed-model-values", "no-invariant", "no-type-invariant"):
            self.assertIn(row, found)

    def test_every_row_detects_in_its_own_probe(self):
        for row in TABLE["row"]:
            if row["detect"] == "(?!)":
                continue
            directory = (ROOT / "conformance/corpus/scoreboard" / row["probe"]).parent
            sources = "\n".join(p.read_text() for p in sorted(directory.glob("*.tla")))
            self.assertRegex(board.strip_comments(sources), re.compile(row["detect"]), row["id"])


    def test_standard_modules_are_never_taken_from_elsewhere(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "a").mkdir()
            (root / "b").mkdir()
            (root / "a/M.tla").write_text("---- MODULE M ----\nEXTENDS Naturals, Helper\n====\n")
            (root / "b/Helper.tla").write_text("---- MODULE Helper ----\nH == 1\n====\n")
            (root / "b/Naturals.tla").write_text("---- MODULE Naturals ----\n====\n")
            sources, external = board.closure(root / "a/M.tla", root)
        self.assertEqual((len(sources), external), (2, {"Naturals"}))


class Queue(unittest.TestCase):
    def test_counts_every_blocker_and_the_sole_ones(self):
        rows = {"union": {"symbolic": "refused: x"}, "case": {"symbolic": "agree"}}
        first = board.blockers("refused: Nat", {"union", "case"}, rows, "symbolic")
        self.assertEqual(first, ["Nat", "union"])
        models = [
            {"scope": "in", "symbolic": "refused: Nat", "blockers": {"symbolic": first}},
            {"scope": "in", "symbolic": "refused: Nat", "blockers": {"symbolic": ["Nat"]}},
            {"scope": "reals", "symbolic": "refused: Nat", "blockers": {"symbolic": ["Nat"]}},
        ]
        self.assertEqual(board.queue(models, "symbolic"),
                         {"rows": [["union", 1, 1]], "refusals": [["Nat", 2]]})

    def test_a_type_invariant_does_not_count_as_enumeration(self):
        rows = [row for row in TABLE["row"] if row["id"] == "function-set"]
        typed = "TypeOK == f \\in [S -> T]\n"
        self.assertEqual(board.constructs(rows, typed), set())
        self.assertEqual(board.constructs(rows, typed + "Next == f' \\in [S -> T]\n"), {"function-set"})

    def test_an_ungraded_model_is_neither_answered_nor_queued(self):
        rows = {"union": {"symbolic": "refused: x"}}
        found = board.blockers("ungraded", {"union"}, rows, "symbolic")
        self.assertEqual(found, ["union"])
        models = [{"scope": "in", "symbolic": "ungraded", "blockers": {"symbolic": found}}]
        self.assertEqual(board.queue(models, "symbolic"), {"rows": [], "refusals": []})

    def test_core_fallback_never_counts(self):
        lane = board.load_lane()
        model = {"outcome": "agree", "runs": [{"engine": "core"}], "detail": ""}
        self.assertEqual(board.status(model, lane), "core-fallback")

    def test_commands_come_from_the_help_golden(self):
        text = "=== dive check --help ===\n--trace FILE\n"
        have = {"subcommand": "check", "flag": "--trace"}
        self.assertEqual(board.command_status(have, text), "present")
        self.assertEqual(board.command_status({**have, "flag": "--cinit"}, text), "missing")
        self.assertEqual(board.command_status({**have, "flag": ""}, text), "missing")

    def test_apalache_rows_are_dropped_and_totals_kept(self):
        tally = {"oracle": "o", "queries": 2, "totals": {"symbolic": {"agree": 2}}, "rows": [1, 2]}
        self.assertEqual(board.apalache_totals(tally),
                         {"oracle": "o", "queries": 2, "totals": tally["totals"]})

    def test_encoding_is_json(self):
        record = {"schema": 1, "head": "h", "summary": {}, "out_of_scope_reasons": {},
                  "commands": {}, "rows": {}, "queue": {}, "models": [
                      {"model": "a", "scope": "in", "blockers": {}, **dict.fromkeys(board.STRATEGIES, "agree")}]}
        self.assertEqual(json.loads(board.encode(record))["texts"], ["agree"])


if __name__ == "__main__":
    unittest.main()
