#!/usr/bin/env python3
"""Offline tests of `scoreboard.py`."""

import importlib.util
import json
import re
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest.mock import patch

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
        self.assertEqual(board.scope(set(), text, "INIT Init", "evaluation-error"), "unbounded-choose")
        for verdict in ("", "success", "safety-violation", "assumption-failure"):
            self.assertEqual(board.scope(set(), text, "INIT Init", verdict), "in")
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


class WrongEngine(unittest.TestCase):
    """What a wrong dive's report may not earn."""

    def record(self, outcome):
        lane = board.load_lane()
        model = {"corpus": "examples", "model": "M.cfg", "module": "M.tla", "outcome": outcome,
                 "golden_verdict": "safety-violation", "detail": "", "runs": []}
        probe = {**model, "corpus": "scoreboard", "model": "P.cfg"}
        reports = {s: {"models": [probe, model]} for s in board.STRATEGIES}
        table = {"row": [{"id": "union", "probe": "P.cfg", "detect": "UNION"}], "command": []}
        with tempfile.TemporaryDirectory() as temp:
            (Path(temp) / "M.tla").write_text("---- MODULE M ----\nNext == UNION {}\n====\n")
            return board.build(reports, table, {"examples": Path(temp)}, Path(temp), "", "h", lane)

    def test_a_disagreement_passes_nothing(self):
        for outcome in ("disagree", "timeout", "implementation-error"):
            summary = self.record(outcome)["summary"]
            self.assertEqual(set(summary["rows_passing"].values()), {0}, outcome)
            self.assertEqual(set(summary["answered"].values()), {0}, outcome)

    def test_a_registered_divergence_answers_a_model_but_passes_no_row(self):
        record = self.record("expected-divergence")
        self.assertEqual(set(record["summary"]["rows_passing"].values()), {0})
        self.assertEqual(set(record["summary"]["answered"].values()), {1})

    def test_agreement_passes_both(self):
        summary = self.record("agree")["summary"]
        self.assertEqual(set(summary["rows_passing"].values()), {1})
        self.assertEqual(set(summary["answered"].values()), {1})


def load_wrapper():
    spec = importlib.util.spec_from_file_location("noprop", ROOT / "scripts/dive-without-properties.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class WithoutProperties(unittest.TestCase):
    def test_drops_only_the_property_sections(self):
        cfg = ("\\* PROPERTY in a comment\nSPECIFICATION Spec\nPROPERTIES\n  Live (* INVARIANT *)\n"
               "  Other\nINVARIANT Safe\nPROPERTY Last\n")
        out = load_wrapper().without_properties(cfg)
        self.assertEqual(out, "\\* PROPERTY in a comment\nSPECIFICATION Spec\nINVARIANT Safe\n")

    def test_rewrites_the_configuration_argument_only(self):
        with tempfile.TemporaryDirectory() as temp:
            cfg = Path(temp) / "M.cfg"
            cfg.write_text("INIT I\nPROPERTY P\n")
            args = load_wrapper().arguments(["check", "--config", str(cfg), "M.tla"])
            self.assertEqual((args[0], args[1], args[3]), ("check", "--config", "M.tla"))
            self.assertEqual(Path(args[2]).read_text(), "INIT I\n")
            Path(args[2]).unlink()

    def test_second_blockers_count_only_temporal_models(self):
        lane = board.load_lane()
        model = {"corpus": "examples", "model": "M.cfg", "outcome": "unsupported",
                 "golden_verdict": "success", "detail": "typed model values", "runs": []}
        record = {"models": [{"model": "examples/M.cfg", "scope": "in", "temporal": True}]}
        report = {"implementation": "dive:symbolic", "golden_oracle": "o", "corpora": [],
                  "models": [model, {**model, "model": "N.cfg"}]}
        found = board.after_property(record, [report], "h", lane)
        self.assertEqual(found["strategies"]["symbolic"]["refusals"], [["typed model values", 1]])


class CommandProbes(unittest.TestCase):
    def test_help_alone_never_passes(self):
        rows = {"bounded": "present", "spec-json": "missing", "server": "out: server-mode"}
        self.assertEqual(board.command_grades(rows, {}), {**rows, "bounded": "untested"})
        self.assertEqual(board.command_grades(rows, {"bounded": "agree", "spec-json": "agree"}),
                         {**rows, "bounded": "agree"})
        self.assertTrue({"spec-json", "guided-search"} <= {c["id"] for c in TABLE["command"]})

    def probe(self, mutation=None):
        def run(command, **kwargs):
            code, row = 0, {"format": "dive-symbolic-report-v1"}
            if command[1] == "validate-trace":
                row = {"result": "invalid" if mutation == "replay" else "valid"}
            elif "Deadlock.tla" == command[2].name:
                if "-deadlock" in command and mutation != "deadlock":
                    row.update(verdict="success", distinct=4, generated=4, depth=4)
                else:
                    code = 11
                    row.update(verdict="deadlock", trace_validated=True, depth=4)
            elif "--path-bound" in command and command[-1] == "1" and mutation != "bound":
                row = {"verdict": "bounded-safe", "strategy": "symbolic-path", "model_proved": False,
                       "completed_bounds": [{"path_bound": 1, "bad_prefix": "unsat"}]}
            else:
                code = 0 if mutation == "exit" else 12
                name = "Other" if mutation == "property" else "Inv"
                row.update(verdict="invariant-violation", trace_validated=True,
                           ending={"kind": "invariant", "name": name})
                if "--trace" in command:
                    command[-1].write_text("{}")
                    row.update(depth=3, trace_file=str(command[-1]))
                else:
                    row.update(strategy="symbolic-path", path_depth=2)
            return subprocess.CompletedProcess(command, code, stdout=json.dumps(row))
        with patch.object(board.subprocess, "run", run):
            return board.command_probes(Path("dive"), ROOT / "conformance/golden/tlc-2026.10.06.014338")

    def test_control_and_mutants(self):
        self.assertEqual(self.probe(), dict.fromkeys(
            ("bounded", "json-report", "replay-trace", "no-deadlock"), "agree"))
        for mutation, key in [("bound", "bounded"), ("deadlock", "no-deadlock"),
                              ("property", "json-report"), ("exit", "json-report"),
                              ("replay", "replay-trace")]:
            with self.subTest(mutation=mutation):
                self.assertEqual(self.probe(mutation)[key], "failed")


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

    HELP = ("=== dive check --help ===\nFinite strategies:\n--trace FILE\n"
            "Core options:\n--view V\n-deadlock\n"
            "=== dive validate-trace --help ===\n--trace T\n")

    def test_commands_come_from_the_help_golden(self):
        have = {"source": "release", "subcommand": "check", "flag": "--trace"}
        self.assertEqual(board.command_status(have, self.HELP), "present")
        self.assertEqual(board.command_status({**have, "flag": "--cinit"}, self.HELP), "missing")
        self.assertEqual(board.command_status({**have, "flag": ""}, self.HELP), "missing")

    def test_a_flag_without_the_symbolic_feature_is_missing(self):
        core = {"source": "apalache", "subcommand": "check", "flag": "--view"}
        tool = {"source": "apalache", "subcommand": "validate-trace", "flag": "--trace"}
        self.assertEqual(board.command_status(core, self.HELP), "missing")
        self.assertEqual(board.command_status(tool, self.HELP), "missing")
        self.assertEqual(board.command_status({**core, "source": "manyan"}, self.HELP), "present")
        shared = {**core, "flag": "-deadlock", "shared": True}
        self.assertEqual(board.command_status(shared, self.HELP), "present")
        with self.assertRaises(ValueError):
            board.command_status(core, "=== dive check --help ===\n--view V\n")

    def test_unimplemented_apalache_commands_are_missing(self):
        table = tomllib.loads((board.ROOT / "conformance/scoreboard/rows.toml").read_text())
        golden = (board.ROOT / "crates/dive-cli/tests/golden/command-help.txt").read_text()
        status = {c["id"]: board.command_status(c, golden) for c in table["command"]}
        self.assertEqual((status["example-traces"], status["trace-evaluation"]),
                         ("missing", "missing"))
        self.assertEqual(status["no-deadlock"], "present")
        parser = (board.ROOT / "crates/dive-cli/src/symbolic/options/search.rs").read_text()
        self.assertIn('"-deadlock"', parser)

    def test_apalache_rows_are_dropped_and_totals_kept(self):
        tally = {"oracle": "o", "queries": 2, "totals": {"symbolic": {"agree": 2}}, "rows": [1, 2]}
        self.assertEqual(board.apalache_totals(tally),
                         {"oracle": "o", "queries": 2, "totals": tally["totals"]})

    def test_encoding_is_json(self):
        record = {"schema": 1, "head": "h", "summary": {}, "out_of_scope_reasons": {},
                  "agreement_is": board.AGREEMENT,
                  "commands": {}, "rows": {}, "queue": {}, "models": [
                      {"model": "a", "scope": "in", "blockers": {}, **dict.fromkeys(board.STRATEGIES, "agree")}]}
        self.assertEqual(json.loads(board.encode(record))["texts"], ["agree"])


if __name__ == "__main__":
    unittest.main()
