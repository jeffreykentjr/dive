#!/usr/bin/env python3
"""Offline tests of digest.py's record rules: `check` and the target directory default.

    python3 -I scripts/symbolic/differential/test_digest.py

They build small corpora, gates and frozen files in memory and run no engine.
"""

import os
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import compare  # noqa: E402
import digest  # noqa: E402


def entry(name, revisions=1):
    return {"id": name, "kind": "source", "revisions": [["M.tla", "M.cfg"]] * revisions}


def gate(slice_, entries, **position):
    return {"slice": slice_, "entries": entries, **(position or {"through": "input"})}


def record(name, gate_text='through = "input"', documents=("ab",)):
    return {"entry": name, "gate": gate_text, "documents": list(documents)}


class StaleRecords(unittest.TestCase):
    def setUp(self):
        self.corpus = {name: entry(name) for name in ("a", "b")}
        self.gates = [gate("H3", ["*"]), gate("K1", ["a"], through="end")]

    def test_every_named_entry_recorded_once_is_current(self):
        files = [("H3", [record("b")]), ("K1", [record("a", 'through = "end"')])]
        self.assertEqual(digest.stale_records(self.corpus, self.gates, files), [])

    def test_an_entry_without_a_record_is_stale(self):
        files = [("K1", [record("a", 'through = "end"')])]
        self.assertEqual(digest.stale_records(self.corpus, self.gates, files),
                         ["b has no frozen record; gates of H3 name it"])

    def test_a_record_its_slice_no_longer_names_is_stale(self):
        files = [("H3", [record("b")]), ("K1", [record("a", 'through = "end"'), record("b")])]
        self.assertEqual(digest.stale_records(self.corpus, self.gates, files),
                         ["K1.json: b is not named by gates/K1.toml"])

    def test_a_record_at_an_old_gate_text_is_stale(self):
        files = [("H3", [record("b")]), ("K1", [record("a")])]
        self.assertEqual(digest.stale_records(self.corpus, self.gates, files),
                         ['K1.json: a was frozen at through = "input", but gates/K1.toml now says through = "end"'])

    def test_a_missing_document_digest_is_stale(self):
        self.corpus["b"] = entry("b", revisions=2)
        files = [("H3", [record("b", documents=("ab", None))]), ("K1", [record("a", 'through = "end"')])]
        self.assertEqual(digest.stale_records(self.corpus, self.gates, files),
                         ["H3.json: b lacks a document digest for some revision"])

    def test_a_record_of_an_unknown_entry_is_stale(self):
        files = [("H3", [record("b"), record("gone")]), ("K1", [record("a", 'through = "end"')])]
        self.assertEqual(digest.stale_records(self.corpus, self.gates, files),
                         ["H3.json: gone is not a corpus entry"])

    def test_self_mode_gates_ask_for_no_record(self):
        self.gates.append(dict(gate("S1", ["c"]), mode="self"))
        self.corpus["c"] = entry("c")
        files = [("H3", [record("b"), record("c")]), ("K1", [record("a", 'through = "end"')])]
        self.assertEqual(digest.stale_records(self.corpus, self.gates, files), [])


class FurthestHere(unittest.TestCase):
    """An entry is frozen by the slice whose gate goes furthest; ties freeze it in both."""

    def setUp(self):
        envelope = dict(entry="a", kind="source", revision=0, attempt=0, trial=0)
        self.oracle = [dict(seq=0, stage="input", **envelope), dict(seq=1, stage="spec", **envelope),
                       dict(seq=2, stage="end", **envelope)]
        self.ranks = {"input": 0, "spec": 1, "end": 2}
        self.every = [gate("H3", ["*"]), gate("K1", ["a"], through="end")]

    def test_a_later_gate_elsewhere_takes_the_entry(self):
        self.assertFalse(digest.furthest_here(1, entry("a"), self.every, self.oracle, self.ranks))

    def test_the_furthest_gate_keeps_it(self):
        self.assertTrue(digest.furthest_here(3, entry("a"), self.every, self.oracle, self.ranks))

    def test_an_equal_gate_elsewhere_keeps_it_in_both(self):
        every = [gate("H3", ["*"]), gate("K1", ["a"])]
        self.assertTrue(digest.furthest_here(1, entry("a"), every, self.oracle, self.ranks))


class ReleaseDir(unittest.TestCase):
    def test_cargo_target_dir_is_where_cargo_builds(self):
        with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": "/tmp/elsewhere"}):
            self.assertEqual(compare.release_dir(), Path("/tmp/elsewhere/release"))

    def test_without_it_the_repository_target(self):
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertEqual(compare.release_dir(), compare.REPO / "target/release")


if __name__ == "__main__":
    unittest.main()
