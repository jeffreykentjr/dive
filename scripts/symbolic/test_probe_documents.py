#!/usr/bin/env python3
"""Offline tests of probe_documents.py: materializing entries, `refresh`, `check` and the defaults.

    python3 -I scripts/symbolic/test_probe_documents.py

They build small entries and records in memory or in temporary directories, use a fake exporter
written in Python, and run no engine. The last test reads the committed records and corpus.
"""

import argparse
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("probe_documents", HERE / "probe_documents.py")
documents = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(documents)


def entry(name, revisions=1, files=None):
    return {"id": name, "kind": "source", "revisions": [["M.tla", "M.cfg"]] * revisions, "files": files or {}}


def record(name, digests=("ab",)):
    return {"entry": name, "gate": 'through = "end"', "documents": list(digests), "events": 3}


class Materialize(unittest.TestCase):
    def setUp(self):
        self.work = tempfile.TemporaryDirectory()
        self.root = Path(self.work.name)
        (self.root / "corpus").mkdir()
        (self.root / "corpus/Spec.tla").write_text("x = 1 /\\ y = 2\n")
        self.roots = dict(repo=self.root, examples=self.root / "corpus", recomp=None)

    def tearDown(self):
        self.work.cleanup()

    def test_inline_text_and_replaced_sources(self):
        files = {"M.cfg": {"text": "INIT Init\n"},
                 "M.tla": {"from": "examples:Spec.tla", "replace": [["y = 2", "y = 3"]]},
                 "sub/Copy.tla": "repo:corpus/Spec.tla"}
        out = self.root / "out"
        documents.materialize(entry("e", files=files), out, self.roots)
        self.assertEqual((out / "M.cfg").read_text(), "INIT Init\n")
        self.assertEqual((out / "M.tla").read_text(), "x = 1 /\\ y = 3\n")
        self.assertEqual((out / "sub/Copy.tla").read_text(), "x = 1 /\\ y = 2\n")

    def test_a_replacement_must_match_once(self):
        files = {"M.tla": {"from": "examples:Spec.tla", "replace": [["= ", "=="]]}}
        with self.assertRaisesRegex(documents.Refused, "expected one occurrence"):
            documents.materialize(entry("e", files=files), self.root / "out", self.roots)

    def test_an_unavailable_or_unknown_root_is_named(self):
        with self.assertRaisesRegex(documents.Refused, "the recomp corpus is not available"):
            documents.materialize(entry("e", files={"M.tla": "recomp:x.tla"}), self.root / "out", self.roots)
        with self.assertRaisesRegex(documents.Refused, "unknown file root 'web'"):
            documents.materialize(entry("e", files={"M.tla": "web:x.tla"}), self.root / "out", self.roots)

    def test_export_writes_one_document_per_revision_and_names_a_refusal(self):
        exporter = self.root / "exporter"
        exporter.write_text(f"#!{sys.executable}\nimport sys\n"
                            "if sys.argv[1] == 'Bad.tla': sys.exit('no')\nprint(sys.argv[1:])\n")
        exporter.chmod(0o755)
        item = entry("e", files={"M.tla": {"text": "m"}, "M.cfg": {"text": "c"}})
        item["revisions"] = [["M.tla", "M.cfg"], ["M.tla", "N.cfg"]]
        written = documents.export(item, self.root / "out", self.roots, str(exporter))
        self.assertEqual([path.name for path in written], ["revision-0.json", "revision-1.json"])
        self.assertEqual(written[1].read_text(), "['M.tla', 'N.cfg']\n")
        item["revisions"] = [["Bad.tla", "M.cfg"]]
        with self.assertRaisesRegex(documents.Refused, "the exporter refused Bad.tla M.cfg: no"):
            documents.export(item, self.root / "out", self.roots, str(exporter))


class Refresh(unittest.TestCase):
    def test_only_the_documents_move(self):
        records = [record("a", ["old"]), record("b", ["same"])]
        fresh, moved = documents.refresh_records(records, {"a": ["new"], "b": ["same"]})
        self.assertEqual(moved, 1)
        self.assertEqual(fresh, [{**records[0], "documents": ["new"]}, records[1]])

    def test_a_revision_count_change_is_refused(self):
        with self.assertRaisesRegex(documents.Refused, "a: 2 documents for 1 revisions"):
            documents.refresh_records([record("a")], {"a": ["x", "y"]})

    def test_render_writes_one_record_per_line_and_reads_back(self):
        header = {"format": "dive-probe-digests-v1", "slice": "K1"}
        text = documents.render(header, [record("a"), record("b")])
        self.assertEqual(len(text.splitlines()), 4)
        self.assertEqual(json.loads(text), {**header, "entries": [record("a"), record("b")]})

    def test_render_keeps_the_evidence_limit(self):
        with mock.patch.object(documents, "LIMIT", 50), self.assertRaisesRegex(documents.Refused, "evidence policy"):
            documents.render({"slice": "K1"}, [record("a"), record("b")])


class Check(unittest.TestCase):
    corpus = {"a": entry("a"), "b": entry("b", revisions=2)}

    def test_current_records_pass(self):
        files = [("K1", [record("a")]), ("H3", [record("b", ["x", "y"])])]
        self.assertEqual(documents.stale_records(self.corpus, files), [])

    def test_an_unknown_entry_and_a_missing_digest_are_named(self):
        files = [("K1", [record("gone"), record("b", ["x"]), record("b", ["x", None])])]
        self.assertEqual(documents.stale_records(self.corpus, files), [
            "K1.json: gone is not a corpus entry",
            "K1.json: b lacks a document digest for some revision",
            "K1.json: b lacks a document digest for some revision",
        ])

    def test_a_duplicate_corpus_entry_is_refused(self):
        with tempfile.TemporaryDirectory() as work:
            for name in ("A.toml", "B.toml"):
                Path(work, name).write_text('[[entry]]\nid = "same"\nkind = "source"\nrevisions = []\n')
            with self.assertRaisesRegex(documents.Refused, "B.toml: duplicate corpus entry same"):
                documents.load_corpus(Path(work))

    def test_the_committed_records_match_the_committed_corpus(self):
        files = [(path.stem, json.loads(path.read_text())["entries"]) for path in documents.frozen_files()]
        self.assertTrue(files)
        self.assertEqual(documents.stale_records(documents.load_corpus(), files), [])


class Defaults(unittest.TestCase):
    def test_cargo_target_dir_is_where_cargo_builds(self):
        with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": "/elsewhere/t"}):
            self.assertEqual(documents.release_dir(), Path("/elsewhere/t/release"))

    def test_without_it_the_repository_target(self):
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertEqual(documents.release_dir(), documents.REPO / "target/release")

    def test_given_roots_win(self):
        args = argparse.Namespace(examples=Path("/e"), recomp=Path("/r"))
        self.assertEqual(documents.roots_of(args), dict(repo=documents.REPO, examples=Path("/e"), recomp=Path("/r")))

    def test_a_usage_error_exits_2(self):
        with mock.patch("sys.stderr"), self.assertRaises(SystemExit) as raised:
            documents.main(["bogus"])
        self.assertEqual(raised.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
