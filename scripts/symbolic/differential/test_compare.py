#!/usr/bin/env python3
"""Offline tests of compare.py's `[[mask]]` rules and of the digests they reach.

    python3 -I scripts/symbolic/differential/test_compare.py

They build small streams and tables in memory and run no engine.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import compare  # noqa: E402
import digest  # noqa: E402

RANKS = compare.load_gates()[0]
ENTRY = {"id": "masked", "kind": "source"}
ENVELOPE = dict(entry="masked", kind="source", revision=0, attempt=0, trial=0)
GATES = [dict(entries=["*"], slice="test", through="end")]


def stream(query, verdict="success", bound=4):
    """input, result and end, with the result row carrying `query`."""
    row = dict(verdict=verdict, distinct=2, query=dict(query, bounds=[bound]))
    return [dict(seq=0, stage="input", **ENVELOPE, sha256="00", bytes=1, options={}),
            dict(seq=1, stage="result", **ENVELOPE, row=row),
            dict(seq=2, stage="end", **ENVELOPE, exit=0)]


V1 = dict(format="receipt-v1", input_sha256="aa", exporter_sha256="bb")
V2 = dict(format="receipt-v2", input_sha256="cc")
MASK = dict(id="receipt", entries=["masked"], stage="result", field="row.query",
            keys=["format", "input_sha256", "exporter_sha256"], python="v1", rust="v2", slice="T")


def judge(port, masks=(MASK,), entry=ENTRY):
    return compare.judge_port(entry, stream(V1), port, GATES, None, RANKS, compare.volatile(), (), masks)


def faults(**changes):
    mask = {key: value for key, value in {**MASK, **changes}.items() if key != "slice" and value is not None}
    return compare.mask_faults(mask, RANKS, {"masked", "other"})


class Judging(unittest.TestCase):
    def test_masked_keys_agree_and_the_report_names_the_mask(self):
        outcome = judge(stream(V2))
        self.assertEqual(outcome["status"], "agree")
        self.assertEqual(outcome["compared"], 3)
        self.assertIn("masked: receipt (normalize/T.toml)", compare.report("masked", None, outcome))

    def test_without_the_mask_the_receipt_diverges(self):
        outcome = judge(stream(V2), masks=())
        self.assertEqual((outcome["status"], outcome["field"]), ("diverged", "row.query.format"))

    def test_an_unmasked_key_of_the_same_field_still_diverges(self):
        self.assertEqual(judge(stream(V2, bound=5))["status"], "diverged")

    def test_another_field_of_the_masked_event_still_diverges(self):
        self.assertEqual(judge(stream(V2, verdict="violation"))["status"], "diverged")

    def test_an_entry_the_mask_does_not_name_still_diverges(self):
        other = {"id": "other", "kind": "source"}
        port = [{**event, "entry": "other"} for event in stream(V2)]
        oracle = [{**event, "entry": "other"} for event in stream(V1)]
        outcome = compare.judge_port(other, oracle, port, GATES, None, RANKS, compare.volatile(), (), [MASK])
        self.assertEqual(outcome["status"], "diverged")
        self.assertNotIn("masked", outcome)

    def test_a_masked_key_absent_on_one_side_agrees(self):
        # The oracle's query has exporter_sha256 and the port's has not.
        port = stream(dict(V1, format="receipt-v2"))
        del port[1]["row"]["query"]["exporter_sha256"]
        self.assertEqual(judge(port)["status"], "agree")
        outcome = judge(port, masks=[{**MASK, "keys": ["format", "input_sha256"]}])
        self.assertEqual((outcome["status"], outcome["field"]), ("diverged", "row.query.exporter_sha256"))

    def test_an_unmasked_key_absent_on_one_side_still_diverges(self):
        port = stream(V2)
        port[1]["row"]["query"]["extra"] = "only in the port"
        outcome = judge(port)
        self.assertEqual((outcome["status"], outcome["field"]), ("diverged", "row.query.extra"))
        oracle_only = stream(V2)
        del oracle_only[1]["row"]["query"]["bounds"]
        self.assertEqual(judge(oracle_only)["status"], "diverged")

    def test_the_mask_applies_only_at_its_stage(self):
        self.assertEqual(judge(stream(V2), masks=[{**MASK, "stage": "refusal"}])["status"], "diverged")


class Faults(unittest.TestCase):
    def test_the_sample_mask_is_sound(self):
        self.assertEqual(faults(), [])

    def test_a_reason_may_replace_the_python_and_rust_texts(self):
        self.assertEqual(faults(python=None, rust=None, reason="why"), [])

    def test_missing_parts(self):
        for key in ("id", "stage", "field", "keys", "entries", "python"):
            with self.subTest(key=key):
                self.assertNotEqual(faults(**{key: None}), [])

    def test_patterns_and_unknown_entries(self):
        for changes in (dict(entries=["mask*"]), dict(entries=["no-such-entry"]), dict(entries=[]),
                        dict(field="row.*"), dict(field="row..query"), dict(keys=["form*"]),
                        dict(keys=["query.format"]), dict(keys=[]), dict(stage="nowhere"),
                        dict(stage="layer"), dict(stage="input")):
            with self.subTest(changes=changes):
                self.assertNotEqual(faults(**changes), [])

    def test_keys_that_carry_the_outcome(self):
        for key in compare.PROTECTED:
            with self.subTest(key=key):
                self.assertNotEqual(faults(field="row", keys=[key]), [])

    def test_loading_rejects_a_duplicate_id_and_a_faulty_mask(self):
        good = {key: value for key, value in MASK.items() if key != "slice"}
        load = lambda *tables: compare.load_masks(  # noqa: E731
            RANKS, [(Path(f"T{n}.toml"), table) for n, table in enumerate(tables)], {"masked"})
        self.assertEqual([mask["slice"] for mask in load({"mask": [good]})], ["T0"])
        with self.assertRaises(compare.Harness):
            load({"mask": [good]}, {"mask": [good]})
        with self.assertRaises(compare.Harness):
            load({"mask": [{**good, "keys": ["verdict"]}]})

    def test_a_normalize_file_may_hold_masks(self):
        self.assertIn("mask", compare.NORMALIZE_TABLES)

    def test_the_repository_masks_load(self):
        compare.load_masks(RANKS)


class Digests(unittest.TestCase):
    def test_drops_name_the_masked_keys_of_the_named_entries(self):
        self.assertEqual(compare.mask_drops("masked", [MASK]),
                         ["result.row.query.exporter_sha256", "result.row.query.format",
                          "result.row.query.input_sha256"])
        self.assertEqual(compare.mask_drops("other", [MASK]), [])

    def test_a_masked_record_freezes_what_both_engines_share(self):
        drop = [*digest.drop_list(), *compare.mask_drops("masked", [MASK])]
        frozen = digest.frozen_groups(stream(V1), stream(V2), 3, drop)
        self.assertEqual(sum(record[5] for record in frozen), 3)
        with self.assertRaises(compare.Harness):
            digest.frozen_groups(stream(V1), stream(V2), 3, digest.drop_list())
        with self.assertRaises(compare.Harness):
            digest.frozen_groups(stream(V1), stream(V2, bound=5), 3, drop)

    def test_check_names_a_record_whose_drop_differs_from_the_masks(self):
        corpus = {"masked": dict(ENTRY, revisions=[["M.tla", "M.cfg"]])}
        record = dict(entry="masked", gate='through = "end"', documents=["ab"])
        masked = dict(record, drop=compare.mask_drops("masked", [MASK]))
        self.assertEqual(digest.stale_records(corpus, GATES, [("test", [masked])], [MASK]), [])
        self.assertEqual(len(digest.stale_records(corpus, GATES, [("test", [record])], [MASK])), 1)
        self.assertEqual(len(digest.stale_records(corpus, GATES, [("test", [masked])], [])), 1)


if __name__ == "__main__":
    unittest.main()
