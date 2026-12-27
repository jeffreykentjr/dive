#!/usr/bin/env python3
"""Tests for the release campaign scripts under scripts/perf/release/.

  python3 scripts/test-perf-release.py

Standard library only; nothing is measured. Checks that the campaign files
reproduce the fields of the committed 0.1 and 0.2 records, that every Y2
manifest row's expected values equal its cited record and the independent
formulas, that a count mismatch fails the runner and the record builder, and
that gains.py reproduces the ledger's replay table.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REL = os.path.join(ROOT, "scripts", "perf", "release")
RECORDS = os.path.join(REL, "records")
PERF = os.path.join(ROOT, "conformance", "reports", "perf")
sys.path.insert(0, RECORDS)
sys.path.insert(0, os.path.join(REL, "node"))
sys.path.insert(0, os.path.join(ROOT, "scripts", "symbolic"))
import campaign  # noqa: E402
import gains  # noqa: E402
import y2lib  # noqa: E402
import y2run  # noqa: E402
from kvs_history import transaction_history_counts  # noqa: E402


def read(path, mode="r"):
    with open(path, mode) as f:
        return f.read()


def record(name):
    with open(os.path.join(PERF, name)) as f:
        return json.load(f)


def run(script, *args, campaign_name=None, cwd=None):
    env = dict(os.environ)
    env.pop("DIVE_CAMPAIGN", None)
    if campaign_name:
        env["DIVE_CAMPAIGN"] = campaign_name
    return subprocess.run([sys.executable, script, *args], env=env, cwd=cwd or ROOT, capture_output=True, text=True)


CAMPAIGNS = {
    "0.1": ("08a14fba", "2026-11-18"),
    "0.2": ("5bb88063", "2026-11-27"),
}
MEASURES = {"d2": "memory", "d3": "store", "d4": "scaling", "d5": "throughput", "d6": "stop-latency"}


class Campaigns(unittest.TestCase):
    def test_common_fields_match_the_records(self):
        for version, (s8, date) in CAMPAIGNS.items():
            c = campaign.load(os.path.join(REL, f"campaign-{version}.toml"))
            for m, name in MEASURES.items():
                rec = record(f"{date}-release-{m}-{name}-{s8}.json")
                with self.subTest(version=version, measurement=m):
                    for key in ("date", "source", "dive_binary_sha256", "oracle", "corpus"):
                        self.assertEqual(c.get(key), rec[key])
                    host = dict(c.get("host"))
                    if m == "d4":
                        host["binding"] = c.get("d4.host_binding")
                    self.assertEqual(host, rec["host"])
                    self.assertEqual(c.text(f"{m}.deviations"), rec["deviations"])
                    self.assertTrue(rec["raw"]["location"].startswith(c.raw_location("")))
            d2 = record(f"{date}-release-d2-memory-{s8}.json")
            self.assertEqual(c.text("d2.benchmark_set"), d2["command"]["benchmark_set"])
            self.assertEqual(c.text("d2.liveness"), d2["command"]["liveness"])
            d4 = record(f"{date}-release-d4-scaling-{s8}.json")
            for key in ("dive_bench_sha256", "selection", "nodes"):
                self.assertEqual(c.get(f"d4.{key}"), d4[key])
            self.assertEqual(c.text("d4.command"), d4["command"])
            d5 = record(f"{date}-release-d5-throughput-{s8}.json")
            bosco = d5["rows"]["simulation"]["specifications/bosco/bosco.cfg"]
            for key in ("result", "traces_started", "generated", "note"):
                self.assertEqual(c.get(f"d5.bosco.{key}"), bosco[key])

    def test_d7_of_0_1(self):
        c = campaign.load(os.path.join(REL, "campaign-0.1.toml"))
        rec = record("2026-11-18-release-d7-macos-08a14fba.json")
        self.assertEqual(c.text("d7.benchmark_set", source=c.get("d7.source")), rec["command"]["benchmark_set"])
        self.assertEqual(c.text("d7.deviations"), rec["deviations"])
        self.assertEqual(c.raw_location(c.get("d7.raw_archive")), rec["raw"]["location"])
        for k, v in c.get("d7.host").items():
            self.assertEqual(v, rec["host"][k])

    def test_mkrecord_rebuilds_the_0_2_header(self):
        rec = record("2026-11-27-release-d3-store-5bb88063.json")
        with tempfile.TemporaryDirectory() as tmp:
            spec = {k: rec[k] for k in ("measurement", "command", "raw", "deviations", "rows")}
            spec["anchor"] = rec["plan"].split("#")[1]
            with open(os.path.join(tmp, "spec.json"), "w") as f:
                json.dump(spec, f)
            out = os.path.join(tmp, "out.json")
            r = run(os.path.join(RECORDS, "mkrecord.py"), "D3", os.path.join(tmp, "spec.json"), out, campaign_name="0.2")
            self.assertEqual(r.returncode, 0, r.stderr)
            with open(out) as f:
                built = json.load(f)
            for key in ("plan", "date", "source", "dive_binary_sha256", "oracle", "corpus", "host"):
                self.assertEqual(built[key], rec[key])

    def test_d4spec_rebuilds_the_0_2_text(self):
        rec = record("2026-11-27-release-d4-scaling-5bb88063.json")
        summary = {k: v for k, v in rec["summary"].items() if k != "SlushLarge_with_D1_one_worker_time"}
        with tempfile.TemporaryDirectory() as tmp:
            with open(os.path.join(tmp, "d4.json"), "w") as f:
                json.dump({"rows": rec["rows"], "summary": summary, "raw": rec["raw"],
                           "set_sha256": rec["benchmark_set_sha256"]}, f)
            r = run(os.path.join(RECORDS, "d4spec.py"), os.path.join(tmp, "d4.json"), os.path.join(tmp, "spec.json"),
                    campaign_name="0.2")
            self.assertEqual(r.returncode, 0, r.stderr)
            with open(os.path.join(tmp, "spec.json")) as f:
                spec = json.load(f)
        for key in ("command", "deviations", "nodes", "selection", "dive_bench_sha256", "summary"):
            self.assertEqual(spec[key], rec[key], key)

    def test_unset_values_stop_the_build(self):
        c = campaign.load(os.path.join(REL, "campaign-0.3.toml"))
        with self.assertRaises(SystemExit) as stop:
            c.get("date")
        self.assertIn("not set yet", str(stop.exception))
        with self.assertRaises(SystemExit) as stop:
            c.get("host")
        self.assertIn("host.kernel", str(stop.exception))
        self.assertEqual(c.get("oracle"), "tlc-2026.10.06.014338")

    def test_campaign_is_required(self):
        r = run(os.path.join(RECORDS, "mkrecord.py"), "D3", "spec.json", "out.json")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("DIVE_CAMPAIGN", r.stderr)


KVS = {  # keys, values, transactions, symmetry
    "kvs-small": (2, 2, 3, False), "kvs-medium": (3, 3, 2, True), "kvs-large": (3, 2, 3, True),
    "kvs-medium-k4": (4, 3, 2, True), "kvs-medium-k5": (5, 3, 2, True), "kvs-large-v3": (3, 3, 3, True),
    "kvs-2tx-7": (7, 3, 2, True), "kvs-2tx-7-raw": (7, 3, 2, False),
    "kvs-3tx-4": (4, 2, 3, True), "kvs-3tx-5": (5, 2, 3, True), "kvs-3tx-6": (6, 2, 3, True),
    "kvs-3tx-7": (7, 2, 3, True),
}


class Manifest(unittest.TestCase):
    def setUp(self):
        self.m = y2lib.load_manifest()

    def test_expected_values_equal_their_records(self):
        for row in self.m["rows"]:
            with self.subTest(row=row["id"]):
                src = row["counts_from"]
                obj = y2lib.resolve(record(src["record"]), src["path"])
                flat = y2lib.report_view({str(i): v for i, v in enumerate(obj)} if isinstance(obj, list) else obj)
                for k, v in row["expect"].items():
                    if k == "verdict" and k not in flat:
                        continue
                    self.assertTrue(y2lib.same(flat.get(k), v), (k, flat.get(k), v))
                b = row.get("python_baseline")
                if b:
                    got = y2lib.resolve(record(b["record"]), b["path"])[b["wall_key"]]
                    self.assertEqual(got, b["wall_s"])

    def test_kvs_counts_equal_the_history_formula(self):
        rows = {r["id"]: r for r in self.m["rows"]}
        self.assertEqual(set(KVS), {i for i in rows if i.startswith("kvs-")})
        for rid, args in KVS.items():
            distinct, generated = transaction_history_counts(*args)
            self.assertEqual((int(rows[rid]["expect"]["distinct"]), int(rows[rid]["expect"]["generated"])),
                             (distinct, generated), rid)

    def test_tcommit_counts_equal_the_closed_forms(self):
        for row in self.m["rows"]:
            if row["id"].startswith("tcommit-") and row["kind"] in ("search", "occupancy"):
                n = int(row["id"].split("-")[1])
                e = row["expect"]
                self.assertEqual(int(e["distinct"]), 3 ** n + 2 ** n - 1)
                self.assertEqual(int(e["generated"]), 1 + n * (3 ** n + 2 ** (n - 1)))
                self.assertEqual(e["depth"], 2 * n + 1)
                if row["kind"] == "occupancy":
                    self.assertEqual(e["occupancies"], (n + 1) * (n + 2) // 2 + n)

    def test_million_manager_proofs_use_the_archived_predicate_and_current_properties(self):
        source = record("2026-11-21-occupancy-edits.json")
        domains = source["larger_concrete_proof_domains"]
        cert = source["stages"]["reviewed_release"]["certificate"]
        proofs = {r["id"].removeprefix("proof-tcommit-million-"): r for r in self.m["rows"]
                  if r["kind"] == "occupancy-proof"}
        self.assertEqual(set(proofs), {"direct", "retained-original", "retained-stronger"})
        for mode, row in proofs.items():
            with self.subTest(mode=mode):
                archived = domains["one_million"][mode]
                self.assertEqual(archived["exit"], 0)
                self.assertEqual(y2lib.compare(row["expect"], archived), [])
                self.assertEqual(row["python_baseline"]["wall_s"], archived["wall_s"])
                self.assertEqual(y2run.widths(row, [1, 4, 8]), [1])
                inputs = {d["to"]: d for d in row["derive"]}
                cfg = "stronger.cfg" if mode == "retained-stronger" else "original.cfg"
                self.assertIn("{work}/" + cfg, row["command"])
                self.assertEqual(inputs[cfg]["replace"][0][1]["count"], 1_000_000)
                for name in inputs.keys() - {"predicate.json"}:
                    self.assertEqual(inputs[name]["sha256"], domains["source_sha256"][name])
                if mode == "direct":
                    self.assertIn("--prove-inductive", row["command"])
                    self.assertNotIn("predicate.json", inputs)
                else:
                    command = row["command"]
                    self.assertEqual(command[command.index("--verify-predicate") + 1], "{work}/predicate.json")
                    self.assertEqual(json.loads(inputs["predicate.json"]["write"]), cert["value"])
                    self.assertEqual(inputs["predicate.json"]["sha256"], cert["sha256"])
                    self.assertEqual(inputs["predicate.json"]["sha256"], domains["predicate_sha256"])

    def test_occupancy_matches_the_documented_population_runs(self):
        source = record("2026-11-21-source-occupancy.json")
        rows = {int(r["id"].split("-")[1]): r for r in self.m["rows"] if r["kind"] == "occupancy"}
        self.assertEqual(set(rows), {3, 160, 256, 1000, 4096, 8192})
        for n, row in rows.items():
            with self.subTest(managers=n):
                self.assertEqual(y2run.widths(row, [1, 4, 8]), [1])
                self.assertEqual(y2run.widths(row, [4, 8]), [])
                self.assertNotIn("{thread_args}", row["command"])
                run = y2lib.resolve(source, row["python_baseline"]["path"])
                self.assertEqual(run["complete"], f"TCommit-{n}")
                self.assertEqual(run["exit"], 0)
                self.assertEqual(row["derive"][0]["sha256"], source["cases"][run["complete"]]["cfg_sha256"])
                self.assertEqual(row["inputs"][row["command"][2]], source["source"]["module_sha256"]["TCommit.tla"])

    def test_compiled_ladder_uses_public_cold_runs_and_exact_counts(self):
        rows = {r["id"]: r for r in self.m["rows"]}
        cases = {"compiled-tcommit-12", "compiled-kvs-small", "compiled-kvs-medium", "compiled-kvs-large"}
        self.assertEqual({key for key, row in rows.items() if row["kind"] == "compiled"}, cases)
        for key in cases:
            with self.subTest(row=key):
                row = rows[key]
                src = row["python_baseline"]
                sample = y2lib.resolve(record(src["record"]), src["path"])
                self.assertEqual(sample["workers_used"], 1)
                self.assertGreater(sample["compile_seconds"], 0)
                self.assertEqual(sample["verdict"], "success")
                self.assertIn("{thread_args}", row["command"])
                self.assertEqual(row["command"][row["command"].index("--strategy") + 1], "compiled")
                if key == "compiled-tcommit-12":
                    n = 12
                    expected = {"distinct": str(3 ** n + 2 ** n - 1), "generated": str(1 + n * (3 ** n + 2 ** (n - 1))),
                                "depth": 2 * n + 1, "verdict": "success"}
                else:
                    expected = rows[key.removeprefix("compiled-")]["expect"]
                self.assertEqual(y2lib.compare(expected, row["expect"]), [])

    def test_rows_are_well_formed(self):
        ids = [r["id"] for r in self.m["rows"]]
        self.assertEqual(len(ids), len(set(ids)))
        for row in self.m["rows"]:
            with self.subTest(row=row["id"]):
                self.assertIn(row["tier"], ("short", "long"))
                self.assertGreaterEqual(row["timeout_s"], 120)
                self.assertIn("command", row)
                if row["command"] is None:
                    self.assertIn("rust_pending", row)
                for d in row.get("derive", []):
                    self.assertRegex(d["sha256"], "^[0-9a-f]{64}$")
                    if "write" in d:
                        self.assertEqual(hashlib.sha256(d["write"].encode()).hexdigest(), d["sha256"])

    def test_derived_configs_from_the_pinned_corpus(self):
        examples = os.path.join(os.environ.get("DIVE_CACHE_DIR", os.path.expanduser("~/.cache/dive")), "git",
                                "examples", self.m["sources"]["examples"]["commit"], "specifications")
        if not os.path.isdir(examples):
            self.skipTest("pinned Examples corpus not fetched")
        for row in self.m["rows"]:
            for d in row.get("derive", []):
                if not d.get("from", "").startswith("{examples}"):
                    continue
                text = read(d["from"].replace("{examples}", examples))
                for old, new in d["replace"]:
                    self.assertEqual(text.count(old), 1)
                    if isinstance(new, dict):
                        prefix = "rm" if row["id"] == "compiled-tcommit-12" else "r"
                        self.assertEqual(new["numbered"], prefix)
                        new = ", ".join(prefix + str(i + 1) for i in range(new["count"]))
                    text = text.replace(old, new)
                text += d.get("append", "")
                self.assertEqual(hashlib.sha256(text.encode()).hexdigest(), d["sha256"], row["id"])


class Compare(unittest.TestCase):
    def test_induction_cannot_claim_counts_or_a_counterexample(self):
        row = {"proof": "inductive-safety", "failed_obligation": None, "invariants": ["Safe"]}
        expect = {"proof": "inductive-safety", "invariants.0": "Safe"}
        self.assertEqual(y2lib.compare(expect, row), [])
        self.assertEqual(y2lib.compare({"proof": "inductive-safety"}, row), [])
        for edit in [{"distinct_decimal": "0"}, {"generated": 1}, {"depth": 1}, {"trace": []},
                     {"invariants": ["Safe", "Other"]}, {"failed_obligation": "Init inclusion"}]:
            with self.subTest(edit=edit):
                self.assertTrue(y2lib.compare(expect, {**row, **edit}))

    def test_counts_compare_exactly_whatever_the_spelling(self):
        expect = {"verdict": "success", "distinct": "21847450052839212624230656504451736779897953023116436713529106968318864898176",
                  "depth": 321}
        self.assertEqual(y2lib.compare(expect, {"verdict": "success", "distinct": int(expect["distinct"]), "depth": 321}), [])
        self.assertEqual(y2lib.compare(expect, {"verdict": "success", "distinct_decimal": expect["distinct"], "depth": 321}), [])
        off = y2lib.compare(expect, {"verdict": "success", "distinct": int(expect["distinct"]) + 1, "depth": 321})
        self.assertEqual([k for k, _, _ in off], ["distinct"])
        self.assertEqual([k for k, _, _ in y2lib.compare({"depth": 7}, {"depth": 7.0001})], ["depth"])
        self.assertEqual([k for k, _, _ in y2lib.compare({"ok": True}, {"ok": 1})], ["ok"])

    def test_report_parsing(self):
        self.assertEqual(y2lib.parse_output('noise\n{"a": 1}\n{"b": 2}\n'), {"b": 2})
        self.assertEqual(y2lib.parse_output('{"a": 1}\n{"b": 2}\n', "jsonl"), [{"a": 1}, {"b": 2}])
        self.assertIsNone(y2lib.parse_output("no report\n"))

    def test_paths(self):
        doc = {"rows": [{"rung": "a", "engine": "x", "v": 1}, {"rung": "a", "engine": "y", "v": 2}],
               "variants": {"local-1": {"full": {"v": 3}}}, "pairs": [["k", {"v": 4}]]}
        self.assertEqual(y2lib.resolve(doc, "rows[rung=a,engine=y].v"), 2)
        self.assertEqual(y2lib.resolve(doc, "variants.local-1.full.v"), 3)
        self.assertEqual(y2lib.resolve(doc, "pairs[0=k][1].v"), 4)
        with self.assertRaises(KeyError):
            y2lib.resolve(doc, "rows[rung=a].v")


class Runner(unittest.TestCase):
    def test_occupancy_checks_module_and_derived_config_before_running(self):
        def digest(text):
            return hashlib.sha256(text.encode()).hexdigest()

        with tempfile.TemporaryDirectory() as tmp:
            src = os.path.join(tmp, "model")
            with open(src, "w") as f:
                f.write("RM = {r1}")
            row = {"id": "numbered", "inputs": {"{work}/model": digest("RM = {r1}")},
                   "derive": [{"from": "{work}/model", "to": "R3.cfg",
                               "replace": [["r1", {"numbered": "r", "count": 3}]],
                               "sha256": digest("RM = {r1, r2, r3}")}]}
            y2run.derive(row, {"work": tmp}, tmp)
            self.assertEqual(read(os.path.join(tmp, "R3.cfg")), "RM = {r1, r2, r3}")
            row["derive"][0]["sha256"] = "0" * 64
            with self.assertRaisesRegex(y2run.Failure, "derived R3.cfg"):
                y2run.derive(row, {"work": tmp}, tmp)
            with open(src, "w") as f:
                f.write("changed")
            with self.assertRaisesRegex(y2run.Failure, "pinned digest"):
                y2run.derive(row, {"work": tmp}, tmp)

    def test_serial_only_selection_cannot_succeed_without_running(self):
        with tempfile.TemporaryDirectory() as tmp:
            r = run(os.path.join(REL, "node", "y2run.py"), "--threads", "4",
                    "--out", tmp, "--only", "tcommit-3-occupancy")
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("no selected row", r.stderr)

    def test_unknown_rows_stop_the_runner(self):
        with tempfile.TemporaryDirectory() as tmp:
            r = run(os.path.join(REL, "node", "y2run.py"), "--dive", os.path.join(tmp, "dive"),
                    "--out", os.path.join(tmp, "out"), "--only", "no-such-row")
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("unknown row ids", r.stderr)

    def test_a_count_mismatch_fails_the_record(self):
        m = y2lib.load_manifest()
        with tempfile.TemporaryDirectory() as tmp:
            d = os.path.join(tmp, "run")
            os.makedirs(d)
            info = {"engine": "rust", "source": "0" * 40, "dirty": False, "tier": "short", "only": "kvs-small,tcommit-3",
                    "threads": [1], "host": {"cpu": "test", "machine": "x86_64", "kernel": "test", "cpus": [0]},
                    "timeout_factor": 1.0, "sha256": {"dive": "1" * 64}, "started": "2026-12-09T00:00:00Z",
                    "manifest_sha256": hashlib.sha256(read(y2lib.MANIFEST, "rb")).hexdigest()}
            with open(os.path.join(d, "hostinfo.json"), "w") as f:
                json.dump(info, f)
            rows = {r["id"]: r for r in m["rows"]}
            good = {"id": "tcommit-3", "engine": "rust", "threads": 1, "status": "ok", "exit": 0, "wall_s": 1.0,
                    "peak_rss_kib": 1000, "observed": rows["tcommit-3"]["expect"]}
            bad = {"id": "kvs-small", "engine": "rust", "threads": 1, "status": "count-mismatch", "exit": 0,
                   "wall_s": 5.0, "peak_rss_kib": 1000, "argv": ["/home/somebody/dive"],
                   "mismatches": [{"key": "distinct", "expected": "3409605", "observed": "3409606"}]}
            with open(os.path.join(d, "runs.jsonl"), "w") as f:
                f.write(json.dumps(good) + "\n" + json.dumps(bad) + "\n")
            out = os.path.join(tmp, "rec.json")
            r = run(os.path.join(RECORDS, "y2record.py"), "--out", out, d, campaign_name="0.3")
            self.assertEqual(r.returncode, 1, r.stderr)
            with open(out) as f:
                rec = json.load(f)
            self.assertFalse(rec["summary"]["counts_match"])
            self.assertEqual(rec["summary"]["count_mismatch"], ["kvs-small t1"])
            self.assertNotIn("/home/", json.dumps(rec))
            r = run(os.path.join(RECORDS, "gains.py"), "y2", out)
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("mismatch", r.stderr)


class ScaleRecord(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = temp.name
        self.out = os.path.join(self.root, "record.json")
        self.script = os.path.join(RECORDS, "y2record.py")
        self.rows = {r["id"]: r for r in y2lib.load_manifest()["rows"]}
        self.host = {"cpu": "A", "machine": "x86_64", "kernel": "test", "cpus": [0, 1, 2, 3]}

    def shard(self, rid, info=None, sample=None, empty=False):
        folder = tempfile.mkdtemp(dir=self.root)
        data = {"engine": "rust", "source": "0" * 40, "dirty": False, "tier": "short", "only": rid,
                "threads": [1], "host": self.host, "timeout_factor": 1.0, "sha256": {"dive": "1" * 64},
                "started": "2026-12-09T00:00:00Z",
                "manifest_sha256": hashlib.sha256(read(y2lib.MANIFEST, "rb")).hexdigest()}
        data.update(info or {})
        with open(os.path.join(folder, "hostinfo.json"), "w") as f:
            json.dump(data, f)
        row = {"id": rid, "engine": "rust", "threads": 1, "status": "ok", "exit": 0, "wall_s": 1.0,
               "peak_rss_kib": 1000, "observed": self.rows[rid]["expect"]}
        with open(os.path.join(folder, "runs.jsonl"), "w") as f:
            if not empty:
                f.write(json.dumps({**row, **(sample or {})}) + "\n")
        return folder

    def build(self, *dirs):
        return run(self.script, "--out", self.out, *dirs, campaign_name="0.3")

    def test_split_record_retains_commands_and_requires_consistent_provenance(self):
        first = self.shard("tcommit-3")
        second = self.shard("kvs-small", {"threads": [4]}, {"threads": 4})
        result = self.build(first, second)
        self.assertEqual(result.returncode, 0, result.stderr)
        commands = json.loads(read(self.out))["command"].splitlines()
        self.assertEqual(json.loads(read(self.out))["measured_host"], self.host)
        self.assertIn("--only tcommit-3 --threads 1", commands[0])
        self.assertIn("--only kvs-small --threads 4", commands[1])
        for override, msg in [({"host": dict(self.host, cpu="B")}, "host"),
                              ({"sha256": {"dive": "2" * 64}}, "binary"), ({"timeout_factor": 2}, "timeout_factor")]:
            with self.subTest(change=override):
                result = self.build(first, self.shard("kvs-small", override))
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(msg, result.stderr)

    def test_incomplete_and_inconsistent_samples_cannot_pass(self):
        for options, status in [({"empty": True}, "incomplete"), ({"sample": {"status": "skipped"}}, "incomplete"),
                                ({"sample": {"observed": {"depth": 99}}}, "count-mismatch"),
                                ({"sample": {"exit": 1}}, "failed")]:
            with self.subTest(options=options):
                result = self.build(self.shard("tcommit-3", **options))
                self.assertEqual(result.returncode, 1, result.stderr)
                report = json.loads(read(self.out))
                self.assertFalse(report["summary"]["all_ok"])
                self.assertEqual(report["rows"][0]["status"], status)

    def test_runner_preserves_existing_run_directory(self):
        folder = self.shard("tcommit-3")
        before = {name: read(os.path.join(folder, name)) for name in os.listdir(folder)}
        result = run(os.path.join(REL, "node", "y2run.py"), "--out", folder, "--only", "tcommit-3")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("earlier run", result.stderr)
        self.assertEqual(before, {name: read(os.path.join(folder, name)) for name in os.listdir(folder)})


class Gains(unittest.TestCase):
    def test_stage_timings_do_not_become_process_wall_times(self):
        manifest = y2lib.load_manifest()
        rows = {r["id"]: r for r in manifest["rows"]}
        for key in ("mongoraft-induction", "kvs-medium-k4"):
            self.assertIsNone(y2lib.process_baseline(rows[key]))
            rust = {"engine": "rust", "summary": {"counts_match": True},
                    "rows": [{"id": key, "threads": 1, "status": "ok", "wall_s": 120.0}]}
            line = gains.y2(rust, None, manifest, "directional")[-1]
            self.assertIn(" |  | 120.00 s |  | 1 | ", line)
            self.assertIn("No whole-process baseline", line)

    def test_release_ratios_use_the_matching_run(self):
        manifest = y2lib.load_manifest()
        spec = next(r for r in manifest["rows"] if r["id"] == "kvs-large")
        sample = {"id": spec["id"], "workload": spec["workload"], "observed": spec["expect"],
                  "status": "ok", "threads": 4, "wall_s": 2.0}
        rust = {"engine": "rust", "host": {"cpu": "same"}, "summary": {"counts_match": True}, "rows": [sample]}
        one = dict(sample, threads=1, wall_s=40)
        four = dict(sample, wall_s=6)
        python = dict(rust, engine="python", rows=[one, four])

        def ratio(record):
            return gains.y2(rust, record, manifest, "release")[-1].split("|")[4].strip()

        self.assertEqual(ratio(python), "3.0x")
        for other in (None, dict(python, host={"cpu": "different"}), dict(python, rows=[one]),
                      dict(python, measured_host={"cpu": "other"}),
                      dict(python, rows=[dict(four, observed={"verdict": "success"})]),
                      dict(python, rows=[dict(four, workload="a different query")]),
                      dict(python, rows=[dict(four, wall_s=0)])):
            with self.subTest(record=other):
                self.assertEqual(ratio(other), "")

    def test_replay_table_matches_the_ledger(self):
        r = run(os.path.join(RECORDS, "gains.py"), "replay", os.path.join(PERF, "2026-12-08-symbolic-replay-race.json"))
        self.assertEqual(r.returncode, 0, r.stderr)
        with open(os.path.join(ROOT, "docs", "developer", "release-0.3-gains.md")) as f:
            ledger = f.read()
        self.assertIn(r.stdout.strip(), ledger)

    def test_y2_table_uses_the_manifest_baseline(self):
        rust = {"engine": "rust", "standing": "directional", "summary": {"counts_match": True},
                "rows": [{"id": "kvs-large", "threads": 4, "status": "ok", "wall_s": 13.39, "peak_rss_kib": 307200},
                         {"id": "tcommit-3", "threads": 1, "status": "timeout"}]}
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "rust.json")
            with open(path, "w") as f:
                json.dump(rust, f)
            r = run(os.path.join(RECORDS, "gains.py"), "y2", path)
        self.assertEqual(r.returncode, 0, r.stderr)
        rows = r.stdout.strip().splitlines()[2:]
        self.assertEqual(len(rows), 1)
        self.assertTrue(rows[0].startswith("| KVS Large: 3 keys, 2 values, 3 transactions (`kvs-large`) | 133.90 s | 13.39 s | 10x | 4 |"),
                        rows[0])
        self.assertIn("c7i.metal-24xl, `2026-11-20-kvs-large-reference.json`", rows[0])

    def test_write_needs_markers(self):
        with tempfile.TemporaryDirectory() as tmp:
            ledger = os.path.join(tmp, "ledger.md")
            with open(ledger, "w") as f:
                f.write("# Ledger\n\nno markers\n")
            replay = os.path.join(PERF, "2026-12-08-symbolic-replay-race.json")
            r = run(os.path.join(RECORDS, "gains.py"), "replay", replay, "--write", ledger)
            self.assertNotEqual(r.returncode, 0)
            with open(ledger, "w") as f:
                f.write("# Ledger\n\n<!-- gains:replay -->\nold\n<!-- /gains:replay -->\n\nafter\n")
            r = run(os.path.join(RECORDS, "gains.py"), "replay", replay, "--write", ledger)
            self.assertEqual(r.returncode, 0, r.stderr)
            text = read(ledger)
            self.assertNotIn("old", text)
            self.assertIn("| KVS Small (`kvs-small`) |", text)
            self.assertTrue(text.endswith("<!-- /gains:replay -->\n\nafter\n"))


if __name__ == "__main__":
    unittest.main()
