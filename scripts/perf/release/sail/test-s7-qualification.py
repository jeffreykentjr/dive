#!/usr/bin/env python3
"""Mock S7 gate records and MCP failures, with no Sail or TLC process."""

import copy
import json
from pathlib import Path
import runpy
import shutil
import socket
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
QUALIFY = runpy.run_path(HERE / "s7-qualify.py")
RUNNER = runpy.run_path(HERE / "s7.py")
CHAIN = runpy.run_path(HERE / "s7-chain-0.3.py")
BENCHMARK = RUNNER["st"]


def measure(**fields):
    return {"wall_ms": 10, "rss_kb": 100, "daemon_hwm_kb": 100,
            "outcome": "refuted", "agrees": True, "cache_hit": False,
            "trace_validated": True, "execution": "completed", "completion": "none",
            "distinct": None, **fields}


class ReleaseChain(unittest.TestCase):
    def test_every_linked_dive_crate_uses_the_exact_revision(self):
        revision = "a" * 40
        url = f"git+https://github.com/jeffreykentjr/dive?rev={revision}#{revision}"
        metadata = {"packages": [{"name": "dive-api", "source": url},
                                 {"name": "dive-trace", "source": url}]}
        CHAIN["linked_revision"](metadata, revision)
        for source in (None, url.replace("/dive?", "/dive-other?"), url.replace(f"#{revision}", "#" + "b" * 40)):
            metadata["packages"][1]["source"] = source
            with self.assertRaisesRegex(ValueError, "dive-trace does not link"):
                CHAIN["linked_revision"](metadata, revision)

    def test_native_smoke_checks_cold_and_warm_results_with_an_empty_path(self):
        with tempfile.TemporaryDirectory() as temporary:
            out = Path(temporary)
            data = out / "data"
            golden = {"violated_property": "Safety", "distinct": 4}
            digest = "b" * 64
            response = {"outcome": "refuted",
                        "native_report": {"property": "Safety", "statistics": {"distinct": 4}},
                        "validations": [{"result": "valid"}]}

            def run(command, *, env=None, artifact=None):
                if command[2] == HERE / "s7.py":
                    fixture = data / "fixtures/DieHard"
                    fixture.mkdir(parents=True)
                    (fixture / "fixture.json").write_text(json.dumps({"golden": golden}))
                    return
                self.assertEqual(env.get("PATH"), "")
                warm = artifact.stem.endswith("warm")
                if command[2] == "symbolic-check":
                    key = Path(env["DIVE_SYMBOLIC_PROOF_KEY"])
                    self.assertEqual(key.stat().st_mode & 0o777, 0o600)
                    self.assertEqual(len(key.read_bytes()), 32)
                    row = ({"format": "dive-property-proof-v1", "proof": "inductive-safety",
                            "reused_obligations": int(warm)} if "--property-proof" in command else
                           {"format": "dive-source-obligations-v1", "result": "proved", "retained": int(warm)})
                else:
                    row = {"output": {"result": {"outcome": "completed", "cache_hit": warm, "cache_key": digest,
                                                 "worker_sha256": digest, "request_sha256": digest, "response": response}}}
                artifact.write_text(json.dumps(row))

            CHAIN["smoke"](run, out, data, out / "dive", out / "sail")
            self.assertFalse((out / "proofs/key").exists())
            self.assertTrue((out / "temporal-receipt/warm.json").exists())
            cold = json.loads((out / "temporal-receipt/cold.json").read_text())["output"]["result"]
            warm = json.loads((out / "temporal-receipt/warm.json").read_text())["output"]["result"]
            warm["request_sha256"] = "c" * 64
            with self.assertRaisesRegex(ValueError, "changed its request_sha256"):
                CHAIN["matching_receipts"](cold, warm, golden)


class Qualification(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.timing = {
            "latency": [], "loop": [], "first": [], "through": [], "only": [], "ratio": [],
        }
        for name in QUALIFY["LATENCY_FIXTURES"]:
            fixture = self.root / "fixtures" / name
            fixture.mkdir(parents=True)
            (fixture / "fixture.json").write_text('{"golden":{"verdict":"safety-violation"}}')
        for rep in range(1, 6):
            for name in sorted(QUALIFY["LATENCY_FIXTURES"]):
                self.timing["latency"].append({"rep": rep, "fixture": name, **{
                    path: measure(wall_ms=100 if path == "tlc" else 10)
                    for path in QUALIFY["LATENCY_PATHS"]
                }})
            loop = {"rep": rep, "n": 100, "mix": sorted(QUALIFY["LOOP_FIXTURES"])}
            for path in QUALIFY["LOOP_PATHS"]:
                loop[path] = {"jobs": 100, "disagreements": 0, "cache_hits": 0,
                              "total_ms": 100 if path == "tlc" else 10,
                              "median_ms": 1, "p90_ms": 1, "max_ms": 1, "daemon_hwm_kb": 100}
            self.timing["loop"].append(loop)
            self.timing["first"].append({"rep": rep, "fixture": "DieHard",
                                         "first": measure(), "second": measure()})
            self.timing["only"].append({"rep": rep, "bounded": measure(
                execution="completed", outcome="stopped", completion="none",
                native_verdict="stopped", stopped_resource="states", distinct=1_000_000),
                **{name: measure(execution="completed", outcome="valid", rc=0)
                   for name in QUALIFY["VALIDATIONS"]}})
            case = {"jobs": 100, "agreed": 100, "disagreements": 0, "failures": [],
                    "busy": 0, "busy_diagnostics": {}, "total_ms": 10, "jobs_per_s": 500,
                    "daemon_hwm_kb": 100, "cache_hits": 0}
            saturated = dict(case, agreed=99, busy=1,
                             busy_diagnostics={sorted(RUNNER["BUSY"])[0]: 1})
            self.timing["through"].append({"rep": rep, "n": 100, "tlc-c2": case.copy(),
                                          "serve-c2": case.copy(), "serve-c8": saturated})
            for name in sorted(QUALIFY["RATIO_FIXTURES"]):
                self.timing["ratio"].append({"rep": rep, "fixture": name,
                                             "embedded": measure(worker_body_ms=8), "dive": measure()})

    def write(self, label="run", timing=None):
        for part, rows in (self.timing if timing is None else timing).items():
            (self.root / f"s7-{part}-{label}.jsonl").write_text(
                "".join(json.dumps(row) + "\n" for row in rows))

    def grade(self, replay=None):
        self.write()
        return QUALIFY["grade"](self.root, "run", replay)["failures"]

    def test_complete_fresh_and_replayed_results(self):
        replay = copy.deepcopy(self.timing)
        for row in replay["latency"]:
            for path in ("serve", "mcp"):
                row[path]["cache_hit"] = True
        for row in replay["loop"]:
            for path in QUALIFY["REPLAY_PATHS"]:
                row[path]["cache_hits"] = 96
        self.write("replay", replay)
        self.assertEqual(self.grade("replay"), [])

    def test_disagreements_and_stops_cannot_pass(self):
        self.timing["first"][0]["first"]["agrees"] = False
        self.timing["only"][0]["bounded"]["stopped_resource"] = "time"
        self.timing["only"][1]["DieHard-validate"]["outcome"] = "invalid"
        self.timing["latency"][0]["execute"]["trace_validated"] = False
        self.timing["through"][0]["serve-c2"].update(
            agreed=99, disagreements=1, failures=[{"reason": "unrelated error"}])
        self.timing["through"][0]["serve-c8"].update(
            agreed=98, disagreements=1, failures=[{"reason": "wrong result"}])
        failures = self.grade()
        for fragment in ("first-job", "state ceiling", "DieHard-validate", "expected result",
                         "serve-c2", "serve-c8"):
            self.assertTrue(any(fragment in failure for failure in failures), failures)

    def test_partial_records_and_bad_busy_labels_fail(self):
        self.timing["through"].pop()
        with self.assertRaisesRegex(ValueError, "five repetitions"):
            self.grade()
        self.timing["through"].append(dict(self.timing["through"][0], rep=5))
        self.timing["through"][0]["serve-c8"]["busy_diagnostics"] = {
            "error[SAIL6201]: busy: duplicate active transport identity": 1}
        with self.assertRaisesRegex(ValueError, "counts"):
            self.grade()

    def test_compactor_counts_only_verified_busy_replies(self):
        self.write()
        meta, record, tables = (self.root / name for name in ("meta.json", "record.json", "tables.md"))
        meta.write_text('{"labels":["run"]}')
        completed = subprocess.run([sys.executable, "-I", "-B", str(HERE / "s7record.py"),
                                    str(self.root), str(meta), str(record), str(tables)],
                                   capture_output=True, text=True)
        self.assertEqual(completed.returncode, 0, completed.stderr)
        data = json.loads(record.read_text())
        overload = data["through"]["run"]["serve-c8"]
        self.assertEqual((overload["jobs"], overload["agreed"], overload["busy"]), (500, 495, 5))
        self.assertEqual(data["ratio"]["run"]["SlushSmall"]["worker_body_over_cli"], 0.8)
        self.assertFalse(RUNNER["is_busy"]({"rc": 2, "diagnostic": "error[SAIL6201]: timeout"}))


class Protocol(unittest.TestCase):
    @unittest.skipUnless(sys.platform == "linux", "S7 HWM evidence is Linux-only")
    def test_daemon_hwm_uses_the_socket_peer(self):
        with tempfile.TemporaryDirectory() as temporary, socket.socket(socket.AF_UNIX) as listener:
            path = str(Path(temporary) / "sail.sock")
            listener.bind(path)
            listener.listen(1)
            session = object.__new__(RUNNER["McpSession"])
            session.env = {"SAIL_DAEMON_SOCKET": path}
            self.assertGreater(session.hwm_kb(), 0)

    def test_mcp_deadline_with_partial_response(self):
        with tempfile.TemporaryDirectory() as temporary:
            folder = Path(temporary)
            executable = folder / "fake-mcp"
            executable.write_text(f"#!{sys.executable}\n" + '''
import json
import sys
for line in sys.stdin:
    msg = json.loads(line)
    if msg["method"] == "initialize":
        print(json.dumps({"id": msg["id"], "result": {}}), flush=True)
    elif msg["method"] == "tools/call":
        sys.stdout.write('{"id":')
        sys.stdout.flush()
''')
            executable.chmod(0o700)
            original = BENCHMARK.SAIL
            BENCHMARK.SAIL = str(executable)
            try:
                session = BENCHMARK.Mcp({}, folder, timeout=0.5)
                try:
                    with self.assertRaisesRegex(TimeoutError, "tools/call response timed out"):
                        session.call("tools/call", {})
                finally:
                    session.close()
            finally:
                BENCHMARK.SAIL = original


if __name__ == "__main__":
    try:
        unittest.main()
    finally:
        shutil.rmtree(RUNNER["_TMP"])
