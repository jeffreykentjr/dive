#!/usr/bin/env python3
"""Offline tests for the scale recipes including the two retained-proof drivers.

They pin what the shell recipes these replace did: each checker's command
line, wrappers, time limit and accepted exit codes; each replay rung's
inputs and configuration edits, its three timed phases and its summary line;
the comment shading pasture.py drops;
and the race's engine commands, CPU pinning, best-of-three rule, resumable
work directory and summary document. Fake runners stand in for the checkers,
`/usr/bin/time` and the replay binaries. Run:
python3 -I scripts/perf/scale/test_scale_recipes.py
"""

from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent


def load(name: str, file: str):
    spec = importlib.util.spec_from_file_location(name, HERE / file)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


cell = load("kvs_large_cell", "kvs-large-cell.py")
fixtures = load("replay_fixtures", "replay-fixtures.py")
race = load("replay_race", "replay-race.py")
pasture = load("pasture", "pasture.py")
with unittest.mock.patch.object(sys, "path", [str(HERE), *sys.path]):
    portable = load("portable_induction", "portable_induction.py")
    whole = load("whole_value_predicate", "whole_value_predicate.py")


def quiet():
    return contextlib.redirect_stderr(io.StringIO())


class Temp(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)


class ProofStages(Temp):
    def setUp(self):
        super().setUp()
        self.args = SimpleNamespace(dive="dive", sail="sail", seconds=10, rounds=1, model=self.tmp,
                                    f3=False, cgroup_parent=None)

    def check_environment(self, command, signed):
        self.assertEqual(command[:3], ["env", "-u", "DIVE_SYMBOLIC_PROOF_KEY"])
        if not signed:
            self.assertEqual(command[3], "dive")
            return
        key = self.tmp / "key"
        self.assertEqual(command[3], f"DIVE_SYMBOLIC_PROOF_KEY={key}")
        self.assertEqual(key.stat().st_mode & 0o777, 0o600)
        self.assertEqual(key.stat().st_size, 32)

    def test_finite_signed_setup_unsigned_recheck_and_failed_obligation(self):
        stub = (self.tmp / "Transfer.tla", None, None, None, None, None)
        with unittest.mock.patch.object(portable, "fixtures", return_value=stub):
            panel = portable.Panel(self.args, self.tmp, "TwoPhase")
            with self.assertRaises(FileExistsError):
                portable.Panel(self.args, self.tmp, "TwoPhase")

        def measured(cmd, cwd, seconds, group):
            (cwd / "stderr").write_text("")
            self.check_environment(cmd, self.tmp / "property.cfg" not in cmd)
            if self.tmp / "wrong_carrier.cfg" in cmd:
                return 3, 1.0, '{"proof":"inconclusive","failed_obligation":"action inventory"}', None
            if self.tmp / "unrelated.cfg" in cmd:
                return 3, 1.0, '{"verdict":"unsupported"}', None
            return 0, 1.0, '{"proof":"inductive-safety"}', None

        session = self.tmp / "session"
        with unittest.mock.patch.object(portable, "measured", measured):
            panel.sail("base", session)
            panel.dive("property", "--verify-predicate", session / portable.CERTIFICATE, False)
            failed = panel.rejected("wrong_carrier", session / portable.CERTIFICATE)
            self.assertEqual(failed["failed_obligation"], "action inventory")
            with self.assertRaises(ValueError):
                panel.rejected("base", session / portable.CERTIFICATE)
            with self.assertRaisesRegex(ValueError, "expected a failed certificate"):
                panel.rejected("unrelated", session / portable.CERTIFICATE)

    def test_whole_value_invariant_and_replay_exit_codes(self):
        (self.tmp / "EmergencyCall_Model_auto.tla").write_text("")
        issued = []

        def measured(cmd, cwd, seconds, group):
            sail = "sail" in cmd
            self.check_environment(cmd, sail)
            if "validate-trace" in cmd:
                path = cmd[cmd.index("--trace") + 1]
                valid = len(json.loads(path.read_text())["states"]) == 7
                return (0 if valid else 1), 1.0, json.dumps({"result": "valid" if valid else "invalid"}), None
            session = self.tmp / "session"
            config = cmd[cmd.index("--config") + 1]
            if config.name == "added.cfg":
                issued.append("sail" if sail else "dive")
                violation = {"verdict": "invariant-violation", "trace_validated": True,
                             "ending": {"name": "F1"}, "trace": {"states": list(range(7))}}
                return (1 if sail else 12), 1.0, json.dumps(violation), None
            if sail and not session.exists():
                session.mkdir()
                (session / "sail-symbolic-predicate-v1.json").write_text("{}")
            elif sail or "--verify-predicate" in cmd:
                return 0, 1.0, json.dumps({"proof": "inductive-safety", "authorized_closure": sail}), None
            counts = {"verdict": "success", "encoding": "whole-values", "initial": 1,
                      "distinct": 49_911_672_768, "generated": 328_063_574_184, "depth": 44}
            return 0, 1.0, json.dumps(counts), None

        with unittest.mock.patch.object(whole, "measured", measured), contextlib.redirect_stdout(io.StringIO()):
            result = whole.benchmark(self.args, self.tmp)
        self.assertEqual(issued, ["dive", "sail"])
        self.assertEqual(result["added_F1"]["cold"]["exit"], 12)
        self.assertEqual(result["added_F1"]["sail"]["exit"], 1)


class Cell(Temp):
    def inputs(self) -> Path:
        source = self.tmp / "in"
        (source / "KVS").mkdir(parents=True)
        for name in ("KVS/MCKVS.tla", "KVS/MCKVSSafetyLarge.cfg", "dive", "tla2tools.jar"):
            (source / name).write_text("")
        return source

    def fake(self, code: int):
        calls = []

        def run(argv, *, cwd, stdout, stderr, env):
            calls.append((argv, cwd, env["LC_ALL"]))
            return subprocess.CompletedProcess(argv, code)
        return run, calls

    def test_core_command_and_wrappers(self):
        source = self.inputs()
        run, calls = self.fake(5)
        self.assertEqual(cell.main(["core", "8", str(source), str(self.tmp / "out")], run), 0)
        (argv, cwd, lc), = calls
        self.assertEqual(argv[:13], ["/usr/bin/time", "-f", "%e %M", "-o", "time-and-rss", "timeout", "--kill-after=5s", "615s",
                                     "taskset", "-c", "0-15", "numactl", "--membind=0"])
        self.assertEqual(argv[13:], [str(source / "dive"), "check", str(source / "KVS/MCKVS.tla"), "--config",
                                     str(source / "KVS/MCKVSSafetyLarge.cfg"), "--workers", "8", "--fp", "0", "--seed", "0",
                                     "--compat=tlc", "--time-limit", "600s", "--max-memory", "24g", "--output", "json"])
        self.assertEqual((cwd, lc), (self.tmp / "out", "C"))
        self.assertEqual((self.tmp / "out/exit-code").read_text(), "5\n")

    def test_tlc_and_symbolic_commands(self):
        source = self.inputs()
        argv, seconds = cell.command("tlc", "1", source, self.tmp / "o", source / "m.tla", source / "c.cfg")
        self.assertEqual(seconds, 600)
        self.assertEqual(argv[:4], [str(source / "jre/bin/java"), "-Xmx16g", "-XX:+UseParallelGC", "-XX:ActiveProcessorCount=8"])
        self.assertIn(str(self.tmp / "o/states"), argv)
        argv, seconds = cell.command("symbolic", "1", source, self.tmp / "o", source / "m.tla", source / "c.cfg")
        self.assertEqual(argv[-4:], ["--strategy", "symbolic", "--output", "json"])
        with self.assertRaisesRegex(cell.Usage, "single-worker"):
            cell.command("symbolic", "8", source, self.tmp / "o", source / "m.tla", source / "c.cfg")

    def test_explicit_module_and_config(self):
        source = self.inputs()
        (self.tmp / "E.tla").write_text("")
        (self.tmp / "f3.cfg").write_text("")
        run, calls = self.fake(0)
        cell.main(["tlc", "8", str(source), str(self.tmp / "out"), str(self.tmp / "E.tla"), str(self.tmp / "f3.cfg")], run)
        self.assertEqual(calls[0][0][-3:], ["-config", str(self.tmp / "f3.cfg"), str(self.tmp / "E.tla")])

    def test_accepted_exits(self):
        source = self.inputs()
        for mode, code, expected in (("core", 0, 0), ("core", 5, 0), ("core", 1, 1), ("tlc", 124, 0), ("tlc", 12, 1),
                                     ("symbolic", 0, 0), ("symbolic", 3, 1)):
            with self.subTest(mode=mode, code=code), quiet():
                run, _ = self.fake(code)
                out = self.tmp / f"out-{mode}-{code}"
                self.assertEqual(cell.main([mode, "1", str(source), str(out)], run), expected)
                self.assertEqual((out / "exit-code").read_text(), f"{code}\n")

    def test_usage_and_existing_output(self):
        source = self.inputs()
        run, calls = self.fake(0)
        for argv in (["core", "8", str(source)], ["core", "4", str(source), str(self.tmp / "o")],
                     ["fast", "1", str(source), str(self.tmp / "o")], ["symbolic", "8", str(source), str(self.tmp / "o")]):
            with self.subTest(argv=argv), quiet():
                self.assertEqual(cell.main(argv, run), 2)
        (self.tmp / "exists").mkdir()
        with quiet():
            self.assertEqual(cell.main(["core", "1", str(source), str(self.tmp / "exists")], run), 1)
            self.assertEqual(cell.main(["core", "1", str(self.tmp / "missing"), str(self.tmp / "o2")], run), 1)
        self.assertEqual(calls, [])


EXPORT = {"engine": {"bind_seconds": 1.5, "check_seconds": 2.0, "peak_rss_kib": 900}, "encoding": "bits", "variables": 3,
          "actions": 4, "partitions": 2, "bytes": 100, "nodes": 50, "verdict": "success", "distinct": 10, "generated": 20,
          "depth": 5, "reachable_bdd_nodes": 7}
REPLAY = {"matches_expected": True, "load_seconds": 0.1, "fixpoint_seconds": 0.2, "count_seconds": 0.3}


class Fixtures(Temp):
    def setUp(self) -> None:
        super().setUp()
        bins = self.tmp / "bins"
        bins.mkdir()
        for name in ("replay", "export_replay", "ewd998_ring"):
            (bins / name).write_text("")
        examples = self.tmp / "specifications"
        (examples / "KeyValueStore").mkdir(parents=True)
        (examples / "transaction_commit").mkdir()
        (examples / "ewd998").mkdir()
        (examples / "KeyValueStore/MCKVS.tla").write_text("")
        for size in ("Small", "Medium", "Large"):
            (examples / f"KeyValueStore/MCKVSSafety{size}.cfg").write_text(f"CONSTANTS\n    Key = {{k1, k2, k3}}\n    TxId = {{t1}}\n\\* {size}\n")
        (examples / "transaction_commit/TCommit.tla").write_text("")
        (examples / "transaction_commit/TCommit.cfg").write_text("CONSTANT RM = {r1, r2, r3}\nINVARIANT TCConsistent\n")
        emergency = self.tmp / "model"
        (emergency / "config").mkdir(parents=True)
        (emergency / "config/f3.cfg").write_text("")
        (emergency / "EmergencyCall_Model_auto.tla").write_text(
            'LOCAL_EMERGENCY_NUMBER_CANDIDATES_SET == {"120"}\nNON_EMERGENCY_NUMBER_CANDIDATES_SET == {"224"}\nX == 1\n')
        (self.tmp / "modules").mkdir()
        self.env = {"EXAMPLES": str(examples), "EMERGENCY": str(emergency), "MODULES": str(self.tmp / "modules"),
                    "REPLAY": str(bins / "replay"), "REPLAY_EXPORTER": str(bins / "export_replay"), "RING": str(bins / "ewd998_ring")}
        self.calls = []

    def fake_run(self, argv, *, cwd, stdout, env):
        self.calls.append(argv)
        times, command = argv[4], argv[5:]
        (cwd / times).write_text("1.25 4096\n")
        if "--record" in command:
            stdout.write(json.dumps(EXPORT).encode())
        elif "--follow" in command:
            stdout.write(json.dumps(REPLAY).encode())
        else:
            stdout.write(b"{}")
        return subprocess.CompletedProcess(argv, 0)

    def rung(self, name: str, **env):
        return fixtures.run_rung(name, self.tmp / "out", {**self.env, **env}, self.fake_run)

    def test_kvs_rung_phases_and_summary(self):
        summary = self.rung("kvs-medium")
        capture, export, replay = self.calls
        self.assertEqual(capture[:5], ["/usr/bin/time", "-f", "%e %M", "-o", "capture-time-and-rss"])
        self.assertEqual(capture[5:], [self.env["REPLAY_EXPORTER"], f"{self.env['EXAMPLES']}/KeyValueStore/MCKVS.tla",
                                       f"{self.env['EXAMPLES']}/KeyValueStore/MCKVSSafetyMedium.cfg"])
        self.assertEqual(export[4:], ["export-time-and-rss", self.env["REPLAY"], "capture.json", "--record", "fixture.json"])
        self.assertEqual(replay[4:], ["replay-time-and-rss", self.env["REPLAY"], "fixture.json", "--follow"])
        self.assertFalse((self.tmp / "out/capture.json").exists())
        self.assertEqual(summary["rung"], "kvs-medium")
        self.assertEqual((summary["replay_process_seconds"], summary["replay_peak_rss_kib"]), (1.25, 4096))
        self.assertEqual(summary["engine_bind_seconds"], 1.5)
        self.assertTrue(summary["replay_matches"])
        self.assertEqual(list(summary)[:3], ["rung", "encoding", "variables"])

    def test_key_and_manager_edits(self):
        self.rung("kvs-3tx-5")
        text = (self.tmp / "out/keys.cfg").read_text()
        self.assertIn("Key = {k1, k2, k3, k4, k5}", text)
        self.assertIn("Large", text)
        shutil.rmtree(self.tmp / "out")
        self.calls.clear()
        self.rung("tcommit-4")
        self.assertIn("RM = {r1, r2, r3, r4}", (self.tmp / "out/TCommit.cfg").read_text())
        self.assertEqual(self.calls[0][-2:], ["--type-invariant", "TCTypeOK"])

    def test_emergency_rungs(self):
        self.rung("emergency-local-2", SKIP_ENGINE_CHECK="1")
        module = (self.tmp / "out/EmergencyCall_Model_auto.tla").read_text()
        self.assertIn('LOCAL_EMERGENCY_NUMBER_CANDIDATES_SET == {"120", "local-test-2", "local-test-3"}', module)
        self.assertIn('NON_EMERGENCY_NUMBER_CANDIDATES_SET == {"224"}', module)
        self.assertEqual((self.tmp / "out/full.cfg").read_text(), fixtures.FULL_CFG)
        self.assertEqual(self.calls[0][-3:], [str(self.tmp / "out/EmergencyCall_Model_auto.tla"), str(self.tmp / "out/full.cfg"), "--skip-engine-check"])
        shutil.rmtree(self.tmp / "out")
        self.calls.clear()
        self.rung("emergency-f3")
        self.assertEqual(self.calls[0][-1], f"{self.env['EMERGENCY']}/config/f3.cfg")

    def test_a_missing_literal_fails(self):
        Path(self.env["EMERGENCY"], "EmergencyCall_Model_auto.tla").write_text("X == 1\n")
        with self.assertRaisesRegex(fixtures.Failed, "literal was not found"):
            self.rung("emergency-ordinary-1")

    def test_ewd998_uses_the_ring_binary(self):
        self.rung("ewd998-4")
        self.assertEqual(self.calls[0][5:], [self.env["RING"], f"{self.env['EXAMPLES']}/ewd998", "--modules",
                                             self.env["MODULES"], "--nodes", "4", "--replay-fixture"])

    def test_py_replays_with_cudd(self):
        self.rung("kvs-small", PY=shutil.which("python3"))
        self.assertTrue(self.calls[2][6].endswith("scripts/perf/scale/replay_reference.py"))
        self.assertEqual(self.calls[2][7:], ["fixture.json", "--follow"])

    def test_usage(self):
        for rung, env in (("kvs-huge", {}), ("tcommit-x", {}), ("ewd998-9", {}), ("kvs-small", {"EXAMPLES": ""})):
            with self.subTest(rung=rung), self.assertRaises(fixtures.Usage):
                self.rung(rung, **env)
            self.assertFalse((self.tmp / "out").exists())

    def test_a_failed_phase_stops(self):
        def failing(argv, *, cwd, stdout, env):
            return subprocess.CompletedProcess(argv, 134)
        with self.assertRaisesRegex(fixtures.Failed, "export_replay exited 134"):
            fixtures.run_rung("kvs-small", self.tmp / "out", self.env, failing)


class Race(Temp):
    def settings(self, **env):
        return race.Settings({"WORK": str(self.tmp / "work"), "REPLAY": "/bin/replay", **env})

    def test_engine_commands(self):
        s = self.settings(CPUS="4,5,6,7")
        fixture = Path("/f/kvs.json")
        self.assertEqual(race.command_for("native", fixture, s), (["/bin/replay", "/f/kvs.json", "--backend", "native", "--follow", "--cluster", "10000"], "4"))
        self.assertEqual(race.command_for("native-plain", fixture, s)[0][-1], "--follow")
        self.assertEqual(race.command_for("native-drop-t3", fixture, s),
                         (["/bin/replay", "/f/kvs.json", "--backend", "native", "--follow", "--cluster", "10000", "--layers", "drop", "--threads", "3"], "4,5,6"))
        cudd, pinned = race.command_for("cudd-drop", fixture, s)
        self.assertEqual((cudd[0], cudd[2:], pinned), ("python3", ["/f/kvs.json", "--follow", "--drop-layers"], "4"))
        with self.assertRaises(race.Usage):
            race.command_for("fast", fixture, s)

    def test_memory_cap(self):
        ok = lambda argv, **kw: subprocess.CompletedProcess(argv, 0)  # noqa: E731
        self.assertEqual(race.memory_cap(self.settings(SLICE="bench.slice"), ok),
                         ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=24G", "-p", "MemorySwapMax=0", "--slice=bench.slice", "--"])
        self.assertIsNone(race.memory_cap(self.settings(), lambda argv, **kw: subprocess.CompletedProcess(argv, 1)))

    def fake(self, walls):
        calls = []
        walls = iter(walls)

        def run(argv, *, stdout, stderr, env):
            calls.append(argv)
            partial = Path(argv[argv.index("-o") + 1])
            wall = next(walls)
            partial.write_text(("Command exited with non-zero status 1\n" if wall < 0 else "") + f"{abs(wall)} 2048\n")
            engine = "cudd" if "replay_reference.py" in " ".join(argv) else "native"
            stdout.write(json.dumps({"matches_expected": wall > 0, "distinct": 10, "generated": 20, "depth": 3,
                                     "fixpoint_seconds": 0.5, "count_seconds": 0.1, "engine": engine}).encode())
            return subprocess.CompletedProcess(argv, 0)
        return run, calls

    def test_best_of_three_and_long_runs(self):
        (self.tmp / "fx").mkdir()
        for rung in ("a", "b"):
            (self.tmp / f"fx/{rung}.json").write_text(rung)
        s = self.settings(RUNGS="a b", ENGINES="cudd native")
        run, calls = self.fake([3.0, 2.0, 2.5, 1.0, 1.5, 0.9, 70.0, 65.0])
        with quiet():
            race.race(self.tmp / "fx", s, ["cap", "--"], run)
        self.assertEqual(len(calls), 8)
        self.assertEqual(calls[0][:6], ["cap", "--", "taskset", "-c", "2", "/usr/bin/time"])
        rows = race.rows_of(s)
        a_cudd, a_native, b_cudd, b_native = rows
        self.assertEqual((a_cudd["runs"], a_cudd["wall_s"], a_cudd["walls_s"]), (3, 2.0, [3.0, 2.0, 2.5]))
        self.assertEqual(a_native["wall_vs_cudd"], round(0.9 / 2.0, 3))
        self.assertTrue(a_native["same_counts_as_cudd"])
        self.assertEqual((b_cudd["runs"], b_native["runs"]), (1, 1))
        run, again = self.fake([])
        with quiet():
            race.race(self.tmp / "fx", s, None, run)
        self.assertEqual(again, [])

    def test_failed_runs_keep_the_time_line(self):
        (self.tmp / "fx").mkdir()
        (self.tmp / "fx/a.json").write_text("a")
        s = self.settings(RUNGS="a")
        run, _ = self.fake([-1.0, -1.0, -1.0])
        with quiet():
            race.race(self.tmp / "fx", s, None, run)
        self.assertEqual((self.tmp / "work/a/native.1.time").read_text(), "1.0 2048\n")
        self.assertFalse((self.tmp / "work/a/native.1.time.partial").exists())
        self.assertFalse(race.rows_of(s)[0]["matches_expected"])

    def test_summarize_runs_nothing(self):
        (self.tmp / "fx").mkdir()
        (self.tmp / "fx/a.json").write_text("a")
        run, calls = self.fake([])
        with quiet():
            race.race(self.tmp / "fx", self.settings(RUNGS="a", SUMMARIZE="1"), None, run)
        self.assertEqual(calls, [])

    def test_main_writes_the_document(self):
        (self.tmp / "fx").mkdir()
        (self.tmp / "fx/a.json").write_text("fixture")
        replay = self.tmp / "replay"
        replay.write_text("")
        replay.chmod(0o755)
        run, _ = self.fake([1.0, 1.0, 1.0])

        def outer(argv, **kw):
            if argv[0] == "systemd-run":
                return subprocess.CompletedProcess(argv, 1)
            return run(argv, **kw)
        env = {"RUNGS": "a", "WORK": str(self.tmp / "work"), "REPLAY": str(replay), "NOTE": "quiet host"}
        with unittest.mock.patch.dict(os.environ, env), quiet():
            self.assertEqual(race.main([str(self.tmp / "fx"), str(self.tmp / "s/summary.json")], outer), 0)
        doc = json.loads((self.tmp / "s/summary.json").read_text())
        self.assertEqual(doc["schema"], "dive-symbolic-replay-race-v1")
        self.assertEqual(doc["fixtures"], {"a": hashlib.sha256(b"fixture").hexdigest()})
        self.assertIsNone(doc["method"]["memory_max"])
        self.assertEqual((doc["note"], doc["method"]["script"]), ("quiet host", "scripts/perf/scale/replay-race.py"))
        self.assertEqual(len(doc["rows"]), 1)

    def test_main_failures(self):
        (self.tmp / "fx").mkdir()
        with unittest.mock.patch.dict(os.environ, {"RUNGS": "a", "WORK": str(self.tmp / "work"), "ENGINES": "cudd"}), quiet():
            self.assertEqual(race.main([str(self.tmp / "fx"), str(self.tmp / "s.json")], lambda argv, **kw: subprocess.CompletedProcess(argv, 1)), 1)
        with unittest.mock.patch.dict(os.environ, {"ENGINES": "turbo"}), quiet():
            self.assertEqual(race.main([str(self.tmp / "fx"), str(self.tmp / "s.json")]), 2)
        with quiet():
            self.assertEqual(race.main(["one"]), 2)


class PastureShading(unittest.TestCase):
    def kept(self, gray: float) -> list[str]:
        """Text pasture keeps from one span drawn over a box of the given gray."""
        chars = [{"c": "x", "origin": (100.0, 200.0), "bbox": (100.0, 190.0, 105.0, 202.0)}]
        box = SimpleNamespace(x0=90.0, x1=120.0, y0=190.0, y1=205.0)
        page = SimpleNamespace(
            get_drawings=lambda: [{"fill": (gray, gray, gray), "rect": box}],
            get_text=lambda _: {"blocks": [{"type": 0, "lines": [{"spans": [{"font": "CMR10", "chars": chars}]}]}]},
        )
        return [text for _, _, _, text in pasture.body_spans(page)]

    def test_comment_shading_is_dropped(self):
        self.assertEqual(self.kept(0.879), [])
        self.assertEqual(self.kept(0.85), [])

    def test_other_fills_keep_their_text(self):
        self.assertEqual(self.kept(0.0), ["x"])
        self.assertEqual(self.kept(1.0), ["x"])


if __name__ == "__main__":
    unittest.main()
