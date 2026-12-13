#!/usr/bin/env python3
"""Offline tests for scripts/tlc-dump.py.

They pin the JVM command lines the four shell dumpers ran, the TSV splitting
of bash's `read`, the one-line-per-row error records, the cfg file order and
batching, and the compile step, using a fake runner and a fake javac and java,
so no Java is needed. Run: python3 -I scripts/test-tlc-dump.py
"""

from __future__ import annotations

import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("tlc_dump", HERE / "tlc-dump.py")
assert SPEC and SPEC.loader
dump = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(dump)

W, C = Path("/w"), Path("/w/classes")
LOCALE = ["-Duser.language=en", "-Duser.country=US", "-Dfile.encoding=UTF-8"]


class Fake:
    """Answers each JVM run from ``replies`` (status, stdout) in turn and records (argv, cwd, timeout)."""

    def __init__(self, *replies: tuple[int | None, bytes]):
        self.replies = list(replies)
        self.calls: list[tuple[list[str], Path, float | None]] = []

    def __call__(self, argv, cwd, timeout):
        self.calls.append((argv, cwd, timeout))
        return self.replies.pop(0) if self.replies else (0, b"")


def run_rows(mode: str, table, fake: Fake, extra=(), timeout=None, libs="L1:L2") -> bytes:
    out = io.BytesIO()
    dump.dump_rows(mode, "J.jar", "java", libs, C, W, table, out, extra, timeout, runner=fake)
    return out.getvalue()


class Rows(unittest.TestCase):
    def test_bash_read_splitting(self) -> None:
        text = "a\td\tM.tla\tM.cfg\n\tb\t\td\tN.tla\n\nc\td\tX.tla\tY.cfg\textra\n" "last\td\tL.tla\tL.cfg"
        self.assertEqual(dump.rows(io.StringIO(text)), [
            ["a", "d", "M.tla", "M.cfg"], ["b", "d", "N.tla", ""], ["c", "d", "X.tla", "Y.cfg\textra"],
            ["last", "d", "L.tla", "L.cfg"]])


class Commands(unittest.TestCase):
    def test_actions(self) -> None:
        fake = Fake((0, b'{"id":"a"}\n'))
        out = run_rows("actions", [["a", "/m", "M.tla", "M.cfg"]], fake)
        self.assertEqual(out, b'{"id":"a"}\n')
        self.assertEqual(fake.calls, [([
            "java", "-XX:+UseParallelGC", "-Xmx3g", "-Xss8m", *LOCALE, "-Djava.io.tmpdir=/w",
            "-cp", "J.jar:L1:L2:/w/classes", "ActionDump", "a", "M.tla", "M.cfg"], Path("/m"), None)])

    def test_var_order_drops_a_missing_cfg(self) -> None:
        fake = Fake()
        run_rows("var-order", [["a", "/m", "M.tla", ""], ["b", "/n", "N.tla", "N.cfg"]], fake, libs="")
        self.assertEqual([argv for argv, _, _ in fake.calls], [
            ["java", "--add-opens", "java.base/java.util=ALL-UNNAMED", "-Xss8m", *LOCALE, "-Djava.io.tmpdir=/w",
             "-cp", "J.jar::/w/classes", "VarOrderDump", "a", "M.tla"],
            ["java", "--add-opens", "java.base/java.util=ALL-UNNAMED", "-Xss8m", *LOCALE, "-Djava.io.tmpdir=/w",
             "-cp", "J.jar::/w/classes", "VarOrderDump", "b", "N.tla", "N.cfg"]])

    def test_models_dumptrace_and_timeout(self) -> None:
        fake = Fake()
        run_rows("models", [["a", "/m", "M.tla", "M.cfg"]], fake, extra=["dumptrace"], timeout=120.0)
        argv, cwd, timeout = fake.calls[0]
        self.assertEqual(argv[-5:], ["ModelDump", "a", "M.tla", "M.cfg", "dumptrace"])
        self.assertEqual((cwd, timeout), (Path("/m"), 120.0))

    def test_an_empty_cfg_is_still_passed_to_actions(self) -> None:
        fake = Fake()
        run_rows("actions", [["a", "/m", "M.tla", ""]], fake)
        self.assertEqual(fake.calls[0][0][-3:], ["a", "M.tla", ""])


class Failures(unittest.TestCase):
    def test_failed_jvm_keeps_its_output_then_one_error_line(self) -> None:
        fake = Fake((1, b"partial\n"), (0, b'{"id":"b"}\n'))
        out = run_rows("actions", [["a", "/m", "M.tla", "M.cfg"], ["b", "/m", "N.tla", "N.cfg"]], fake)
        self.assertEqual(out, b'partial\n{"id":"a","error":"the JVM failed"}\n{"id":"b"}\n')

    def test_stopped_model_gets_the_model_error_record(self) -> None:
        fake = Fake((None, b""))
        out = run_rows("models", [["a\"q", "/m", "M.tla", "M.cfg"]], fake, timeout=1.0)
        self.assertEqual(json.loads(out), {"id": 'a"q', "error": {"code": -1, "class": "jvm",
                                                                  "message": "the JVM failed"}})


class Cfg(unittest.TestCase):
    def test_order_batches_and_count(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "root"
            for name in ["b/Z.cfg", "a.cfg", "B.cfg", "_.cfg", "b/a.cfg", ".hidden/x.cfg", "n.tla", "dir.cfg/k.cfg"]:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text("")
            (root / "link.cfg").symlink_to(root / "a.cfg")
            self.assertEqual(dump.cfg_files(root),
                             [".hidden/x.cfg", "B.cfg", "_.cfg", "a.cfg", "b/Z.cfg", "b/a.cfg", "dir.cfg/k.cfg"])
            for i in range(dump.BATCH):
                (root / f"many/{i:03d}.cfg").parent.mkdir(exist_ok=True)
                (root / f"many/{i:03d}.cfg").write_text("")
            files = dump.cfg_files(root)
            fake = Fake((0, b"x\n" * 200), (0, b"y\n" * (len(files) - 200)))
            target = Path(tmp) / "out.jsonl"
            self.assertEqual(dump.dump_cfg("J.jar", "java", C, root, target, runner=fake), len(files))
            first, cwd, _ = fake.calls[0]
            self.assertEqual(first[:7], ["java", "-Dfile.encoding=UTF-8", "-Duser.language=en", "-Duser.country=US",
                                         "-cp", "J.jar:/w/classes", "CfgDump"])
            self.assertEqual((first[7], cwd), (str(root), root))
            self.assertEqual(first[8:] + fake.calls[1][0][8:], files)
            self.assertEqual(len(first[8:]), 200)

    def test_a_failing_batch_stops_the_run(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "a.cfg").write_text("")
            with self.assertRaises(SystemExit):
                dump.dump_cfg("J.jar", "java", C, root, root / "out.jsonl", runner=Fake((1, b"")))


class EndToEnd(unittest.TestCase):
    """main with a fake javac and java: the compile step, stdin handling and stdout bytes."""

    def test_actions_through_main(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            log = tmp_path / "log.jsonl"
            javac = tmp_path / "javac"
            javac.write_text(f"#!{sys.executable}\nimport json, sys\n"
                             f"open({str(log)!r}, 'a').write(json.dumps(['javac', sys.argv[1:]]) + '\\n')\n")
            java = tmp_path / "java"
            java.write_text(f"#!{sys.executable}\nimport json, os, sys\n"
                            f"open({str(log)!r}, 'a').write(json.dumps(['java', os.getcwd(), sys.stdin.read()]) + '\\n')\n"
                            "print(json.dumps({'id': sys.argv[-3]}))\nsys.exit(3 if sys.argv[-3] == 'bad' else 0)\n")
            for p in (javac, java):
                p.chmod(0o755)
            (tmp_path / "m").mkdir()
            tsv = f"ok\t{tmp_path / 'm'}\tM.tla\tM.cfg\nbad\t{tmp_path / 'm'}\tM.tla\tM.cfg\n"
            done = subprocess.run([sys.executable, "-I", str(HERE / "tlc-dump.py"), "actions", "J.jar", str(javac),
                                   str(java), "L"], input=tsv.encode(), capture_output=True, check=False)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual(done.stdout, b'{"id": "ok"}\n{"id": "bad"}\n{"id":"bad","error":"the JVM failed"}\n')
            calls = [json.loads(line) for line in log.read_text().splitlines()]
            self.assertEqual(calls[0][0], "javac")
            self.assertEqual(calls[0][1][:5], ["--release", "17", "-nowarn", "-cp", "J.jar"])
            self.assertTrue(calls[0][1][-1].endswith("crates/dive-ir/acceptance/ActionDump.java"))
            self.assertEqual([c[1:] for c in calls[1:]], [[str(tmp_path / "m"), ""]] * 2)

    def test_compile_failure_exits(self) -> None:
        done = subprocess.run([sys.executable, "-I", str(HERE / "tlc-dump.py"), "models", "J.jar", "/bin/false",
                               "java", "L"], input=b"", capture_output=True, check=False)
        self.assertNotEqual(done.returncode, 0)
        self.assertIn(b"could not compile ModelDump.java", done.stderr)

    def test_timeout_default_reads_dump_timeout(self) -> None:
        args = dump.parser().parse_args(["models", "J", "c", "j", "L"])
        self.assertEqual((args.timeout, args.dumptrace), (float(os.environ.get("DUMP_TIMEOUT") or 120), None))
        args = dump.parser().parse_args(["models", "J", "c", "j", "L", "dumptrace", "--timeout", "5"])
        self.assertEqual((args.timeout, args.dumptrace), (5.0, "dumptrace"))


if __name__ == "__main__":
    unittest.main()
