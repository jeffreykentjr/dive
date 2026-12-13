#!/usr/bin/env python3
"""Offline tests for scripts/symbolic/package-worker.py.

A fake runner stands in for tar, pip, configure, make and the interpreter, and
a fake downloader serves bytes whose digests are patched into the pins, so
nothing is built or fetched. The tests pin the build steps, digest checks,
the installed tree and its modes, the capabilities, the runtime cache and
the refusals. Run: python3 -I scripts/symbolic/test-package-worker.py
"""

from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import os
from pathlib import Path
import stat
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("package_worker", HERE / "package-worker.py")
assert SPEC and SPEC.loader
pw = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(pw)

BLOB = {"python": b"python archive", "cudd": b"cudd archive", "dd": b"dd archive"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class FakeBuild:
    """Runs steps by faking their effects on the build tree; records (argv, cwd relative to the build)."""

    def __init__(self, build: Path, fail: str | None = None):
        self.build, self.fail = build, fail
        self.steps: list[tuple[list[str], str]] = []

    def __call__(self, argv, cwd: Path) -> None:
        argv = [str(a) for a in argv]
        self.steps.append((argv, os.path.relpath(cwd, self.build)))
        if self.fail and self.fail in " ".join(argv):
            raise pw.Failure(f"{argv[0]} exited 1")
        if argv[:2] == ["tar", "xf"]:
            py = cwd / "python/install/bin/python3.11"
            py.parent.mkdir(parents=True)
            py.write_text("#!fake\n")
            py.chmod(0o755)
            (cwd / "python/licenses").mkdir()
        elif argv[:2] == ["tar", "xzf"] and argv[2] == "cudd.tgz":
            (cwd / "cudd-cudd-3.0.0").mkdir()
            (cwd / "cudd-cudd-3.0.0/LICENSE").write_text("cudd licence")
        elif argv[:2] == ["tar", "xzf"] and argv[2] == "dd.tgz":
            (cwd / "dd-0.6.0").mkdir()
        elif "bdist_wheel" in argv:
            (cwd / "dist").mkdir()
            (cwd / "dist/dd-0.6.0-cp311-linux.whl").write_text("wheel")


class Case(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.build = self.root / "build"
        self.build.mkdir()
        self.exporter = self.root / "symbolic_input"
        self.exporter.write_text("#!exporter\n")
        self.exporter.chmod(0o700)
        for name, value in (("PYTHON_SHA256", {"x86_64": sha(BLOB["python"]), "aarch64": "0" * 64}),
                            ("CUDD", (pw.CUDD[0], sha(BLOB["cudd"]))), ("DD", (pw.DD[0], sha(BLOB["dd"])))):
            patcher = mock.patch.object(pw, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        self.requests: list[str] = []

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def get(self, url: str) -> bytes:
        self.requests.append(url)
        return BLOB["python" if "python-build-standalone" in url else "cudd" if "cudd" in url else "dd"]

    def package(self, runtime: Path | None = None, fail: str | None = None, get=None) -> tuple[FakeBuild, Path]:
        fake = FakeBuild(self.build, fail)
        destination = self.root / "out/worker"
        pw.package(self.exporter, destination, self.build, "x86_64", runtime, fake, get or self.get)
        return fake, destination


class Build(Case):
    def test_steps_in_order(self) -> None:
        fake, _ = self.package()
        py = str(self.build / "worker/python/bin/python3.11")
        cudd = str(self.build / "cudd-cudd-3.0.0")
        self.assertEqual(fake.steps, [
            (["tar", "xf", "python.tar.zst", "python/install", "python/licenses"], "."),
            ([py, "-Es", "-m", "pip", "--isolated", "install", "--no-deps", "--no-build-isolation", "--require-hashes",
              "-r", str(HERE / "release-requirements.txt")], "."),
            (["tar", "xzf", "cudd.tgz"], "."),
            (["./configure", "CFLAGS=-O2 -fPIC -std=c99"], "cudd-cudd-3.0.0"),
            (["make", "-j4"], "cudd-cudd-3.0.0"),
            (["tar", "xzf", "dd.tgz"], "."),
            ([py, "-Es", "setup.py", f"--cudd={cudd}", "bdist_wheel"], "dd-0.6.0"),
            ([py, "-Es", "-m", "pip", "--isolated", "install", "--no-deps",
              str(self.build / "dd-0.6.0/dist/dd-0.6.0-cp311-linux.whl")], "."),
            ([py, "-Es", "-c", "from dd import cudd; assert cudd.BDD().true.dag_size == 1"], "."),
        ])
        self.assertEqual(self.requests, [pw.PYTHON_URL.format(arch="x86_64"), pw.CUDD[0], pw.DD[0]])
        self.assertIn("cpython-3.11.14%2B20260203-x86_64-unknown-linux-gnu-pgo%2Blto-full.tar.zst", self.requests[0])

    def test_installed_tree(self) -> None:
        _, out = self.package()
        files = sorted(p.relative_to(out).as_posix() for p in out.rglob("*") if p.is_file())
        expected = sorted([*(f"{m}.py" for m in pw.MODULES), "packed_worker.rs.in", "symbolic_input",
                           "capabilities/named-predicate-repair-v1", "licenses/LICENSE.cudd",
                           "python/bin/python3.11"])
        self.assertEqual(files, expected)
        self.assertEqual(len(pw.MODULES), 16)
        self.assertEqual(stat.S_IMODE((out / "symbolic_input").stat().st_mode), 0o755)
        self.assertEqual(stat.S_IMODE((out / "engine.py").stat().st_mode), 0o644)
        self.assertEqual((out / "capabilities/named-predicate-repair-v1").read_bytes(), b"")
        self.assertFalse((self.build / "worker").exists())

    def test_digest_mismatch_stops_before_anything_is_installed(self) -> None:
        with self.assertRaisesRegex(pw.Failure, "digest mismatch: .*cudd"):
            self.package(get=lambda url: b"tampered" if "cudd" in url else self.get(url))
        self.assertFalse((self.root / "out/worker").exists())

    def test_failed_step_stops(self) -> None:
        with self.assertRaisesRegex(pw.Failure, "make exited 1"):
            self.package(fail="make")
        self.assertFalse((self.root / "out/worker").exists())


class Runtime(Case):
    def test_cache_is_filled_then_reused(self) -> None:
        cache = self.root / "runtime"
        self.package(runtime=cache)
        self.assertTrue(os.access(cache / "python/bin/python3.11", os.X_OK))
        self.assertTrue((cache / "licenses/LICENSE.cudd").is_file())
        # A second build copies the runtime and runs only the import check.
        self.build = self.root / "build2"
        self.build.mkdir()
        self.requests.clear()
        fake = FakeBuild(self.build)
        pw.package(self.exporter, self.root / "out/second", self.build, "x86_64", cache, fake, self.get)
        self.assertEqual(self.requests, [])
        self.assertEqual(len(fake.steps), 1)
        self.assertIn("dag_size", fake.steps[0][0][-1])
        self.assertTrue((self.root / "out/second/licenses/LICENSE.cudd").is_file())


class Main(Case):
    def main(self, *args: str) -> tuple[int, str]:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = pw.main(list(args))
        return code, err.getvalue()

    def test_refuses_an_existing_destination(self) -> None:
        (self.root / "taken").mkdir()
        self.assertEqual(self.main(str(self.exporter), str(self.root / "taken"))[0], 1)

    def test_refuses_a_missing_or_plain_exporter(self) -> None:
        self.exporter.chmod(0o600)
        code, err = self.main(str(self.exporter), str(self.root / "new"))
        self.assertEqual(code, 1)
        self.assertIn("is not an executable", err)

    def test_unsupported_architecture(self) -> None:
        with mock.patch.object(pw.platform, "machine", return_value="riscv64"):
            self.assertEqual(self.main(str(self.exporter), str(self.root / "new")),
                             (2, "unsupported release architecture: riscv64\n"))

    def test_capabilities_list_matches_the_rust_test_reader(self) -> None:
        # crates/dive-api/tests/symbolic_formats.rs collects the quoted names between
        # `CAPABILITIES = (` and the closing `)`.
        text = (HERE / "package-worker.py").read_text()
        block = text.split("CAPABILITIES = (\n", 1)[1].split("\n)", 1)[0]
        names = [line.strip().strip(",").strip('"') for line in block.splitlines() if line.strip()]
        self.assertEqual(tuple(names), pw.CAPABILITIES)


if __name__ == "__main__":
    unittest.main()
