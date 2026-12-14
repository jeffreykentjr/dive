#!/usr/bin/env python3
"""Offline tests for scripts/smoke-release-archive.py.

They pin what scripts/smoke-release-archive.sh checked: the checksum, entries
outside the top-level directory, the packaged files, the macOS signature,
architecture, minimum version and system-only libraries, and the exit codes
and outputs expected from the packaged `dive` and `tlc`. Archives come from
scripts/package-release.py with fake binaries, and fake runners answer for
the binaries and the macOS tools. Run:
python3 -I scripts/test-smoke-release-archive.py
"""

from __future__ import annotations

import importlib.util
import io
import json
import shutil
import subprocess
import tarfile
import tempfile
import unittest
import unittest.mock
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def load(name: str, file: str):
    spec = importlib.util.spec_from_file_location(name, HERE / file)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


smoke = load("smoke_release_archive", "smoke-release-archive.py")
package = load("package_release", "package-release.py")

SUCCESS = {"verdict": "success", "engine": "core", "statistics": {"distinct": 5, "generated": 6}}
VIOLATION = {
    "verdict": "invariant-violation",
    "property": "StrictBound",
    "counterexample": {"trace": {"format": "dive-trace", "states": []}},
}


def done(command, code=0, stdout="", stderr=""):
    return subprocess.CompletedProcess(list(command), code, stdout, stderr)


class FakeDive:
    """Answers the packaged binaries' commands as a working release does."""

    def __init__(self, **overrides) -> None:
        self.overrides = overrides
        self.calls: list[tuple[list[str], Path | None]] = []

    def __call__(self, command, *, cwd=None):
        command = list(command)
        self.calls.append((command, cwd))
        binary, args = Path(command[0]).name, command[1:]
        if binary == "tlc":
            return self.overrides.get("tlc") or done(command, 12, "Error: Invariant StrictBound is violated.\n")
        if args == ["--version"]:
            return self.overrides.get("version") or done(command, 0, "dive 0.3.0\n")
        if args[0] == "check" and "CounterViolation.cfg" in args:
            return self.overrides.get("violation") or done(command, 12, json.dumps(VIOLATION))
        if args[0] == "check":
            return self.overrides.get("success") or done(command, 0, json.dumps(SUCCESS))
        if args[0] == "validate-trace":
            return self.overrides.get("validation") or done(command, 0, '{"result": "valid"}\n')
        raise AssertionError(command)


class Streams:
    def __init__(self, code: int = 0) -> None:
        self.code = code
        self.calls: list[list[str]] = []

    def __call__(self, command, *, cwd=None):
        self.calls.append(list(command))
        return done(command, self.code)


class Case(unittest.TestCase):
    def setUp(self) -> None:
        self.scratch = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.scratch)
        bins = self.scratch / "bin"
        bins.mkdir()
        for binary in ("dive", "tlc"):
            (bins / binary).write_bytes(b"fake\n")
        self.bins = bins
        self.work = self.scratch / "work"
        self.work.mkdir()

    def archive(self, target: str = "x86_64-unknown-linux-gnu") -> Path:
        return package.package_release(self.bins, "v0.3.0", target, self.scratch / "dist", run=lambda command: None)

    def rewrite(self, archive: Path, extra: tarfile.TarInfo, data: bytes = b"") -> None:
        """Add one member to the archive and renew its checksum."""
        with tarfile.open(archive) as old:
            members = [(m, old.extractfile(m).read() if m.isfile() else None) for m in old.getmembers()]
        with tarfile.open(archive, "w:gz") as new:
            for member, content in members:
                new.addfile(member, io.BytesIO(content) if content is not None else None)
            extra.size = len(data)
            new.addfile(extra, io.BytesIO(data) if extra.isfile() else None)
        package.write_checksum(archive)


class Checksum(Case):
    def test_accepts_the_packaged_checksum(self):
        smoke.verify_checksum(self.archive())

    def test_rejects_a_changed_archive(self):
        archive = self.archive()
        archive.write_bytes(archive.read_bytes() + b"\0")
        with self.assertRaisesRegex(smoke.SmokeError, "checksum mismatch"):
            smoke.verify_checksum(archive)

    def test_rejects_a_missing_or_malformed_checksum(self):
        archive = self.archive()
        checksum = archive.with_name(archive.name + ".sha256")
        digest = checksum.read_text().split()[0]
        for text, message in (
            (f"{digest}  other.tar.gz\n", "does not name"),
            (f"{digest[:-1]}  {archive.name}\n", "does not name"),
            (f"{digest}  {archive.name}\n{digest}  {archive.name}\n", "exactly one line"),
        ):
            with self.subTest(text=text):
                checksum.write_text(text)
                with self.assertRaisesRegex(smoke.SmokeError, message):
                    smoke.verify_checksum(archive)
        checksum.write_text(f"{digest} *{archive.name}\n")
        smoke.verify_checksum(archive)
        checksum.unlink()
        with self.assertRaisesRegex(smoke.SmokeError, "cannot read"):
            smoke.verify_checksum(archive)


class Entries(Case):
    def test_packaged_archive_unpacks_with_every_file(self):
        archive = self.archive()
        unpacked = smoke.unpack(archive, smoke.archive_name(archive), self.work)
        self.assertEqual(smoke.missing_files(unpacked), [])
        self.assertTrue((unpacked / "dive").stat().st_mode & 0o100)

    def test_rejects_entries_outside_the_top_directory(self):
        for name, kind in (("stray.txt", tarfile.REGTYPE), ("dive-v0.3.0-x86_64-unknown-linux-gnu/../up", tarfile.REGTYPE),
                           ("dive-v0.3.0-x86_64-unknown-linux-gnu/link", tarfile.SYMTYPE)):
            with self.subTest(name=name):
                archive = self.archive()
                member = tarfile.TarInfo(name)
                member.type = kind
                member.linkname = "/etc/passwd" if kind == tarfile.SYMTYPE else ""
                self.rewrite(archive, member, b"x")
                with self.assertRaisesRegex(smoke.SmokeError, "entries outside"):
                    smoke.unpack(archive, smoke.archive_name(archive), self.work)

    def test_reports_a_missing_file(self):
        archive = self.archive()
        unpacked = smoke.unpack(archive, smoke.archive_name(archive), self.work)
        (unpacked / "licenses/tlaps/LICENSE").unlink()
        self.assertEqual(smoke.missing_files(unpacked), ["licenses/tlaps/LICENSE"])

    def test_names_must_be_tar_gz(self):
        with self.assertRaises(smoke.SmokeError):
            smoke.archive_name(Path("dive.zip"))


class Darwin(unittest.TestCase):
    def tools(self, **answers):
        def run(command, *, cwd=None):
            tool = command[0]
            if tool == "codesign":
                return done(command, answers.get("codesign", 0))
            if tool == "lipo":
                return done(command, 0, answers.get("lipo", "arm64\n"))
            if tool == "vtool":
                return done(command, 0, answers.get("vtool", "Load command 9\n      cmd LC_BUILD_VERSION\n platform MACOS\n    minos 11.0\n      sdk 15.0\n"))
            if tool == "otool":
                return done(command, 0, answers.get("otool", f"{command[-1]}:\n\t/usr/lib/libSystem.B.dylib (compat 1.0.0)\n\t/System/Library/Frameworks/Security.framework/Security (compat 1.0.0)\n"))
            raise AssertionError(command)
        return run

    def test_a_good_package(self):
        smoke.check_darwin(Path("/p"), "11.0", self.tools())

    def test_failures(self):
        for answers, message in (
            ({"codesign": 1}, "no valid signature"),
            ({"lipo": "x86_64 arm64\n"}, "arm64-only"),
            ({"vtool": "    minos 13.0\n"}, "needs macOS 13.0, expected 11.0"),
            ({"vtool": "no build version\n"}, "needs macOS , expected 11.0"),
            ({"otool": "/p/dive:\n\t/usr/lib/libSystem.B.dylib\n\t/opt/homebrew/lib/libz.dylib\n"}, "outside the system: /opt/homebrew"),
        ):
            with self.subTest(answers=answers), self.assertRaisesRegex(smoke.SmokeError, message):
                smoke.check_darwin(Path("/p"), "11.0", self.tools(**answers))

    def test_the_minimum_comes_from_the_caller(self):
        smoke.check_darwin(Path("/p"), "13.0", self.tools(vtool="    minos 13.0\n"))


class Models(Case):
    def models(self, dive: FakeDive, streams: Streams | None = None) -> Streams:
        streams = streams or Streams()
        smoke.check_models(self.work / "pkg", self.work / "models", bare=dive, stream=streams)
        return streams

    def test_a_working_release(self):
        dive = FakeDive()
        streams = self.models(dive)
        names = [(Path(c[0]).name, c[1]) for c, _ in dive.calls]
        self.assertEqual(names, [("dive", "--version"), ("dive", "check"), ("dive", "check"), ("dive", "validate-trace"), ("tlc", "-config")])
        self.assertEqual({cwd for _, cwd in dive.calls}, {self.work / "models"})
        trace = json.loads((self.work / "models/trace.json").read_text())
        self.assertEqual(trace, VIOLATION["counterexample"]["trace"])
        self.assertEqual([Path(c[2]).name for c in streams.calls], ["installed-smoke.py", "bare-use-smoke.py"])
        self.assertEqual(streams.calls[1][-1], "--archive")
        for model in smoke.MODELS:
            self.assertTrue((self.work / "models" / model).is_file())

    def test_the_bare_runner_empties_the_environment(self):
        completed = smoke.run_bare(["/usr/bin/env"])
        self.assertEqual(completed.stdout.strip(), "PATH=")

    def test_failures(self):
        cases = (
            ({"version": done(["dive"], 0, "tlc 1\n")}, "--version printed"),
            ({"version": done(["dive"], 1)}, "--version exited 1"),
            ({"success": done(["dive"], 10)}, "Counter check exited 10"),
            ({"success": done(["dive"], 0, json.dumps({**SUCCESS, "verdict": "unsupported"}))}, "smoke-release-reports.py exited"),
            ({"violation": done(["dive"], 10, json.dumps(VIOLATION))}, "violated invariant exited 10, expected 12"),
            ({"validation": done(["dive"], 0, '{"result": "invalid"}')}, "did not validate"),
            ({"validation": done(["dive"], 4)}, "validate-trace exited 4"),
            ({"tlc": done(["tlc"], 12, "something else")}, "tlc exited 12 without"),
            ({"tlc": done(["tlc"], 0, "Invariant StrictBound is violated")}, "tlc exited 0 without"),
        )
        for overrides, message in cases:
            with self.subTest(message=message), self.assertRaisesRegex(smoke.SmokeError, message):
                self.models(FakeDive(**overrides))

    def test_a_failing_helper_smoke(self):
        with self.assertRaisesRegex(smoke.SmokeError, "installed-smoke.py exited 1"):
            self.models(FakeDive(), Streams(1))


class WholeSmoke(Case):
    def test_linux_skips_the_macos_tools(self):
        archive = self.archive()
        host_calls = []

        def host(command, *, cwd=None):
            host_calls.append(command[0])
            return smoke.run_host(command, cwd=cwd)

        name = smoke.smoke(archive, self.work, minimum="11.0", host=host, bare=FakeDive(), stream=Streams())
        self.assertEqual(name, "dive-v0.3.0-x86_64-unknown-linux-gnu")
        self.assertNotIn("codesign", host_calls)

    def test_darwin_runs_the_macos_tools(self):
        archive = self.archive("aarch64-apple-darwin")
        tools = Darwin().tools()
        seen = []

        def host(command, *, cwd=None):
            seen.append(Path(command[0]).name)
            if command[0] in ("codesign", "lipo", "vtool", "otool"):
                return tools(command)
            return smoke.run_host(command, cwd=cwd)

        smoke.smoke(archive, self.work, minimum="11.0", host=host, bare=FakeDive(), stream=Streams())
        self.assertEqual(seen.count("codesign"), 2)

    def test_main_exits_1_on_a_bad_archive(self):
        archive = self.archive()
        archive.write_bytes(b"not gzip")
        package.write_checksum(archive)
        with unittest.mock.patch("sys.stderr", io.StringIO()) as stderr:
            self.assertEqual(smoke.main([str(archive)]), 1)
        self.assertIn("smoke:", stderr.getvalue())


if __name__ == "__main__":
    unittest.main()
