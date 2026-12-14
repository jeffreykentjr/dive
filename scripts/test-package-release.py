#!/usr/bin/env python3
"""Offline tests for scripts/package-release.py.

They pin what scripts/package-release.sh produced: the tag and target checks,
the notice check, the package layout and file modes, the strip and codesign
commands per target, and the `sha256sum`-format checksum file. A recording
runner stands in for strip and codesign, so the tests need no toolchain.
Run: python3 -I scripts/test-package-release.py
"""

from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import re
import shutil
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SPEC = importlib.util.spec_from_file_location("package_release", HERE / "package-release.py")
assert SPEC and SPEC.loader
package = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(package)

LAYOUT = {
    "dive": 0o755,
    "tlc": 0o755,
    "LICENSE": 0o644,
    "README.md": 0o644,
    "share/dive/tla/FramedFunctions.tla": 0o644,
    "licenses/README.md": 0o644,
    "licenses/stdlib/LICENSE": 0o644,
    "licenses/pluscal/LICENSE": 0o644,
    "licenses/community-modules/LICENSE": 0o644,
    "licenses/tlaps/LICENSE": 0o644,
}


class Recorder:
    def __init__(self) -> None:
        self.commands: list[list[str]] = []

    def __call__(self, command) -> None:
        self.commands.append(list(command))


class Case(unittest.TestCase):
    def setUp(self) -> None:
        self.scratch = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.scratch)
        self.bins = self.scratch / "bin"
        self.bins.mkdir()
        for binary in ("dive", "tlc"):
            (self.bins / binary).write_bytes(f"fake {binary}\n".encode())
        self.out = self.scratch / "dist"

    def build(self, target: str = "x86_64-unknown-linux-gnu", tag: str = "v0.3.0", root: Path = ROOT):
        runner = Recorder()
        archive = package.package_release(self.bins, tag, target, self.out, root=root, run=runner)
        return archive, runner


class Arguments(unittest.TestCase):
    def test_tags(self):
        for tag in ("v0.3.0", "v10.20.30", "v0.3.0-rc.1", "v0.0.0-dryrun.0123abc"):
            with self.subTest(tag=tag):
                self.assertIsNone(package.check_arguments(tag, "aarch64-apple-darwin"))
        for tag in ("0.3.0", "v0.3", "v0.3.0-", "v0.3.0 ", "v0.3.0+build", "vX.Y.Z"):
            with self.subTest(tag=tag):
                self.assertIn("invalid release tag", package.check_arguments(tag, "aarch64-apple-darwin"))

    def test_targets(self):
        for target in package.TARGETS:
            self.assertIsNone(package.check_arguments("v0.3.0", target))
        self.assertIn("unsupported release target", package.check_arguments("v0.3.0", "x86_64-apple-darwin"))

    def test_targets_match_the_release_matrix(self):
        workflow = (ROOT / ".github/workflows/release.yml").read_text(encoding="utf-8")
        matrix = tuple(re.findall(r"^\s+target: (\S+)$", workflow, re.MULTILINE))
        self.assertEqual(matrix, package.TARGETS)

    def test_usage_errors_exit_2(self):
        for argv in (["bin", "0.3.0", "x86_64-unknown-linux-gnu", "dist"], ["bin", "v0.3.0", "riscv64", "dist"]):
            with self.subTest(argv=argv), contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(package.main(argv), 2)
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as raised:
            package.main(["bin", "v0.3.0"])
        self.assertEqual(raised.exception.code, 2)


class Packaging(Case):
    def test_layout_modes_and_ownership(self):
        archive, _ = self.build()
        self.assertEqual(archive, self.out / "dive-v0.3.0-x86_64-unknown-linux-gnu.tar.gz")
        name = "dive-v0.3.0-x86_64-unknown-linux-gnu"
        with tarfile.open(archive) as tar:
            members = tar.getmembers()
            files = {m.name[len(name) + 1 :]: m.mode & 0o777 for m in members if m.isfile()}
            self.assertEqual(files, LAYOUT)
            for member in members:
                self.assertTrue(member.name == name or member.name.startswith(name + "/"), member.name)
                self.assertEqual((member.uid, member.gid, member.uname, member.gname), (0, 0, "", ""))
            readme = tar.extractfile(f"{name}/licenses/README.md")
            assert readme is not None
            self.assertEqual(readme.read(), (ROOT / "crates/dive-sema/bundled/README.md").read_bytes())
            dive = tar.extractfile(f"{name}/dive")
            assert dive is not None
            self.assertEqual(dive.read(), b"fake dive\n")

    def test_checksum_file(self):
        archive, _ = self.build()
        checksum = archive.with_name(archive.name + ".sha256").read_text(encoding="utf-8")
        digest = hashlib.sha256(archive.read_bytes()).hexdigest()
        self.assertEqual(checksum, f"{digest}  {archive.name}\n")
        self.assertEqual(sorted(p.name for p in self.out.iterdir()), [archive.name, archive.name + ".sha256"])

    def test_linux_strip(self):
        for target in ("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"):
            with self.subTest(target=target):
                _, runner = self.build(target)
                self.assertEqual(len(runner.commands), 1)
                strip = runner.commands[0]
                self.assertEqual(strip[:2], ["strip", "--strip-unneeded"])
                self.assertEqual([Path(p).name for p in strip[2:]], ["dive", "tlc"])

    def test_darwin_strip_then_resign(self):
        _, runner = self.build("aarch64-apple-darwin")
        self.assertEqual([c[:2] for c in runner.commands], [["strip", "-x"], ["codesign", "--force"]])
        self.assertEqual(runner.commands[1][2:4], ["--sign", "-"])
        for command in runner.commands:
            self.assertEqual([Path(p).name for p in command[-2:]], ["dive", "tlc"])

    def test_missing_notice(self):
        root = self.scratch / "root"
        for source, _, _ in package.DOCUMENTS:
            (root / source).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / source, root / source)
        (root / "crates/dive-sema/bundled/tlaps/LICENSE").unlink()
        with self.assertRaisesRegex(package.PackageError, "missing release notice: crates/dive-sema/bundled/tlaps/LICENSE"):
            self.build(root=root)
        self.assertFalse(self.out.exists())

    def test_missing_binary(self):
        (self.bins / "tlc").unlink()
        with self.assertRaisesRegex(package.PackageError, "missing binary"):
            self.build()

    def test_tool_failure(self):
        with self.assertRaisesRegex(package.PackageError, "failed"):
            package.run_tool([sys.executable, "-c", "raise SystemExit(3)"])
        with self.assertRaisesRegex(package.PackageError, "failed"):
            package.run_tool([str(self.scratch / "no-such-tool")])


if __name__ == "__main__":
    unittest.main()
