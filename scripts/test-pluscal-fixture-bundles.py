#!/usr/bin/env python3
"""Offline tests for scripts/pluscal_fixture_bundles.py.

Run: python3 -I scripts/test-pluscal-fixture-bundles.py
"""

import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pluscal_fixture_bundles as bundles  # noqa: E402

FILES = {
    "alpha/cases/A.tla": b"---- MODULE A ----\n====\n",
    "alpha/cases/B.tla": b"no newline at the end",
    "alpha/cases/C.tla": "\r\n=== 3 cases/A.tla\n\u00e9\x0c\n\n".encode(),
    "alpha/fixtures/manifest.json": b"",
    "alpha/README.md": b"stays a file\n",
    "single/primary.json": b"{}\n",
    "lineage.json": b"{}\n",
}


def write(root: Path, files: dict[str, bytes]) -> None:
    for path, data in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_bytes(data)


class Bundles(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name) / "fixtures"
        write(self.root, FILES)

    def test_pack_keeps_every_path_and_byte(self) -> None:
        self.assertEqual(bundles.pack(self.root), 4)
        self.assertEqual(
            sorted(bundles.on_disk(self.root)),
            ["alpha.bundle", "alpha/README.md", "lineage.json", "single/primary.json"],
        )
        self.assertEqual(bundles.expand(bundles.on_disk(self.root)), FILES)
        into = self.root.parent / "out"
        bundles.unpack(self.root, into)
        self.assertEqual(bundles.on_disk(into), FILES)

    def test_pack_adds_to_a_bundle(self) -> None:
        bundles.pack(self.root)
        self.assertEqual(bundles.pack(self.root), 0)
        write(self.root, {"alpha/cases/B.tla": b"new", "alpha/cases/D.tla": b"added"})
        self.assertEqual(bundles.pack(self.root), 2)
        want = FILES | {"alpha/cases/B.tla": b"new", "alpha/cases/D.tla": b"added"}
        self.assertEqual(bundles.expand(bundles.on_disk(self.root)), want)

    def test_a_damaged_bundle_is_an_error(self) -> None:
        good = bundles.encode({"a": b"one\n", "b": b"two\n"})
        self.assertEqual(bundles.decode(good), {"a": b"one\n", "b": b"two\n"})
        for bad in (
            good[1:],
            good[:-1],
            good.replace(b"one", b"once"),
            good.replace(b"4 b", b"4 a"),
            good + b"text\n",
        ):
            with self.assertRaises(ValueError):
                bundles.decode(bad)

    def test_a_file_beside_its_packed_copy_is_an_error(self) -> None:
        bundles.pack(self.root)
        write(self.root, {"alpha/cases/A.tla": b"other"})
        with self.assertRaises(ValueError):
            bundles.expand(bundles.on_disk(self.root))

    def test_a_bundle_over_the_file_limit_is_refused(self) -> None:
        write(self.root, {"alpha/cases/Large.tla": b"x" * bundles.MAX_BYTES})
        with self.assertRaises(ValueError):
            bundles.pack(self.root)
        self.assertTrue((self.root / "alpha/cases/A.tla").exists())

    def test_check_names_each_difference_from_a_commit(self) -> None:
        def git(*args: str) -> None:
            who = ["-c", "user.name=t", "-c", "user.email=t@example.com"]
            command = ["git", "-C", str(self.root.parent), *who, *args]
            subprocess.run(command, check=True, capture_output=True)

        def check() -> tuple[int, list[str]]:
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                status = bundles.main(["check", str(self.root), "--rev", "HEAD"])
            return status, out.getvalue().splitlines()

        git("init", "-q")
        git("add", ".")
        git("commit", "-q", "--no-gpg-sign", "-m", "fixtures")
        self.assertEqual(check(), (0, ["7 files at HEAD, 0 differences"]))
        bundles.pack(self.root)
        self.assertEqual(check(), (0, ["7 files at HEAD, 0 differences"]))
        path = self.root / "alpha.bundle"
        path.write_bytes(path.read_bytes().replace(b"MODULE A", b"MODULE Z"))
        (self.root / "lineage.json").unlink()
        write(self.root, {"new.json": b"{}"})
        want = ["missing lineage.json", "extra new.json", "changed alpha/cases/A.tla"]
        self.assertEqual(check(), (1, [*want, "7 files at HEAD, 3 differences"]))
        # A commit that holds bundles is compared by what they hold.
        git("add", ".")
        git("commit", "-q", "--no-gpg-sign", "-m", "packed")
        self.assertEqual(check(), (0, ["7 files at HEAD, 0 differences"]))


if __name__ == "__main__":
    unittest.main()
