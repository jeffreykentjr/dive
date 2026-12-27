#!/usr/bin/env python3
"""Offline tests for scripts/oracle_runs.py. Run: python3 -I scripts/test-oracle-runs.py"""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location("oracle_runs", Path(__file__).resolve().parent / "oracle_runs.py")
assert SPEC and SPEC.loader
oracle_runs = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(oracle_runs)

FILES = {
    "A.stdout": b"one\r\ntwo\n\nno newline \xe2\x80\xa8 end",
    "A.stderr": b"",
    "A.exit": b"12\n",
    "A.trace.command": b"java\n",
    "B.depth0.stdout": b"\n",
}


class PackTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.dir = self.root / "runs"
        self.dir.mkdir()

    def fill(self, files: dict[str, bytes]) -> None:
        for name, data in files.items():
            (self.dir / name).write_bytes(data)

    def names(self) -> list[str]:
        return sorted(file.name for file in self.dir.iterdir())

    def unpacked(self) -> dict[str, bytes]:
        out = self.root / "out"
        oracle_runs.unpack(self.dir, out)
        return {file.name: file.read_bytes() for file in out.iterdir()}

    def test_round_trip_keeps_bytes_and_absent_files(self) -> None:
        self.fill(FILES)
        oracle_runs.pack(self.dir, [])
        self.assertEqual(self.names(), ["runs.json"])
        packed = json.loads((self.dir / "runs.json").read_bytes())
        self.assertEqual(packed["A"]["stderr"], [])
        self.assertNotIn("command", packed["A"])
        self.assertEqual(self.unpacked(), FILES)

    def test_other_files_and_binary_runs_stay_unpacked(self) -> None:
        self.fill({**FILES, "A.trace.json": b"{}", "Bin.stdout": b"\xff", "Bin.exit": b"0\n"})
        self.assertIn("Bin", oracle_runs.pack(self.dir, []))
        self.assertEqual(self.names(), ["A.trace.json", "Bin.exit", "Bin.stdout", "runs.json"])
        self.assertEqual(self.unpacked(), FILES)

    def test_groups_take_the_longest_prefix_and_survive_a_repack(self) -> None:
        self.fill({"Er.exit": b"0", "ErProp.exit": b"1", "ErPropInit.exit": b"2"})
        oracle_runs.pack(self.dir, ["ErProp", "ErPropInit"])
        names = ["runs-ErProp.json", "runs-ErPropInit.json", "runs.json"]
        self.assertEqual(self.names(), names)
        self.fill({"ErProp.exit": b"9"})
        oracle_runs.pack(self.dir, [])
        self.assertEqual(self.names(), names)
        self.assertEqual(self.unpacked(), {"Er.exit": b"0", "ErProp.exit": b"9", "ErPropInit.exit": b"2"})

    def test_an_oversized_file_changes_nothing(self) -> None:
        self.fill({"A.stdout": b"x" * oracle_runs.MAX_FILE_BYTES})
        with self.assertRaisesRegex(ValueError, "exceeds"):
            oracle_runs.pack(self.dir, [])
        self.assertEqual(self.names(), ["A.stdout"])

    def test_a_run_packed_twice_or_an_unknown_stream_is_an_error(self) -> None:
        self.fill({"runs.json": b'{"A": {}}', "runs-A.json": b'{"A": {}}'})
        with self.assertRaisesRegex(ValueError, "packed twice"):
            oracle_runs.load(self.dir)
        (self.dir / "runs-A.json").write_bytes(b'{"B": {"stdin": []}}')
        with self.assertRaisesRegex(ValueError, "unknown streams"):
            oracle_runs.load(self.dir)

    def test_an_empty_directory_fails(self) -> None:
        with contextlib.redirect_stderr(io.StringIO()) as stderr:
            self.assertEqual(oracle_runs.main(["pack", str(self.dir)]), 1)
        self.assertIn("no recorded runs", stderr.getvalue())


if __name__ == "__main__":
    unittest.main()
