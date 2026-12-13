#!/usr/bin/env python3
"""Offline tests for scripts/symbolic/fetch-recomp-inputs.py.

A fake downloader serves content whose digests are patched into the pins, so
nothing reaches the network. The tests pin the cache layout, verify-on-use
repair, no download for a complete cache, failures by name with nothing left
behind, stdout carrying only the directory, and concurrent runs on one cache.
Run: python3 -I scripts/symbolic/test-fetch-recomp-inputs.py
"""

from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import os
from pathlib import Path
import tempfile
import threading
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("fetch_recomp", HERE / "fetch-recomp-inputs.py")
assert SPEC and SPEC.loader
fetch = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(fetch)

NAMES = [name for _, name in fetch.pins()]
BODY = {name: f"---- {name} ----\n".encode() for name in NAMES}
FAKE_PINS = "".join(f"{hashlib.sha256(BODY[n]).hexdigest()} {n}\n" for n in NAMES)


class Server:
    """Serves BODY by URL and counts requests; ``bad`` names get wrong bytes, ``down`` names fail."""

    def __init__(self, bad=(), down=(), gate: threading.Barrier | None = None):
        self.bad, self.down, self.gate = set(bad), set(down), gate
        self.requests: list[str] = []
        self.lock = threading.Lock()

    def __call__(self, url: str) -> bytes:
        name = url.removeprefix(fetch.URL)
        with self.lock:
            self.requests.append(name)
        if self.gate is not None:
            self.gate.wait(timeout=5)
        if name in self.down:
            raise OSError("connection refused")
        return b"tampered" if name in self.bad else BODY[name]


class Case(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.cache = Path(self._tmp.name) / "recomp-verify" / fetch.COMMIT
        patcher = mock.patch.object(fetch, "PINS", FAKE_PINS)
        patcher.start()
        self.addCleanup(patcher.stop)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def leftovers(self) -> list[str]:
        return sorted(p.name for p in self.cache.rglob("*.part")) if self.cache.exists() else []


class Pins(unittest.TestCase):
    def test_the_pinned_set(self) -> None:
        self.assertEqual(len(fetch.pins()), 14)
        self.assertEqual(fetch.COMMIT, "0cbd95f0002af10f70f25c87638e8f2673229f2e")
        self.assertIn(("f8a2f7c1ba9bac7d06734c3acba43c1ad8523e46cb7d4cae8d2cd0a41554d31b", "toy_mutex/2/ToyMutex.tla"),
                      fetch.pins())
        self.assertTrue(fetch.URL.endswith(f"/cmu-soda/recomp-verify/{fetch.COMMIT}/benchmarks/tla/"))


class Fetching(Case):
    def test_fetches_then_reuses(self) -> None:
        server = Server()
        fetch.fetch_all(self.cache, server)
        self.assertEqual(sorted(server.requests), sorted(NAMES))
        for name in NAMES:
            self.assertEqual((self.cache / name).read_bytes(), BODY[name])
        again = Server()
        fetch.fetch_all(self.cache, again)
        self.assertEqual(again.requests, [])

    def test_repairs_only_damaged_or_missing_files(self) -> None:
        fetch.fetch_all(self.cache, Server())
        (self.cache / NAMES[0]).write_bytes(b"truncated")
        (self.cache / NAMES[3]).unlink()
        server = Server()
        fetch.fetch_all(self.cache, server)
        self.assertEqual(sorted(server.requests), sorted([NAMES[0], NAMES[3]]))
        self.assertEqual((self.cache / NAMES[0]).read_bytes(), BODY[NAMES[0]])

    def test_digest_mismatch_names_the_file_and_leaves_no_part(self) -> None:
        with self.assertRaisesRegex(fetch.Failure, f"digest mismatch: {NAMES[2]}"):
            fetch.fetch_all(self.cache, Server(bad={NAMES[2]}))
        self.assertFalse((self.cache / NAMES[2]).exists())
        self.assertEqual(self.leftovers(), [])

    def test_download_failure_names_the_file(self) -> None:
        with self.assertRaisesRegex(fetch.Failure, f"download failed: {NAMES[1]}"):
            fetch.fetch_all(self.cache, Server(down={NAMES[1]}))
        self.assertEqual(self.leftovers(), [])

    def test_concurrent_runs_share_one_cache(self) -> None:
        # Both runs download every file at the same moment; neither removes the other's partial file.
        gate = threading.Barrier(2)
        server = Server(gate=gate)
        errors: list[BaseException] = []

        def one() -> None:
            try:
                fetch.fetch_all(self.cache, server)
            except BaseException as error:  # noqa: BLE001 - reported below
                errors.append(error)

        threads = [threading.Thread(target=one) for _ in range(2)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=30)
        self.assertEqual(errors, [])
        self.assertEqual(len(server.requests), 2 * len(NAMES))
        for name in NAMES:
            self.assertEqual((self.cache / name).read_bytes(), BODY[name])
        self.assertEqual(self.leftovers(), [])


class Main(Case):
    def run_main(self, server: Server) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        env = {"DIVE_CACHE_DIR": str(self.cache.parents[1])}
        with mock.patch.dict(os.environ, env), mock.patch.object(fetch, "download", server), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = fetch.main([])
        return code, out.getvalue(), err.getvalue()

    def test_stdout_is_only_the_directory(self) -> None:
        self.assertEqual(self.run_main(Server()), (0, f"{self.cache}\n", ""))

    def test_failure_prints_nothing_on_stdout(self) -> None:
        code, out, err = self.run_main(Server(bad={NAMES[5]}))
        self.assertEqual((code, out), (1, ""))
        self.assertEqual(err, f"fetch-recomp-inputs: digest mismatch: {NAMES[5]}\n")


if __name__ == "__main__":
    unittest.main()
