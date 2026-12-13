#!/usr/bin/env python3
"""Offline tests of the tracked pre-commit hook, ``.githooks/pre-commit``.

Each test builds a scratch repository whose checkers are fakes that log their
arguments and exit with a chosen status, then runs the hook from it. The hook
runs, from the repository top and stopping at the first failure:

1. ``scripts/check-repo-budget.py --quiet``;
2. the shell ratchet: ``tools/check_shell.py`` on a branch that still has
   it, otherwise ``ai-markers shell`` when the branch has
   ``tools/shell-allowlist.txt``, with its standard output dropped;
3. ``scripts/check-docs-prose.py --quiet FILE...`` over the staged user
   documentation (README.md, CHANGELOG.md, docs/user/*.md and
   docs/tlc-differences.md; deletions left out).

A checker a branch does not have is skipped. ``--hook PATH`` runs the tests
against another copy of the hook, for example the shell version it replaced.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HOOK = ROOT / ".githooks/pre-commit"
ENV = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
ENV.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
           GIT_AUTHOR_NAME="Example Person", GIT_AUTHOR_EMAIL="person@example.com",
           GIT_COMMITTER_NAME="Example Person", GIT_COMMITTER_EMAIL="person@example.com")

FAKE = """import os, sys
from pathlib import Path
name = {name!r}
with open(os.environ["HOOK_LOG"], "a", encoding="utf-8") as log:
    log.write(" ".join([name, *sys.argv[1:]]) + " @ " + str(Path.cwd()) + "\\n")
print(name + " says hello on stdout")
print(name + " says hello on stderr", file=sys.stderr)
sys.exit(int(os.environ.get(name.upper() + "_STATUS", "0")))
"""


class Hook(unittest.TestCase):
    def setUp(self) -> None:
        self.dir = Path(tempfile.mkdtemp(prefix="dive-pre-commit-")).resolve()
        self.addCleanup(shutil.rmtree, self.dir, ignore_errors=True)
        self.log = self.dir.parent / (self.dir.name + ".log")
        self.addCleanup(lambda: self.log.unlink(missing_ok=True))
        self.git("init", "-q")
        (self.dir / "seed").write_text("seed\n", encoding="utf-8")
        self.git("add", "seed")
        self.git("-c", "core.hooksPath=/dev/null", "commit", "-q", "-m", "seed")

    def git(self, *args: str) -> None:
        subprocess.run(["git", *args], cwd=self.dir, env=ENV, check=True, capture_output=True)

    def fake(self, path: str, name: str) -> None:
        target = self.dir / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(FAKE.format(name=name), encoding="utf-8")

    def stage(self, *paths: str) -> None:
        for path in paths:
            target = self.dir / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("text\n", encoding="utf-8")
        self.git("add", *paths)

    def run_hook(self, cwd: Path | None = None, **env: str) -> subprocess.CompletedProcess:
        return subprocess.run([str(HOOK)], cwd=cwd or self.dir, env={**ENV, "HOOK_LOG": str(self.log), **env},
                              capture_output=True, text=True, timeout=60)

    def calls(self) -> list[str]:
        if not self.log.exists():
            return []
        return [line.split(" @ ")[0] for line in self.log.read_text(encoding="utf-8").splitlines()]

    def all_fakes(self) -> None:
        self.fake("scripts/check-repo-budget.py", "budget")
        self.fake("tools/check_shell.py", "ratchet")
        self.fake("scripts/check-docs-prose.py", "prose")


class PinnedBehaviour(Hook):
    """What the shell hook did; the Python hook keeps all of it."""

    def test_a_branch_without_checkers_passes(self) -> None:
        result = self.run_hook()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.calls(), [])

    def test_checks_run_in_order_from_the_top(self) -> None:
        self.all_fakes()
        self.stage("README.md")
        (self.dir / "sub").mkdir()
        result = self.run_hook(cwd=self.dir / "sub")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.calls(), ["budget --quiet", "ratchet", "prose --quiet README.md"])
        cwds = {line.split(" @ ")[1] for line in self.log.read_text(encoding="utf-8").splitlines()}
        self.assertEqual(cwds, {str(self.dir)})

    def test_a_failing_budget_stops_the_hook_with_its_status(self) -> None:
        self.all_fakes()
        self.stage("README.md")
        result = self.run_hook(BUDGET_STATUS="3")
        self.assertEqual(result.returncode, 3)
        self.assertEqual(self.calls(), ["budget --quiet"])

    def test_a_failing_ratchet_stops_the_hook_and_keeps_its_stderr(self) -> None:
        self.all_fakes()
        self.stage("README.md")
        result = self.run_hook(RATCHET_STATUS="1")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(self.calls(), ["budget --quiet", "ratchet"])
        self.assertIn("ratchet says hello on stderr", result.stderr)
        self.assertNotIn("ratchet says hello on stdout", result.stdout)

    def test_budget_output_passes_through(self) -> None:
        self.all_fakes()
        result = self.run_hook()
        self.assertIn("budget says hello on stdout", result.stdout)

    def test_prose_sees_only_staged_user_docs(self) -> None:
        self.all_fakes()
        self.stage("CHANGELOG.md", "docs/user/guide.md", "docs/user/deep/more.md", "docs/tlc-differences.md",
                   "docs/developer/ci.md", "src.rs")
        result = self.run_hook()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.calls()[-1],
                         "prose --quiet CHANGELOG.md docs/tlc-differences.md docs/user/deep/more.md docs/user/guide.md")

    def test_prose_is_skipped_without_staged_docs_and_for_deletions(self) -> None:
        self.all_fakes()
        self.stage("README.md")
        self.git("-c", "core.hooksPath=/dev/null", "commit", "-q", "-m", "docs")
        self.git("rm", "-q", "README.md")
        result = self.run_hook()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.calls(), ["budget --quiet", "ratchet"])

    def test_a_failing_prose_check_fails_the_hook(self) -> None:
        self.all_fakes()
        self.stage("README.md")
        self.assertEqual(self.run_hook(PROSE_STATUS="4").returncode, 4)

    def test_missing_checkers_are_skipped(self) -> None:
        self.fake("scripts/check-docs-prose.py", "prose")
        self.stage("README.md")
        result = self.run_hook()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.calls(), ["prose --quiet README.md"])


class BinaryRatchet(Hook):
    """A branch with the allowlist but no tools/check_shell.py runs ``ai-markers shell``."""

    def setUp(self) -> None:
        super().setUp()
        (self.dir / "tools").mkdir()
        (self.dir / "tools/shell-allowlist.txt").write_text("# none\n", encoding="utf-8")
        self.bin = self.dir.parent / (self.dir.name + "-ai-markers")
        self.bin.write_text(f"#!{sys.executable}\n" + FAKE.format(name="ai-markers"), encoding="utf-8")
        self.bin.chmod(0o755)
        self.addCleanup(lambda: self.bin.unlink(missing_ok=True))

    def test_the_binary_runs_the_ratchet(self) -> None:
        result = self.run_hook(AI_MARKERS_BIN=str(self.bin))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.calls(), ["ai-markers shell"])
        self.assertNotIn("says hello on stdout", result.stdout)

    def test_its_failure_fails_the_hook(self) -> None:
        result = self.run_hook(AI_MARKERS_BIN=str(self.bin), **{"AI-MARKERS_STATUS": "1"})
        self.assertEqual(result.returncode, 1)

    def test_no_binary_is_an_error(self) -> None:
        empty = self.dir / "empty-bin"
        empty.mkdir()
        tools = {str(Path(shutil.which(name) or name).parent) for name in ("git", "python3")}
        self.assertFalse(any((Path(d) / "ai-markers").exists() for d in tools), "ai-markers sits beside git")
        result = self.run_hook(PATH=os.pathsep.join([str(empty), *sorted(tools)]), HOME=str(self.dir))
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("ai-markers", result.stderr)


def main() -> int:
    """Parse ``--hook``, then run the suite."""
    global HOOK
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--hook", type=Path, help="hook to test instead of .githooks/pre-commit")
    args, rest = parser.parse_known_args()
    if args.hook:
        HOOK = args.hook.resolve()
    program = unittest.main(argv=[sys.argv[0], *rest], exit=False)
    return 0 if program.result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
