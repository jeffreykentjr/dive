#!/usr/bin/env python3
"""Every pinned Example must check successfully on Core, from a bare archive."""

import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tomllib
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

sys.dont_write_bytecode = True

SPEC = importlib.util.spec_from_file_location(
    "bare_use_smoke", Path(__file__).with_name("bare-use-smoke.py")
)
SMOKE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SMOKE)


class ArchiveSmokeTests(unittest.TestCase):
    def test_archive_checks_original_examples_with_an_empty_dive_environment(self):
        root = Path(SMOKE.__file__).resolve().parent.parent
        corpora = tomllib.loads((root / "conformance/corpora.toml").read_text())
        pin = next(entry for entry in corpora["corpus"] if entry["id"] == "examples")
        results = [subprocess.CompletedProcess([], 0)]
        for model in SMOKE.MODELS:
            results.append(subprocess.CompletedProcess([], 0, '{"accepted": true}', ""))
            verdict = {"verdict": "success", "engine": "core"}
            results.append(subprocess.CompletedProcess([], 0, json.dumps(verdict), ""))
        binary = str(Path("/unpacked/dive").resolve())
        with (patch.object(sys, "argv", ["bare-use-smoke.py", binary, "--archive"]),
              patch.object(SMOKE, "fetch_examples") as fetch,
              patch.object(SMOKE.subprocess, "check_output", return_value=pin["commit"] + "\n") as head,
              patch.object(SMOKE.subprocess, "run", side_effect=results) as run,
              redirect_stdout(io.StringIO()) as stdout):
            self.assertEqual(SMOKE.main(), 0)

        checkout, repo, commit = fetch.call_args.args
        self.assertEqual((repo, commit), (pin["repo"], pin["commit"]))
        head.assert_called_once_with(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True)
        git_check, *children = run.call_args_list
        self.assertEqual(git_check.args[0], ["git", "-C", str(checkout), "diff", "--quiet", "HEAD", "--"])
        self.assertNotIn("env", git_check.kwargs)
        self.assertEqual(len(children), 2 * len(SMOKE.MODELS))
        for index, model in enumerate(SMOKE.MODELS):
            source = checkout / "specifications" / f"{model}.tla"
            for subcommand, child in zip(("analyze", "check"), children[index * 2:index * 2 + 2], strict=True):
                self.assertEqual(child.args[0][:3], [binary, subcommand, source.name])
                self.assertEqual(child.kwargs["cwd"], source.parent)
                self.assertEqual(child.kwargs["env"], {"PATH": ""})
                self.assertFalse(any(arg.startswith(("--module-path", "--library-path"))
                                     for arg in child.args[0]))
        self.assertIn("resolved=10, checked=10;", stdout.getvalue())


if __name__ == "__main__":
    unittest.main()
