#!/usr/bin/env python3
"""Pin the remote gate's command construction and result handling without AWS."""

import contextlib
import io
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

RUNNER = Path(__file__).resolve().with_name("remote-gate.py")
REVISION = "a" * 40
INSTANCE = "i-0123456789abcdef0"

AWS = r'''
import json
import os
from pathlib import Path
import sys

args = sys.argv[1:]
state = Path(os.environ["GATE_FAKE_STATE"])
history = state / "commands"
if args[:2] == ["ssm", "send-command"]:
    command, = json.loads(args[args.index("--parameters") + 1])["commands"]
    with history.open("a") as target:
        target.write(command + "\n")
    (state / "command").write_text(command)
    print("operation-id")
    raise SystemExit(0)
command = (state / "command").read_text()
if "SETUP_DONE" in command or "slots.sh" in command:
    output = "y"
elif "systemd-run" in command:
    output = "queued"
elif command.startswith("cat ") and ".rc" in command:
    output = os.environ["GATE_FAKE_STATUS"]
elif command.startswith("head -c "):
    output = "gate summary"
elif command.startswith("grep "):
    output = "failure tail"
else:
    raise SystemExit(f"unexpected command {command}")
if args[:2] == ["ssm", "list-command-invocations"]:
    print(json.dumps({"CommandInvocations": [{
        "InstanceId": os.environ["DIVE_GATE_NODE"], "Status": "Success",
        "CommandPlugins": [{"Output": output}],
    }]}))
elif args[:2] == ["ssm", "get-command-invocation"]:
    query = args[args.index("--query") + 1]
    if query == "Status":
        print("Success")
    else:
        print(output)
else:
    raise SystemExit(f"unexpected AWS arguments {args}")
'''


class RemoteGate(unittest.TestCase):
    def invoke(self, args: list[str], status: str = "0") -> tuple[subprocess.CompletedProcess, str]:
        with tempfile.TemporaryDirectory(prefix="dive remote gate ") as directory:
            root = Path(directory)
            aws = root / "aws"
            aws.write_text(f"#!{sys.executable}\n" + AWS)
            aws.chmod(0o755)
            env = dict(os.environ, AWS_PROFILE="offline", DIVE_GATE_NODE=INSTANCE,
                       PATH=f"{root}{os.pathsep}{os.environ['PATH']}",
                       GATE_FAKE_STATE=directory, GATE_FAKE_STATUS=status)
            main = runpy.run_path(str(RUNNER))["main"]
            with (
                patch.dict(os.environ, env, clear=True), patch("time.sleep"),
                patch.object(sys, "argv", [str(RUNNER)]),
                contextlib.redirect_stdout(io.StringIO()) as output,
                contextlib.redirect_stderr(io.StringIO()) as errors,
            ):
                try:
                    status = main(args)
                except SystemExit as error:
                    status = error.code
            result = subprocess.CompletedProcess(args, status, output.getvalue(), errors.getvalue())
            history = root / "commands"
            return result, history.read_text() if history.is_file() else ""

    def test_fast_report_and_exact_revision(self) -> None:
        result, commands = self.invoke([REVISION, "fast"])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("gate summary", result.stdout)
        self.assertIn("remote gate rc=0", result.stdout)
        self.assertIn(f"/home/gate/gate.sh {REVISION} fast", commands)
        self.assertIn(f"/home/gate/reports/{REVISION}-fast.rc", commands)

    def test_focused_failure_returns_gate_status_and_its_log(self) -> None:
        result, commands = self.invoke([REVISION, "focused", "dive-cli", "dive-api"], "99")
        self.assertEqual(result.returncode, 99, result.stderr)
        self.assertIn("failure tail", result.stdout)
        self.assertIn(f"/home/gate/gate.sh {REVISION} focused dive-cli dive-api", commands)
        self.assertIn(f"gate-{REVISION}-focused-dive-cli_dive-api", commands)
        self.assertIn(f"/home/gate/reports/{REVISION}-focused-dive-cli,dive-api.rc", commands)

    def test_invalid_modes_and_crate_names_never_contact_aws(self) -> None:
        for args in (["focused"], ["fast", "dive-api"], ["focused", "bad name"], ["unknown"]):
            with self.subTest(args=args):
                result, commands = self.invoke([REVISION, *args])
                self.assertEqual(result.returncode, 2)
                self.assertFalse(commands)


if __name__ == "__main__":
    unittest.main()
