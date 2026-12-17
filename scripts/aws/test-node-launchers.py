#!/usr/bin/env python3
"""Pin node bootstrap and launch arguments without contacting AWS."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
GATE = "gate-node.py"
REVIEW = "review-node.py"
BENCH = "bench-node.py"
AWS_STUB = '''
import json
import os
import sys
from pathlib import Path
args = sys.argv[1:]
assert args[:2] == ["ec2", "run-instances"], args
user_data = args[args.index("--user-data") + 1]
assert user_data.startswith("file://")
Path(os.environ["AWS_ARGUMENT_RECEIPT"]).write_text(json.dumps({
    "args": args, "script": Path(user_data.removeprefix("file://")).read_text(),
    "region": os.environ["AWS_REGION"], "pager": os.environ["AWS_PAGER"],
}))
print("i-0123456789abcdef0")
'''


class NodeLaunchers(unittest.TestCase):
    def invoke(self, script: str, *args: str, **overrides: str) -> tuple[subprocess.CompletedProcess, dict]:
        with tempfile.TemporaryDirectory(prefix="dive test bootstrap ") as directory:
            root = Path(directory)
            aws = root / "aws"
            aws.write_text(f"#!{sys.executable}\n" + AWS_STUB)
            aws.chmod(0o755)
            receipt = root / "receipt.json"
            env = {
                "HOME": directory,
                "PATH": f"{root}{os.pathsep}{os.environ['PATH']}",
                "AWS_ARGUMENT_RECEIPT": str(receipt),
                "AWS_PROFILE": "offline",
                "DIVE_AWS_AMI": "ami-offline",
                "DIVE_AWS_INSTANCE_PROFILE": "dive-test",
                "DIVE_AWS_GH_TOKEN_PARAM": "/dive/test/token",
                **overrides,
            }
            result = subprocess.run([HERE / script, *args], env=env, text=True, capture_output=True,
                                    check=False, timeout=15)
            return result, json.loads(receipt.read_text()) if receipt.is_file() else {}

    def test_dry_run_boots_each_role_with_a_deadline(self) -> None:
        for script, args, hours, marker in (
            (GATE, (), "1440", "dive-gate-setup"),
            (REVIEW, (), "480", "dive-gate-setup"),
            (BENCH, ("example-revision", "--list"), "1440", "BOOTSTRAP_DONE"),
        ):
            with self.subTest(script=script):
                result, receipt = self.invoke(script, *args, DRY_RUN="1")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(receipt, {})
                self.assertIn(f"CAP_MINUTES={hours}", result.stdout)
                self.assertIn(marker, result.stdout)
                self.assertIn('/dive/test/token', result.stdout)
                checked = subprocess.run(["bash", "-n"], input=result.stdout, text=True, capture_output=True)
                self.assertEqual(checked.returncode, 0, checked.stderr)

    def test_launch_contract_and_default_region(self) -> None:
        for script, args, instance, size, name in (
            (GATE, (), "c7i.16xlarge", "400", "gate"),
            (REVIEW, (), "c7i.16xlarge", "400", "review"),
            (BENCH, ("example-revision", "--list"), "c7i.metal-24xl", "100", "bench"),
        ):
            with self.subTest(script=script):
                result, receipt = self.invoke(script, *args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), "i-0123456789abcdef0")
                self.assertEqual((receipt["region"], receipt["pager"]), ("us-east-1", ""))
                call = receipt["args"]
                for flag, expected in (
                    ("--instance-type", instance),
                    ("--image-id", "ami-offline"),
                    ("--iam-instance-profile", "Name=dive-test"),
                    ("--instance-initiated-shutdown-behavior", "terminate"),
                    ("--block-device-mappings", f"DeviceName=/dev/sda1,Ebs={{VolumeSize={size},VolumeType=gp3}}"),
                    ("--tag-specifications", f"ResourceType=instance,Tags=[{{Key=project,Value=dive}},{{Key=Name,Value=dive-{name}}}]"),
                ):
                    self.assertEqual(call[call.index(flag) + 1], expected)

    def test_invalid_lifetime_does_not_call_aws(self) -> None:
        for script, args, options in (
            (GATE, (), {"DIVE_GATE_HOURS": "0"}),
            (REVIEW, (), {"DIVE_REVIEW_HOURS": "bad"}),
            (BENCH, ("example-revision",), {"DIVE_BENCH_LINGER_MINUTES": "-5"}),
        ):
            with self.subTest(script=script):
                result, receipt = self.invoke(script, *args, **options)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(receipt, {})

    def test_benchmark_arguments_round_trip_as_data(self) -> None:
        args = ["--dive-bin", "~/bins/a named build", "--dive-revision", "test $HOME tag"]
        result, receipt = self.invoke(BENCH, "example-revision", *args, DRY_RUN="1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse(receipt)
        argv, = [line for line in result.stdout.splitlines() if line.startswith("ARGS=(")]
        decoded = subprocess.check_output(
            ["bash", "-c", 'source /dev/stdin; printf "%s\\0" "${ARGS[@]}"'],
            input=argv, text=True,
        )
        self.assertEqual(decoded.split("\0"), [*args, ""])


if __name__ == "__main__":
    unittest.main()
