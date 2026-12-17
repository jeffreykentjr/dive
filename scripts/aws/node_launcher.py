"""Shared EC2 launch arguments for the gate, review and benchmark nodes."""

from __future__ import annotations

import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

SETTINGS = ("AWS_PROFILE", "DIVE_AWS_AMI", "DIVE_AWS_INSTANCE_PROFILE", "DIVE_AWS_GH_TOKEN_PARAM")


def environment() -> dict[str, str]:
    env = dict(os.environ, AWS_PAGER="")
    env["AWS_REGION"] = env.get("AWS_REGION") or "us-east-1"
    for key in SETTINGS:
        if not env.get(key):
            raise KeyError(key)
    return env


def cap_minutes(env: dict[str, str], variable: str, default: str) -> str:
    hours = env.get(variable) or default
    if not re.fullmatch(r"[1-9][0-9]*", hours):
        raise ValueError(f"{variable} must be a positive whole number")
    return str(int(hours) * 60)


def preamble(settings: dict[str, str]) -> str:
    return "#!/bin/bash\n" + "".join(f"{key}={shlex.quote(value)}\n" for key, value in settings.items())


def launch(env: dict[str, str], kind: str, instance: str, volume_gib: int, script: str) -> int:
    if env.get("DRY_RUN"):
        print(script, end="")
        return 0
    with tempfile.TemporaryDirectory(prefix="dive-node-") as directory:
        data = Path(directory) / "user-data"
        data.write_text(script)
        process = subprocess.run(
            ["aws", "ec2", "run-instances", "--image-id", env["DIVE_AWS_AMI"],
             "--instance-type", instance, "--iam-instance-profile", "Name=" + env["DIVE_AWS_INSTANCE_PROFILE"],
             "--instance-initiated-shutdown-behavior", "terminate", "--block-device-mappings",
             f"DeviceName=/dev/sda1,Ebs={{VolumeSize={volume_gib},VolumeType=gp3}}",
             "--user-data", f"file://{data}", "--tag-specifications",
             f"ResourceType=instance,Tags=[{{Key=project,Value=dive}},{{Key=Name,Value=dive-{kind}}}]",
             "--query", "Instances[0].InstanceId", "--output", "text"],
            env=env, check=False,
        )
    return process.returncode
