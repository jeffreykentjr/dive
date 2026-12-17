#!/usr/bin/env python3
"""Launch a capped review node with the pinned oracle and corpus cache."""

from pathlib import Path
import runpy

if __name__ == "__main__":
    launcher = runpy.run_path(str(Path(__file__).with_name("gate-node.py")))
    raise SystemExit(launcher["main"](["--review"]))
