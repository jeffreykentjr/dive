#!/usr/bin/env bash
# Usage: scripts/aws/review-node.sh
# Launches a review node (c7i.16xlarge, 64 vCPU, 128 GiB) for work too heavy for a
# workstation: review lenses, probe ladders, oracle differentials, release builds.
# It has the pinned Rust toolchain, nextest, the TLC oracle, the Examples corpus, the
# Recomp-Verify inputs and Python 3.11 with dd/CUDD in ~/symbolic-python. It is
# usable about 10 minutes after launch. Drive it with scripts/aws/remote-run.sh.
# Prints the instance id; export it as DIVE_REVIEW_NODE. The node terminates itself
# after DIVE_REVIEW_HOURS (default 8) hours; extend with
# `scripts/aws/remote-run.py <id> --raw shutdown -h +<minutes>`. Terminate it when done.
# Environment as for scripts/aws/gate-node.sh, which this runs with --review.
exec "$(dirname "$0")/gate-node.sh" --review
