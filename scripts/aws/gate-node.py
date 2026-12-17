#!/usr/bin/env python3
"""Launch a capped Linux gate or review node."""

from __future__ import annotations

import argparse

from node_launcher import cap_minutes, environment, launch, preamble


BOOTSTRAP = r'''exec > /var/log/dive-bootstrap.log 2>&1
# Hard cap first, so a failed bootstrap cannot leave the node running.
shutdown -h +"$CAP_MINUTES"
set -eu
export DEBIAN_FRONTEND=noninteractive HOME=/root
apt-get update -q && apt-get install -yq build-essential pkg-config git curl jq unzip python3
systemctl stop snapd unattended-upgrades apt-daily.timer apt-daily-upgrade.timer || true
# No core dumps: a crashing run must not fill the disk.
echo '* hard core 0' > /etc/security/limits.d/90-nocore.conf
sysctl -w kernel.core_pattern='|/bin/false'
(cd /tmp && curl -sSfo awscliv2.zip https://awscli.amazonaws.com/awscli-exe-linux-x86_64.zip && unzip -qo awscliv2.zip && ./aws/install --update)
useradd -m -s /bin/bash gate || true
/usr/local/bin/aws ssm get-parameter --region "$AWS_REGION" --name "$TOKEN_PARAM" --with-decryption --query Parameter.Value --output text > /home/gate/.gh-token
chmod 600 /home/gate/.gh-token; chown gate: /home/gate/.gh-token
cat > /home/gate/slots.sh <<'INNER'
# Sourced by setup.sh and gate.sh.
SLOTS=3
export CARGO_BUILD_JOBS=20 NEXTEST_TEST_THREADS=20
# git operations on ~/dive from different slots take turns.
g() { flock ~/git.lock git -C ~/dive "$@"; }
drop_worktree() { g worktree remove --force "$1" 2>/dev/null || true; rm -rf "$1"; g worktree prune; }
INNER
cat > /home/gate/setup.sh <<'INNER'
#!/bin/bash
set -eu
cd ~
source ~/slots.sh
curl -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain 1.99.0 --profile minimal -c clippy,rustfmt >/dev/null
source ~/.cargo/env
curl -LsSf https://get.nexte.st/latest/linux | tar zxf - -C ~/.cargo/bin
[ -n "$REVIEW" ] || cargo install -q --locked cargo-deny
T=$(cat ~/.gh-token)
git clone -q https://x-access-token:$T@github.com/jeffreykentjr/dive.git ~/dive
cd ~/dive
mkdir -p ~/reports ~/wt ~/targets
if [ -n "$REVIEW" ]; then
  export CARGO_TARGET_DIR=~/targets/setup
  GH_TOKEN=$T cargo run -q -p dive-conformance --release -- oracle fetch >/dev/null
  GH_TOKEN=$T cargo run -q -p dive-conformance --release -- corpus fetch --corpus examples >/dev/null
  rm -rf "$CARGO_TARGET_DIR"
  python3 -I scripts/symbolic/fetch-recomp-inputs.py >/dev/null
  curl -LsSf https://astral.sh/uv/install.sh | sh -s -- --no-modify-path >/dev/null
  ~/.local/bin/uv python install -q 3.11
  ~/.local/bin/uv venv -q --python 3.11 ~/symbolic-python
  ~/symbolic-python/bin/python -c 'import sys; assert sys.version_info[:2] == (3, 11)'
  mkdir -p ~/logs ~/locks
  date -u +%FT%TZ > ~/SETUP_DONE
  exit 0
fi
GH_TOKEN=$T cargo run -q -p dive-conformance --release -- oracle fetch >/dev/null
GH_TOKEN=$T cargo run -q -p dive-conformance --release -- corpus fetch >/dev/null
warm() { # build origin/main into slot $1's target from the slot's own worktree path
  local W=~/wt/slot-$1
  drop_worktree "$W"
  g worktree add -q --detach "$W" origin/main && cd "$W" || return 1
  export CARGO_TARGET_DIR=~/targets/slot-$1
  cargo build --workspace --all-targets --locked
  cargo nextest run --workspace --locked --no-run
  cargo clippy --workspace --all-targets --locked
  cd ~ && drop_worktree "$W"
}
# Each warm job holds its slot's lock, so a gate queued meanwhile waits for it.
for K in $(seq 1 "$SLOTS"); do
  exec 9>~/slot-"$K".lock; flock 9
  (warm "$K" > ~/warm-slot-"$K".log 2>&1 || echo "warm failed" >> ~/warm-slot-"$K".log) &
  exec 9>&-
done
touch ~/SETUP_DONE
wait
touch ~/WARM_DONE
INNER
cat > /home/gate/gate.sh <<'INNER'
#!/bin/bash
# gate.sh <sha> <fast|full>, or gate.sh <sha> focused <crate>...: takes a free slot and
# writes ~/reports/<sha>-<key>.{log,md,rc}, where <key> is the mode, or
# focused-<crates joined by commas>; rc is written last.
set -u
source ~/.cargo/env
source ~/slots.sh
SHA=$1; MODE=$2; shift 2
KEY=$MODE; [ "$MODE" = focused ] && KEY=focused-$(IFS=,; echo "$*")
R=~/reports/$SHA-$KEY
while :; do
  for K in $(seq 1 "$SLOTS"); do exec 9>~/slot-"$K".lock; flock -n 9 && break 2; done
  exec 9>&-; sleep 10
done
W=~/wt/slot-$K; T=~/targets/slot-$K
trap 'cd ~; drop_worktree "$W"' EXIT
drop_worktree "$W"
# A slot target grows with every revision; start it cold when the disk runs low.
[ "$(df --output=avail -BG ~ | tail -1 | tr -dc 0-9)" -ge 60 ] || rm -rf "$T"
echo "slot $K" > "$R.log"
g fetch -q origin '+refs/heads/*:refs/remotes/origin/*' '+refs/pull/*/head:refs/remotes/pr/*' >> "$R.log" 2>&1
g worktree add -q --detach "$W" "$SHA" >> "$R.log" 2>&1 || { echo 99 > "$R.rc"; exit 0; }
cd "$W" || { echo 99 > "$R.rc"; exit 0; }
export CARGO_TARGET_DIR=$T GH_TOKEN; GH_TOKEN=$(cat ~/.gh-token)
if [ "$MODE" = focused ]; then
  P=(); for c in "$@"; do P+=(-p "$c"); done
  rc=0; echo "### focused gate (slot $K): $*" > "$R.md"
  step() {
    local name=$1 r; shift
    echo "### $name" >> "$R.log"; "$@" >> "$R.log" 2>&1; r=$?
    echo "- $name: rc=$r" >> "$R.md"; [ "$r" = 0 ] || rc=$r
  }
  step clippy cargo clippy "${P[@]}" --all-targets --locked -- -D warnings
  step nextest cargo nextest run "${P[@]}" --locked
  grep -E '^ +Summary ' "$R.log" | tail -1 >> "$R.md"
else
  rm -f "$T/gate-report.md"
  cargo xtask gate --"$MODE" >> "$R.log" 2>&1; rc=$?
  cp "$T/gate-report.md" "$R.md" 2>/dev/null || sed -n '/^### .cargo xtask gate/,$p' "$R.log" > "$R.md"
fi
echo "$rc" > "$R.rc"
INNER
chmod 644 /home/gate/slots.sh; chmod 755 /home/gate/setup.sh /home/gate/gate.sh
chown gate: /home/gate/slots.sh /home/gate/setup.sh /home/gate/gate.sh
systemd-run --unit=dive-gate-setup --uid=gate --setenv=HOME=/home/gate --setenv=REVIEW="$REVIEW" -p LimitCORE=0 --working-directory=/home/gate /home/gate/setup.sh
'''



def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--review", action="store_true", help="launch a review node with pinned corpora")
    args = parser.parse_args(argv)
    try:
        env = environment()
        kind, lifetime, default = ("review", "DIVE_REVIEW_HOURS", "8") if args.review else ("gate", "DIVE_GATE_HOURS", "24")
        settings = {
            "AWS_REGION": env["AWS_REGION"],
            "TOKEN_PARAM": env["DIVE_AWS_GH_TOKEN_PARAM"],
            "CAP_MINUTES": cap_minutes(env, lifetime, default),
            "REVIEW": "1" if args.review else "",
        }
        return launch(env, kind, "c7i.16xlarge", 400, preamble(settings) + BOOTSTRAP)
    except KeyError as error:
        parser.exit(1, f"set {error.args[0]}\n")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
