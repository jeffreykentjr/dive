#!/usr/bin/env bash
# Usage: scripts/aws/gate-node.sh [--review]
# Launches a Linux gate node (c7i.16xlarge) that runs `cargo xtask gate --fast|--full`,
# or a focused clippy and nextest run for named crates, for revisions pushed to origin.
# Up to three gates run at once, one per slot. Slot K has a lock (~/slot-K.lock), a
# worktree (~/wt/slot-K, replaced for each run) and a persistent target directory
# (~/targets/slot-K) that setup warms by building origin/main, so a gate rebuilds only
# what its revision changed. Each slot gets CARGO_BUILD_JOBS and NEXTEST_TEST_THREADS
# of 20. Drive it with scripts/aws/remote-gate.sh. Prints the instance id; export it as
# DIVE_GATE_NODE. Gates are accepted about 10 minutes after launch; slot warming
# finishes later, and a gate queued before then waits for its slot.
# The node powers off, and so terminates, after DIVE_GATE_HOURS (default 24) hours.
# Extend with `scripts/aws/remote-run.py <id> --raw shutdown -h +<minutes>`. Terminate it when done.
# --review (what scripts/aws/review-node.sh runs) launches a review node instead: no
# slots, warming or cargo-deny; it adds Python 3.11 with the dd/CUDD venv of
# scripts/symbolic/requirements.txt (~/symbolic-python, via uv), the Examples corpus
# and the Recomp-Verify inputs, and terminates after DIVE_REVIEW_HOURS (default 8).
# Drive it with scripts/aws/remote-run.sh. Core dumps are off on both kinds of node.
# DRY_RUN=1 prints the generated user data instead of launching.
# Required environment: AWS_PROFILE, DIVE_AWS_AMI (AMI id), DIVE_AWS_INSTANCE_PROFILE
# (IAM instance profile) and DIVE_AWS_GH_TOKEN_PARAM (SSM SecureString parameter
# name holding a GitHub token). The token is never printed.
set -eu
: "${AWS_PROFILE:?set AWS_PROFILE}"
: "${DIVE_AWS_AMI:?set DIVE_AWS_AMI to an Ubuntu x86_64 AMI id}"
: "${DIVE_AWS_INSTANCE_PROFILE:?set DIVE_AWS_INSTANCE_PROFILE to an IAM instance profile that can read the token parameter}"
: "${DIVE_AWS_GH_TOKEN_PARAM:?set DIVE_AWS_GH_TOKEN_PARAM to the SSM SecureString parameter holding a GitHub token}"
REVIEW=; KIND=gate; HOURS=${DIVE_GATE_HOURS:-24}
case ${1:-} in
  '') ;;
  --review) REVIEW=1; KIND=review; HOURS=${DIVE_REVIEW_HOURS:-8} ;;
  *) echo "usage: $0 [--review]" >&2; exit 2 ;;
esac
[[ $HOURS =~ ^[1-9][0-9]*$ ]] || { echo "DIVE_${KIND^^}_HOURS must be a positive whole number" >&2; exit 2; }
export AWS_REGION=${AWS_REGION:-us-east-1} AWS_PAGER=""
UD=$(mktemp)
trap 'rm -f "$UD"' EXIT
{
  echo '#!/bin/bash'
  printf 'AWS_REGION=%q\n' "$AWS_REGION"
  printf 'TOKEN_PARAM=%q\n' "$DIVE_AWS_GH_TOKEN_PARAM"
  printf 'CAP_MINUTES=%q\n' "$((HOURS * 60))"
  printf 'REVIEW=%q\n' "$REVIEW"
} > "$UD"
cat >> "$UD" <<'OUTER'
exec > /var/log/dive-bootstrap.log 2>&1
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
  ~/.local/bin/uv pip install -q --python ~/symbolic-python/bin/python --only-binary dd -r scripts/symbolic/requirements.txt
  ~/symbolic-python/bin/python -c 'import sys; from dd import cudd; assert sys.version_info[:2] == (3, 11)'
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
OUTER
[ -n "${DRY_RUN:-}" ] && { cat "$UD"; exit 0; }
aws ec2 run-instances --image-id "$DIVE_AWS_AMI" --instance-type c7i.16xlarge \
  --iam-instance-profile Name="$DIVE_AWS_INSTANCE_PROFILE" \
  --instance-initiated-shutdown-behavior terminate \
  --block-device-mappings 'DeviceName=/dev/sda1,Ebs={VolumeSize=400,VolumeType=gp3}' \
  --user-data "file://$UD" \
  --tag-specifications "ResourceType=instance,Tags=[{Key=project,Value=dive},{Key=Name,Value=dive-$KIND}]" \
  --query 'Instances[0].InstanceId' --output text
