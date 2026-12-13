#!/usr/bin/env bash
# Usage: scripts/aws/bench-node.sh <rev> <dive-bench arguments...>
# Launches a quiet x86 bench node (c7i.metal-24xl, SMT and turbo off, 2.4 GHz,
# pinned to CPUs 0-15, see docs/developer/core/09-performance-method.md §2).
# It builds <rev> (pushed to origin), fetches the oracle and corpora, writes
# ~/bins/dive plus the wrappers ~/bins/dive-core (DIVE_ENGINE=core),
# ~/bins/core-memo and ~/bins/core-nomemo, then runs
#   dive-bench <arguments> --runs ~/out/runs.jsonl --summary ~/out/summary.json
# as user `bench`, and touches ~/out/DONE. Prints the instance id.
# Example (core vs reference vs TLC):
#   scripts/aws/bench-node.sh <sha> --dive-bin ~/bins/dive-core --dive-revision <sha>+core \
#     --baseline-bin ~/bins/dive --baseline-revision <sha>+reference \
#     --profile default --workers 1,8 --reps 5 --tlc --timeout 900 --xmx 3g
# The node terminates itself; it cannot run on if forgotten:
# - it powers off, and so terminates, DIVE_BENCH_HOURS (default 24) hours after boot;
# - when the run ends, successful or not, it uploads ~/out as a tarball to
#   DIVE_BENCH_UPLOAD_URL (a presigned PUT URL, optional) and powers off
#   DIVE_BENCH_LINGER_MINUTES later: by default at once after an upload, otherwise
#   after 60 minutes, which is the window to fetch results with scripts/aws/remote-run.py --fetch
#   (as /home/bench/out/...). `none` keeps it up until the hours cap, for a node
#   bootstrapped with `--list` and driven over SSM.
# Extend with `scripts/aws/remote-run.py <id> --raw shutdown -h +<minutes>`. Terminate it when done.
# DRY_RUN=1 prints the generated user data instead of launching.
# Required environment: AWS_PROFILE, DIVE_AWS_AMI (AMI id), DIVE_AWS_INSTANCE_PROFILE
# (IAM instance profile) and DIVE_AWS_GH_TOKEN_PARAM (SSM SecureString parameter
# name holding a GitHub token). The token is never printed.
set -eu
: "${AWS_PROFILE:?set AWS_PROFILE}"
: "${DIVE_AWS_AMI:?set DIVE_AWS_AMI to an Ubuntu x86_64 AMI id}"
: "${DIVE_AWS_INSTANCE_PROFILE:?set DIVE_AWS_INSTANCE_PROFILE to an IAM instance profile that can read the token parameter}"
: "${DIVE_AWS_GH_TOKEN_PARAM:?set DIVE_AWS_GH_TOKEN_PARAM to the SSM SecureString parameter holding a GitHub token}"
HOURS=${DIVE_BENCH_HOURS:-24}
[[ $HOURS =~ ^[1-9][0-9]*$ ]] || { echo "DIVE_BENCH_HOURS must be a positive whole number" >&2; exit 2; }
LINGER=${DIVE_BENCH_LINGER_MINUTES:-}
[[ $LINGER =~ ^([0-9]+|none)?$ ]] || { echo "DIVE_BENCH_LINGER_MINUTES must be a whole number or none" >&2; exit 2; }
export AWS_REGION=${AWS_REGION:-us-east-1} AWS_PAGER=""
REV=${1:?revision}; shift
ARGS="$*"  # arguments must not contain spaces; ~ expands on the node
UD=$(mktemp)
trap 'rm -f "$UD"' EXIT
{
  echo '#!/bin/bash'
  printf 'REV=%q\n' "$REV"
  printf 'ARGS=%q\n' "$ARGS"
  printf 'AWS_REGION=%q\n' "$AWS_REGION"
  printf 'TOKEN_PARAM=%q\n' "$DIVE_AWS_GH_TOKEN_PARAM"
  printf 'CAP_MINUTES=%q\n' "$((HOURS * 60))"
  printf 'LINGER=%q\n' "$LINGER"
  printf 'UPLOAD_URL=%q\n' "${DIVE_BENCH_UPLOAD_URL:-}"
} > "$UD"
cat >> "$UD" <<'OUTER'
exec > /var/log/dive-bootstrap.log 2>&1
# Hard cap first, so a failed bootstrap cannot leave the node running.
shutdown -h +"$CAP_MINUTES"
DEADLINE=$(( $(date +%s) + CAP_MINUTES * 60 ))
set -eu
export DEBIAN_FRONTEND=noninteractive HOME=/root
apt-get update -q && apt-get install -yq build-essential pkg-config git curl jq time numactl unzip
echo off > /sys/devices/system/cpu/smt/control || true
echo 1 > /sys/devices/system/cpu/intel_pstate/no_turbo || true
for c in /sys/devices/system/cpu/cpu[0-9]*; do
  [ -f $c/cpufreq/scaling_governor ] && echo performance > $c/cpufreq/scaling_governor || true
  [ -f $c/cpufreq/scaling_max_freq ] && echo 2400000 > $c/cpufreq/scaling_max_freq || true
  [ -f $c/cpufreq/scaling_min_freq ] && echo 2400000 > $c/cpufreq/scaling_min_freq || true
done
systemctl stop snapd unattended-upgrades apt-daily.timer apt-daily-upgrade.timer || true
(cd /tmp && curl -sSfo awscliv2.zip https://awscli.amazonaws.com/awscli-exe-linux-x86_64.zip && unzip -qo awscliv2.zip && ./aws/install --update)
useradd -m -s /bin/bash bench || true
/usr/local/bin/aws ssm get-parameter --region "$AWS_REGION" --name "$TOKEN_PARAM" --with-decryption --query Parameter.Value --output text > /home/bench/.gh-token
chmod 600 /home/bench/.gh-token; chown bench: /home/bench/.gh-token
cat > /home/bench/run.sh <<'INNER'
#!/bin/bash
set -eu
cd ~
curl -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain 1.99.0 --profile minimal >/dev/null
source ~/.cargo/env
T=$(cat ~/.gh-token)
git clone -q https://x-access-token:$T@github.com/jeffreykentjr/dive.git ~/dive
cd ~/dive && git checkout -q "$1"; shift
GH_TOKEN=$T cargo run -q -p dive-conformance --release -- oracle fetch >/dev/null
GH_TOKEN=$T cargo run -q -p dive-conformance --release -- corpus fetch >/dev/null
cargo build -q --release --locked -p dive-cli -p dive-bench
mkdir -p ~/bins ~/out
cp target/release/dive ~/bins/dive && cp target/release/dive-bench ~/bins/dive-bench
w() { printf '#!/bin/sh\n%s exec %s/bins/dive "$@"\n' "$2" "$HOME" > ~/bins/$1; chmod +x ~/bins/$1; }
w dive-core "DIVE_ENGINE=core"; w core-memo "DIVE_ENGINE=core DIVE_CORE_OPT=+memo"; w core-nomemo "DIVE_ENGINE=core DIVE_CORE_OPT=-memo"
touch ~/BOOTSTRAP_DONE
eval "set -- $*"
taskset -c 0-15 numactl --membind=0 ~/bins/dive-bench "$@" \
  --runs ~/out/runs.jsonl --summary ~/out/summary.json > ~/out/console.txt 2>&1 || true
touch ~/out/DONE
INNER
chmod 755 /home/bench/run.sh; chown bench: /home/bench/run.sh
printf 'REV=%q\nARGS=%q\nLINGER=%q\nUPLOAD_URL=%q\nDEADLINE=%q\n' "$REV" "$ARGS" "$LINGER" "$UPLOAD_URL" "$DEADLINE" > /root/bench.env
chmod 600 /root/bench.env
cat > /root/bench.sh <<'INNER'
#!/bin/bash
# Runs the benchmark as `bench`, then uploads ~/out if asked and powers off.
source /root/bench.env
cd /home/bench
setpriv --reuid=bench --regid=bench --init-groups env HOME=/home/bench USER=bench LOGNAME=bench /home/bench/run.sh "$REV" "$ARGS"
echo "run.sh exited $?"
default=60
if [ -n "$UPLOAD_URL" ] && tar -C /home/bench -czf /root/bench-out.tar.gz out && curl -sSf -T /root/bench-out.tar.gz "$UPLOAD_URL"; then
  echo "uploaded ~/out"; default=0
fi
L=${LINGER:-$default}
[ "$L" = none ] && { echo "keeping the node up until the hours cap"; exit 0; }
left=$(( (DEADLINE - $(date +%s)) / 60 ))
[ "$L" -lt "$left" ] || L=$left
if [ "$L" -le 0 ]; then shutdown -h now; else shutdown -h +"$L"; fi
INNER
chmod 700 /root/bench.sh
systemd-run --unit=dive-bench --working-directory=/home/bench -p StandardOutput=append:/var/log/dive-bench.log -p StandardError=append:/var/log/dive-bench.log /root/bench.sh
OUTER
[ -n "${DRY_RUN:-}" ] && { cat "$UD"; exit 0; }
aws ec2 run-instances --image-id "$DIVE_AWS_AMI" --instance-type c7i.metal-24xl \
  --iam-instance-profile Name="$DIVE_AWS_INSTANCE_PROFILE" \
  --instance-initiated-shutdown-behavior terminate \
  --block-device-mappings 'DeviceName=/dev/sda1,Ebs={VolumeSize=100,VolumeType=gp3}' \
  --user-data "file://$UD" \
  --tag-specifications 'ResourceType=instance,Tags=[{Key=project,Value=dive},{Key=Name,Value=dive-bench}]' \
  --query 'Instances[0].InstanceId' --output text
