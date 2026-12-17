#!/usr/bin/env python3
"""Launch a capped quiet host for dive-bench."""

from __future__ import annotations

import argparse
import re
import shlex

from node_launcher import cap_minutes, environment, launch, preamble


BOOTSTRAP = r'''exec > /var/log/dive-bootstrap.log 2>&1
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
args=()
for argument do
  case "$argument" in
    "~") args+=("$HOME") ;;
    "~/"*) args+=("$HOME/${argument:2}") ;;
    *) args+=("$argument") ;;
  esac
done
taskset -c 0-15 numactl --membind=0 ~/bins/dive-bench "${args[@]}" \
  --runs ~/out/runs.jsonl --summary ~/out/summary.json > ~/out/console.txt 2>&1 || true
touch ~/out/DONE
INNER
chmod 755 /home/bench/run.sh; chown bench: /home/bench/run.sh
printf 'REV=%q\nLINGER=%q\nUPLOAD_URL=%q\nDEADLINE=%q\n' "$REV" "$LINGER" "$UPLOAD_URL" "$DEADLINE" > /root/bench.env
declare -p ARGS >> /root/bench.env
chmod 600 /root/bench.env
cat > /root/bench.sh <<'INNER'
#!/bin/bash
# Runs the benchmark as `bench`, then uploads ~/out if asked and powers off.
source /root/bench.env
cd /home/bench
setpriv --reuid=bench --regid=bench --init-groups env HOME=/home/bench USER=bench LOGNAME=bench /home/bench/run.sh "$REV" "${ARGS[@]}"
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
'''



def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", help="pushed branch or commit to build")
    parser.add_argument("bench_args", nargs=argparse.REMAINDER, metavar="BENCH_ARGUMENT")
    args = parser.parse_args()
    try:
        env = environment()
        linger = env.get("DIVE_BENCH_LINGER_MINUTES", "")
        if linger and not re.fullmatch(r"(?:[0-9]+|none)", linger):
            raise ValueError("DIVE_BENCH_LINGER_MINUTES must be a whole number or none")
        settings = {
            "AWS_REGION": env["AWS_REGION"],
            "TOKEN_PARAM": env["DIVE_AWS_GH_TOKEN_PARAM"],
            "CAP_MINUTES": cap_minutes(env, "DIVE_BENCH_HOURS", "24"),
            "REV": args.revision,
            "LINGER": linger,
            "UPLOAD_URL": env.get("DIVE_BENCH_UPLOAD_URL", ""),
        }
        script = preamble(settings) + f"ARGS=({shlex.join(args.bench_args)})\n" + BOOTSTRAP
        return launch(env, "bench", "c7i.metal-24xl", 100, script)
    except KeyError as error:
        parser.exit(1, f"set {error.args[0]}\n")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
