#!/usr/bin/env bash
# Qualify one exact Sail/Dive pair on the isolated S7 measurement host.
# Usage: s7-chain-0.3.sh SAIL_SHA DIVE_SHA [--smoke-only]
set -euo pipefail

if [[ $# -lt 2 || $# -gt 3 || ! $1 =~ ^[a-f0-9]{40}$ || ! $2 =~ ^[a-f0-9]{40}$ ]]; then
    printf 'usage: %s SAIL_SHA DIVE_SHA [--smoke-only]\n' "$0" >&2
    exit 2
fi
sail_rev=$1
dive_rev=$2
smoke=${3:-}
[[ -z $smoke || $smoke == --smoke-only ]]
s7_tools=$(cd -- "$(dirname -- "$0")" && pwd)
s7_root=$HOME/dive
s7_out=$(mktemp -d "${S7_RESULTS_ROOT:-$HOME}/s7-0.3.XXXXXXXX")
printf 'S7 results %s\n' "$s7_out"
exec > >(tee "$s7_out/chain.log") 2>&1
if [[ -z $smoke ]]; then
    # The smoke can run elsewhere. Timing must use the S7 host from the plan.
    imds=http://169.254.169.254/latest
    token=$(curl -fsS --max-time 5 --noproxy '*' -X PUT \
        -H 'X-aws-ec2-metadata-token-ttl-seconds: 60' "$imds/api/token")
    curl -fsS --max-time 5 --noproxy '*' -H "X-aws-ec2-metadata-token: $token" \
        "$imds/dynamic/instance-identity/document" > "$s7_out/instance.json"
    unset token
    if ! jq -e '.instanceType == "c7i.8xlarge"' "$s7_out/instance.json" >/dev/null; then
        printf 'S7 timings require a dedicated c7i.8xlarge\n' >&2
        exit 1
    fi
fi
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-4}
unset JAVA_TOOL_OPTIONS _JAVA_OPTIONS JDK_JAVA_OPTIONS CLASSPATH S7_N
unset DIVE_COMPAT DIVE_CORE_OPT DIVE_CHAOS
export JAVA TLA2TOOLS
if [[ -z ${JAVA:-} || -z ${TLA2TOOLS:-} ]]; then
    source "$s7_tools/s7-env.sh"
fi
[[ -x $JAVA && -r $TLA2TOOLS ]]
export OUT=$s7_out/data
mkdir "$OUT"

# The S7 builder uses tools installed by the measurement node bootstrap.
# It stages the exact executable and native temporal worker together.
label=s7v03
bash "$s7_tools/s7-build.sh" "$label" "$sail_rev"
[[ $(cat "$HOME/inst-$label.rev") == "$sail_rev" ]]
source "$HOME/.cargo/env"
export CARGO_NET_GIT_FETCH_WITH_CLI=true
(
    cd "$HOME/src-$label"
    cargo metadata --format-version 1 --locked
) > "$s7_out/metadata.json"
python3 - "$s7_out/metadata.json" "$dive_rev" <<'PY'
import json
from pathlib import Path
import sys

packages = json.loads(Path(sys.argv[1]).read_text())["packages"]
dive = [package for package in packages if package["name"].startswith("dive-")]
if not any(package["name"] == "dive-api" for package in dive):
    raise SystemExit("the Sail dependency graph has no Dive API")
for package in dive:
    origin = package["source"] or ""
    if not origin.startswith("git+https://github.com/jeffreykentjr/dive") or origin.split("#")[-1] != sys.argv[2]:
        raise SystemExit(f"{package['name']} does not link the requested Dive revision")
PY

(
    cd "$s7_root"
    git fetch -q origin
    git checkout -q --detach "$dive_rev"
    [[ $(git rev-parse HEAD) == "$dive_rev" ]]
    [[ -z $(git status --porcelain --untracked-files=no) ]]
    CARGO_TARGET_DIR="$s7_out/dive-target" cargo build -q --release --locked -p dive-cli --bin dive
)
export SAIL_BIN="$HOME/inst-$label/bin/sail"
export WORKER="$HOME/inst-$label/bin/sail-runtime-worker"
export BENCH="$HOME/inst-$label/temporal_bench"
export DIVE_BIN="$s7_out/dive-target/release/dive"
export GOLDEN="$s7_root/conformance/golden/tlc-2026.10.06.014338/examples"
export EXAMPLES="$HOME/examples"
python3 - "$s7_root" "$EXAMPLES" "$JAVA" "$TLA2TOOLS" <<'PY_CHECK_PINS'
import hashlib
from pathlib import Path
import subprocess
import sys
import tomllib

root, examples, java, jar = map(Path, sys.argv[1:])
with (root / "conformance/oracles.toml").open("rb") as file:
    oracles = tomllib.load(file)
tlc = next(item for item in oracles["tlc"] if item.get("default"))
with jar.open("rb") as file:
    if hashlib.file_digest(file, "sha256").hexdigest() != tlc["sha256"]:
        raise SystemExit("TLC jar does not match its pin")
if oracles["jre"]["platforms"]["linux-x86_64"]["sha256"] not in java.resolve().parts:
    raise SystemExit("Java is outside the pinned JRE cache")
with (root / "conformance/corpora.toml").open("rb") as file:
    pins = tomllib.load(file)
examples_pin = next(item["commit"] for item in pins["corpus"] if item["id"] == "examples")
if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=examples, text=True).strip() != examples_pin:
    raise SystemExit("Examples does not match its pin")
if subprocess.check_output(["git", "status", "--porcelain"], cwd=examples):
    raise SystemExit("Examples checkout has unpinned edits")
PY_CHECK_PINS
{
    printf 'Sail source %s\nDive source %s\n' "$sail_rev" "$dive_rev"
    "$DIVE_BIN" --version
    "$JAVA" -version
    sha256sum "$JAVA" "$TLA2TOOLS" "$DIVE_BIN" "$SAIL_BIN" "$WORKER" "$BENCH"
    sha256sum "$HOME/src-$label/Cargo.lock" "$s7_root/Cargo.lock" "$s7_tools"/s7*.sh \
        "$s7_tools"/s7*.py "$s7_tools/sail_temporal.py" "$s7_tools/temporal_bench.rs"
    lscpu
    cat /sys/kernel/mm/transparent_hugepage/enabled
    uname -a
} > "$s7_out/identity.txt" 2>&1

# Exercise bound proof reuse without a companion process on PATH, using the
# same input documents that pin the Python preview compatibility contracts.
proof="$s7_out/proofs"
models="$s7_root/crates/dive-api/tests/fixtures/symbolic-formats/python-preview/models"
mkdir "$proof"
(umask 077 && head -c 32 /dev/urandom > "$proof/key")
trap 'rm -f -- "$proof/key"' EXIT
proof_check() {
    env -i PATH= HOME="$proof" DIVE_SYMBOLIC_PROOF_KEY="$proof/key" \
        "$SAIL_BIN" runtime symbolic-check --time-limit 60 "$@"
}
check_proof_row() {
    if ! jq -e "$2" "$1" >/dev/null; then
        printf 'S7 symbolic receipt check failed: %s\n' "$1" >&2
        return 1
    fi
}
for pass in cold warm; do
    proof_check --session "$proof/property" --module "$models/Families.tla" --config "$models/Families.cfg" \
        --property-proof Diagonal --type-invariant TypeOK > "$proof/property-$pass.json"
    proof_check --session "$proof/source" --module "$models/Bounds.tla" --config "$models/Bounds.cfg" \
        --strategy source-obligations --layout Layout --candidate All --property Safety > "$proof/source-$pass.json"
done
check_proof_row "$proof/property-cold.json" \
    '.format == "dive-property-proof-v1" and .proof == "inductive-safety" and .reused_obligations == 0'
check_proof_row "$proof/property-warm.json" \
    '.format == "dive-property-proof-v1" and .proof == "inductive-safety" and (.reused_obligations | type == "number" and . > 0)'
check_proof_row "$proof/source-cold.json" \
    '.format == "dive-source-obligations-v1" and .result == "proved" and .retained == 0'
check_proof_row "$proof/source-warm.json" \
    '.format == "dive-source-obligations-v1" and .result == "proved" and (.retained | type == "number" and . > 0)'
rm -f -- "$proof/key"

python3 -I "$s7_tools/s7.py" fixtures "$label"
receipt="$s7_out/temporal-receipt"
fixture="$OUT/fixtures/DieHard"
mkdir -m 0700 "$receipt"
for pass in cold warm; do
    env -i PATH= SAIL_CACHE_DIR="$receipt/runtime-cache" \
        "$SAIL_BIN" runtime execute --cache "$receipt/cache" \
        --file "$fixture/envelope.json" > "$receipt/$pass.json"
done
if ! jq -e -s --slurpfile fixture "$fixture/fixture.json" '
    length == 2 and (map(.output.result) as [$cold, $warm] |
        $cold.outcome == "completed" and $warm.outcome == "completed" and
        $cold.cache_hit == false and $warm.cache_hit == true and
        ($warm.cache_key | type == "string" and test("^[0-9a-f]{64}$")) and
        ($cold.worker_sha256 | type == "string" and test("^[0-9a-f]{64}$")) and
        $cold.worker_sha256 == $warm.worker_sha256 and
        ($cold.request_sha256 | type == "string" and test("^[0-9a-f]{64}$")) and
        $cold.request_sha256 == $warm.request_sha256 and
        $cold.response == $warm.response and
        $cold.response.outcome == "refuted" and
        $cold.response.native_report.property == $fixture[0].golden.violated_property and
        $cold.response.native_report.statistics.distinct == $fixture[0].golden.distinct and
        ($cold.response.validations | length > 0 and all(.[]; .result == "valid")))
' "$receipt/cold.json" "$receipt/warm.json" >/dev/null; then
    printf 'S7 native temporal receipt check failed: %s\n' "$receipt" >&2
    exit 1
fi
if [[ $smoke == --smoke-only ]]; then
    touch "$s7_out/SMOKE_DONE"
    exit 0
fi

# S7 compares like-for-like check jobs with fresh TLC JVM invocations.
# The proof reuse controls above are a separate Sail-only measurement.
{
    date -u +%FT%TZ
    numactl --hardware
    cat /proc/loadavg
    for fact in /sys/devices/system/cpu/cpu0/cpufreq/scaling_{governor,min_freq,max_freq} \
        /sys/devices/system/cpu/smt/control /sys/devices/system/cpu/intel_pstate/no_turbo; do
        if [[ -r $fact ]]; then
            printf '%s %s\n' "$fact" "$(cat "$fact")"
        fi
    done
} > "$s7_out/timing-host.txt"
find "$HOME/inst-$label" "$OUT/fixtures" "$(dirname -- "$(dirname -- "$JAVA")")" "$TLA2TOOLS" "$DIVE_BIN" \
    -type f -exec cat {} + > /dev/null
for part in latency first loop through only ratio; do
    printf 'S7 %s\n' "$part"
    S7_FRESH=1 python3 -I "$s7_tools/s7.py" "$part" "$label"
done
replay="$label-replay"
ln -sfnT "$HOME/inst-$label" "$HOME/inst-$replay"
ln -sfnT "$HOME/src-$label" "$HOME/src-$replay"
for part in latency loop through; do
    printf 'S7 cached %s\n' "$part"
    S7_FRESH=0 python3 -I "$s7_tools/s7.py" "$part" "$replay"
done
python3 -I "$s7_tools/s7-qualify.py" "$OUT" "$label" "$replay" > "$s7_out/qualification.json"
touch "$s7_out/CHAIN_DONE"
