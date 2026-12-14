#!/bin/bash
# Gate Y2: run the symbolic scale ladder (scripts/perf/release/y2-manifest.json)
# on one engine, one process at a time, and check every count against the
# recorded Python results. Run from a dive checkout on a bench node:
#
#   scripts/perf/release/node/y2-chain.sh --engine python|rust [--tier short|all]
#       [--only ID,...] [--threads 1,4,8] [--dive BIN] [--wait FILE] OUT-DIR
#
#   --engine python  the Python/CUDD worker: dive check --strategy symbolic with
#                    libexec/dive-symbolic beside dive (scripts/symbolic/package-worker.py)
#   --engine rust    the in-process Rust engine: the same commands with
#                    DIVE_SYMBOLIC_ENGINE=rust, and no libexec/dive-symbolic beside dive
#   --tier short     rows whose recorded Python run took under 20 minutes (default);
#                    all adds the long rows
#   --dive BIN       default ~/bins/dive when it exists, else target/release/dive
#   --wait FILE      start once FILE exists (for example ~/m/CHAIN_DONE)
#
# Writes OUT-DIR/runs.jsonl, OUT-DIR/hostinfo.json and OUT-DIR/work/, logs to
# ~/chain.log (Y2_CHAIN_LOG) and touches OUT-DIR/DONE. records/y2record.py turns runs.jsonl
# into the compact record. Exit status 1 means some run was not ok: a
# count-mismatch row is a soundness failure for the slice owner, never a
# slower number. Environment: see node/y2run.py.
set -u
log=${Y2_CHAIN_LOG:-$HOME/chain.log}
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../.." && pwd)
args=()
wait_for=
out=
dive=
while [[ $# -gt 0 ]]; do
    case $1 in
        --wait) wait_for=$2; shift 2 ;;
        --dive) dive=$2; shift 2 ;;
        --engine|--tier|--only|--threads) args+=("$1" "$2"); shift 2 ;;
        -*) echo "unknown option $1" >&2; exit 2 ;;
        *) [[ -z $out ]] || { echo "one OUT-DIR" >&2; exit 2; }; out=$1; shift ;;
    esac
done
[[ -n $out ]] || { echo "usage: $0 --engine python|rust [options] OUT-DIR" >&2; exit 2; }
if [[ -z $dive ]]; then
    if [[ -x $HOME/bins/dive ]]; then dive=$HOME/bins/dive; else dive=$repo/target/release/dive; fi
fi
if [[ -n $wait_for ]]; then
    while [[ ! -e $wait_for ]]; do sleep 60; done
fi
mkdir -p "$out"
out=$(realpath "$out")
echo "start y2 ${args[*]} $(date -u +%FT%TZ)" >> "$log"
cd "$repo"
python3 "$here/y2run.py" "${args[@]}" --dive "$dive" --out "$out" 2>&1 | tee -a "$out/console.txt"
rc=${PIPESTATUS[0]}
echo "end y2 rc=$rc $(date -u +%FT%TZ)" >> "$log"
exit "$rc"
