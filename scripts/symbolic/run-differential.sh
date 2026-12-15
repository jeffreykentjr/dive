#!/usr/bin/env bash
# shellcheck disable=SC2016,SC2034  # the test table is evaluated with the variables set up below
# Run the symbolic regression suite and print one summary row per test.
#
#   scripts/symbolic/run-differential.sh [options] [TEST...]
#
# The drivers run on plain Python 3.11 (standard library only) in a fresh
# virtual environment. They drive the Rust checker through `dive check` or the
# `symbolic_worker` and `named_induction` examples and compare it with Core,
# the TLC goldens and closed forms.
#
#   --tier fast|slow|all   fast (default) is what CI's Conformance gate runs;
#                          slow is the nightly remainder
#   --impl native          the only implementation; accepted for older callers
#   --dive PATH            dive executable (default target/release/dive)
#   --exporter PATH        symbolic_input (default target/release/examples/symbolic_input);
#                          the named_induction, orbit_graph and orbit_proof
#                          examples sit beside it
#   --rust-checker 'CMD ARGS'
#                          the checker the `worker` tests run (exported as
#                          DIVE_SYMBOLIC_CHECKER; default
#                          target/release/examples/symbolic_worker)
#   --install DIR          installation containing the Rust CLI at DIR/dive
#                          (default uses --dive)
#   --python PATH          the Python 3.11 that creates the venv (default python3.11)
#   --logs DIR             per-test output (default target/symbolic-differential)
#   --list                 print the selected tests and exit
#
# Each test has an entry kind, shown in the table:
#   cli     drives the installed Rust `dive check --strategy ...`; follows --install
#   worker  spawns the checker command directly; follows --rust-checker
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$repo/target}
[[ $target == /* ]] || target=$repo/$target

tier=fast dive=$target/release/dive exporter=$target/release/examples/symbolic_input
rust_checker='' install='' python='' logs=$target/symbolic-differential list=''
selected=()
while (($#)); do
    case $1 in
        --tier) tier=$2; shift 2 ;;
        --impl) [[ $2 == native ]] || { echo "unknown implementation: $2 (only native remains)" >&2; exit 2; }
                shift 2 ;;
        --dive) dive=$(realpath "$2"); shift 2 ;;
        --exporter) exporter=$(realpath "$2"); shift 2 ;;
        --rust-checker) rust_checker=$2; shift 2 ;;
        --install) install=$(realpath "$2"); shift 2 ;;
        --python) python=$(realpath -s "$2"); shift 2 ;;
        --logs) logs=$(realpath -m "$2"); shift 2 ;;
        --list) list=1; shift ;;
        -h|--help) sed -n '3,/^set -e/p' "$0" | sed -n 's/^# \{0,1\}//p'; exit 0 ;;
        -*) echo "unknown option: $1" >&2; exit 2 ;;
        *) selected+=("$1"); shift ;;
    esac
done
case $tier in fast|slow|all) ;; *) echo "unknown tier: $tier" >&2; exit 2 ;; esac

# name | tier | entry | command. The command is evaluated with the variables
# set up below: $py, $dive, $exporter, $named_induction, $installed, $examples
# and $recomp.
tests=(
    'check_source|slow|worker|"$py" "$here/check_source.py" "$examples/KeyValueStore" --dive "$dive" --exporter "$exporter"'
    'check_occupancy|fast|worker|"$py" "$here/check_occupancy.py" "$examples/transaction_commit" --dive "$dive" --exporter "$exporter"'
    'check_occupancy_installed|fast|cli|"$py" "$here/check_occupancy.py" "$examples/transaction_commit" --installed --dive "$installed"'
    'check_transaction_commit|fast|worker|"$py" "$here/check_transaction_commit.py" "$examples/transaction_commit" --dive "$dive" --exporter "$exporter"'
    'check_property_proof|fast|worker|"$py" "$here/check_property_proof.py" "$recomp/lockserv/20/lockserv.tla" "$recomp/two_phase_counter/9/TwoPhaseCounter.tla" --dive "$dive" --exporter "$exporter"'
    'test_auto|fast|cli|"$py" "$here/test_auto.py" "$installed"'
    'test_bounded_path|fast|worker|"$py" "$here/test_bounded_path.py" --dive "$dive" --exporter "$exporter"'
    'test_core_agreement|fast|worker|"$py" "$here/test_core_agreement.py" --dive "$dive" --exporter "$exporter"'
    'test_action_quantifiers|fast|worker|"$py" "$here/test_action_quantifiers.py" --dive "$dive" --exporter "$exporter"'
    'test_partial_operators|fast|worker|"$py" "$here/test_partial_operators.py" --dive "$dive" --exporter "$exporter"'
    'test_compiled|fast|cli|"$py" "$here/test_compiled.py" "$installed" --native'
    'test_hash_order|fast|worker|"$py" "$here/test_hash_order.py" --dive "$dive" --exporter "$exporter"'
    'test_finite_certificate|fast|cli|"$py" "$here/test_finite_certificate.py" "$installed"'
    'test_inferred_layout|fast|cli|"$py" "$here/test_inferred_layout.py" "$installed" --toy-mutex "$recomp/toy_mutex/2/ToyMutex.tla"'
    'test_learning_switch|fast|cli|"$py" "$here/test_learning_switch.py" "$installed" "$recomp/learning_switch_trans/3"'
    'test_learning_switch_i4|slow|cli|"$py" "$here/test_learning_switch.py" "$installed" "$recomp/learning_switch_i4/4-3" --i4'
    'test_named_induction|fast|worker|"$py" "$here/test_named_induction.py" --exporter "$exporter" --checker "$named_induction"'
    'test_property_relations|fast|cli|"$py" "$here/test_property_relations.py" "$installed" --client-server "$recomp/client_server_ae/2-4-2/client_server_ae.tla" --lockserver "$recomp/lockserver/2-2/lockserver.tla"'
    'test_checked_orbit|slow|cli|env DIVE_ORBIT_BIN="$installed" "$py" "$repo/scripts/perf/scale/test_checked_orbit.py"'
    'test_certified_orbit|slow|cli|env DIVE_ORBIT_BIN="$installed" DIVE_ORBIT_GRAPH="$orbit_graph" DIVE_ORBIT_EXPORTER="$exporter" "$py" "$repo/scripts/perf/scale/test_certified_orbit.py"'
    'test_whole_value_predicate|fast|cli|"$py" "$here/test_whole_value_predicate.py" "$installed" --native'
    'test_installed|fast|cli|"$py" -I "$here/installed-smoke.py" "$installed"'
    'check_source_large|slow|worker|"$py" "$here/check_source.py" "$examples/KeyValueStore" --large --growth --dive "$dive" --exporter "$exporter"'
)

chosen=()
chosen_names=()
for row in "${tests[@]}"; do
    IFS='|' read -r name row_tier _ _ <<<"$row"
    if (("${#selected[@]}")); then
        [[ " ${selected[*]} " == *" $name "* ]] || continue
    elif [[ $tier != all && $tier != "$row_tier" ]]; then
        continue
    fi
    chosen+=("$row")
    chosen_names+=("$name")
done

fail() { echo "run-differential: $*" >&2; exit 2; }
for test_name in "${selected[@]}"; do
    [[ " ${chosen_names[*]} " == *" $test_name "* ]] || fail "no regression named $test_name"
done
if [[ $list ]]; then
    printf '%-28s %-5s %s\n' TEST TIER ENTRY
    for row in "${chosen[@]}"; do
        IFS='|' read -r name row_tier entry _ <<<"$row"
        printf '%-28s %-5s %s\n' "$name" "$row_tier" "$entry"
    done
    exit 0
fi
(("${#chosen[@]}")) || fail "no test matches: ${selected[*]}"

[[ -x $dive ]] || fail "missing $dive (cargo build --release --locked -p dive-cli --bin dive)"
[[ -x $exporter ]] || fail "missing $exporter (cargo build --release --locked -p dive-api --example symbolic_input)"
named_induction=$(dirname "$exporter")/named_induction
if [[ " ${chosen_names[*]} " == *' test_named_induction '* ]]; then
    [[ -x $named_induction ]] ||
        fail "missing $named_induction (cargo build --release --locked -p dive-api --example named_induction)"
fi
# The orbit certificates' graph auditor and finite verifier sit beside the exporter.
orbit_graph=$(dirname "$exporter")/orbit_graph
if [[ " ${chosen_names[*]} " == *' test_certified_orbit '* ]]; then
    for helper in "$orbit_graph" "$(dirname "$exporter")/orbit_proof"; do
        [[ -x $helper ]] ||
            fail "missing $helper (cargo build --release --locked -p dive-api --example orbit_graph --example orbit_proof)"
    done
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

unset PYTHONPATH PYTHONHOME PYTHONUSERBASE PYTHONOPTIMIZE
export PYTHONNOUSERSITE=1
python=${python:-python3.11}
"$python" -I -m venv --without-pip "$work/python"
py=$work/python/bin/python
"$py" -c 'import sys; sys.exit(sys.version_info[:2] != (3, 11))' ||
    fail "the regression drivers require Python 3.11"

pin() { "$py" - "$repo/conformance/corpora.toml" <<'PY'
import sys, tomllib
pins = tomllib.load(open(sys.argv[1], "rb"))["corpus"]
print(next(item["commit"] for item in pins if item["id"] == "examples"))
PY
}
cache=${DIVE_CACHE_DIR:-$HOME/.cache/dive}
examples=$cache/git/examples/$(pin)/specifications
[[ -d $examples/KeyValueStore ]] ||
    fail "missing the pinned Examples corpus (dive-conformance corpus fetch --corpus examples)"
recomp=$(python3 -I "$here/fetch-recomp-inputs.py")

if [[ -z $rust_checker ]]; then
    worker=$target/release/examples/symbolic_worker
    [[ " ${chosen[*]} " != *'|worker|'* || -x $worker ]] ||
        fail "missing $worker (cargo build --release --locked -p dive-api --example symbolic_worker)"
    printf -v rust_checker '%q' "$worker"
fi
export DIVE_SYMBOLIC_CHECKER=$rust_checker
installed=${install:+$install/dive}
installed=${installed:-$dive}
[[ -x $installed ]] || fail "missing installed CLI at $installed"

# Run one command; record its wall seconds and the largest resident set, in
# MiB, of any process it waited for.
measure='
import resource, subprocess, sys, time
start = time.monotonic()
status = subprocess.run(sys.argv[2:], stdin=subprocess.DEVNULL).returncode
peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
open(sys.argv[1], "w").write(f"{time.monotonic() - start:.2f} {peak}\n")
sys.exit(1 if status else 0)
'
mkdir -p "$logs"
failed=0
summary=$work/summary
printf '%-28s %-6s %-8s %8s %9s\n' TEST ENTRY RESULT SECONDS PEAK_MIB | tee "$summary"
for row in "${chosen[@]}"; do
    IFS='|' read -r name _ entry command <<<"$row"
    log=$logs/$name.log
    status=0
    (cd "$repo" && eval "\"\$py\" -c \"\$measure\" \"\$work/time\" $command") >"$log" 2>&1 || status=$?
    read -r seconds mib <"$work/time"
    result=pass
    if ((status)); then
        result=FAIL
        failed=1
    fi
    printf '%-28s %-6s %-8s %8s %9s\n' "$name" "$entry" "$result" "$seconds" "$mib" | tee -a "$summary"
    if ((status)); then
        echo "--- $name failed; last lines of $log" >&2
        tail -n 30 "$log" >&2
    fi
done
if [[ -n ${GITHUB_STEP_SUMMARY:-} ]]; then
    { echo '```'; cat "$summary"; echo '```'; } >>"$GITHUB_STEP_SUMMARY"
fi
exit "$failed"
