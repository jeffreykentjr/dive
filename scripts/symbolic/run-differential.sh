#!/usr/bin/env bash
# shellcheck disable=SC2016,SC2034  # the test table is evaluated with the variables set up below
# Run the symbolic differential suite and print one summary row per test.
#
#   scripts/symbolic/run-differential.sh [options] [TEST...]
#
#   --tier fast|slow|all   fast (default) is what CI's Conformance gate runs;
#                          slow is the nightly remainder
#   --impl python|rust|both|native
#                          python (default) runs the direct Python oracle tests;
#                          rust runs the row and probe comparisons (entry `port`);
#                          both runs the oracle, comparisons and installed Rust CLI.
#                          native runs the Rust CLI and direct Rust worker regressions
#                          with a fresh Python 3.11 environment
#   --dive PATH            dive executable (default target/release/dive)
#   --exporter PATH        symbolic_input (default target/release/examples/symbolic_input);
#                          the orbit tests use the orbit_graph and orbit_proof beside it
#   --probe PATH           the Rust probe (default target/release/examples/probe)
#   --rust-checker 'CMD ARGS'
#                          the Rust checker `checker_rows` compares with check.py
#                          (default target/release/examples/symbolic_worker when
#                          it is built); without one a compared row fails
#   --base REF             the commit whose port gates and compared rows may not be
#                          lowered (default: where the branch left origin/main);
#                          with it, fast probe_selftest checks only the corpus entries
#                          new or changed since REF unless its other inputs changed
#   --allow-ahead          report a probe entry that is ahead of its gate without
#                          failing; for the merged result of two changes (CI on push)
#   --install DIR          installation containing the Rust CLI at DIR/dive
#                          (default uses --dive)
#   --checker 'CMD ARGS'   command the `worker` tests run in place of
#                          `python check.py` (exported as DIVE_SYMBOLIC_CHECKER)
#   --python PATH          Python 3.11 with dd/CUDD (default target/symbolic-python),
#                          or the interpreter used to create the clean native venv
#                          (default python3.11)
#   --logs DIR             per-test output (default target/symbolic-differential)
#   --list                 print the selected tests and exit
#
# Each test has an entry kind, shown in the table:
#   cli     drives the installed Rust `dive check --strategy ...`; follows --install
#   worker  spawns the checker command directly; follows --checker
#   python  imports the Python worker's modules in-process; has no alternative
#   port    runs both engines and compares them; RESULT is `unported` when the
#           comparison holds only because the Rust side is not there yet
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$repo/target}
[[ $target == /* ]] || target=$repo/$target

tier=fast impl=python dive=$target/release/dive exporter=$target/release/examples/symbolic_input
probe=$target/release/examples/probe rust_checker='' base='' allow_ahead=''
install='' checker='' python='' logs=$target/symbolic-differential list=''
selected=()
while (($#)); do
    case $1 in
        --tier) tier=$2; shift 2 ;;
        --impl) impl=$2; shift 2 ;;
        --dive) dive=$(realpath "$2"); shift 2 ;;
        --exporter) exporter=$(realpath "$2"); shift 2 ;;
        --probe) probe=$(realpath "$2"); shift 2 ;;
        --rust-checker) rust_checker=$2; shift 2 ;;
        --base) base=$2; shift 2 ;;
        --allow-ahead) allow_ahead=1; shift ;;
        --install) install=$(realpath "$2"); shift 2 ;;
        --checker) checker=$2; shift 2 ;;
        --python) python=$(realpath -s "$2"); shift 2 ;;
        --logs) logs=$(realpath -m "$2"); shift 2 ;;
        --list) list=1; shift ;;
        -h|--help) sed -n '3,/^set -e/p' "$0" | sed -n 's/^# \{0,1\}//p'; exit 0 ;;
        -*) echo "unknown option: $1" >&2; exit 2 ;;
        *) selected+=("$1"); shift ;;
    esac
done
case $tier in fast|slow|all) ;; *) echo "unknown tier: $tier" >&2; exit 2 ;; esac
case $impl in python|rust|both|native) ;; *) echo "unknown implementation: $impl" >&2; exit 2 ;; esac
self_base=$base
[[ $tier != all ]] || self_base=''

# name | tier | entry | command. The command is evaluated with the variables
# set up below: $py, $dive, $exporter, $installed, $examples, $recomp, $probe,
# $rust_checker, $base and $allow_ahead. CLI entries always exercise the
# in-process Rust engine.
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
    'test_named_induction|fast|python|"$py" "$here/test_named_induction.py" --exporter "$exporter"'
    'test_property_relations|fast|cli|"$py" "$here/test_property_relations.py" "$installed" --client-server "$recomp/client_server_ae/2-4-2/client_server_ae.tla" --lockserver "$recomp/lockserver/2-2/lockserver.tla"'
    'test_verified_obligations|fast|python|"$py" "$here/test_verified_obligations.py"'
    'test_document_profile|fast|python|"$py" "$here/test_document_profile.py" --exporter "$exporter"'
    'test_exact_integers|fast|python|"$py" "$here/test_exact_integers.py"'
    'test_checked_orbit|slow|cli|env DIVE_ORBIT_BIN="$installed" "$py" "$repo/scripts/perf/scale/test_checked_orbit.py"'
    'test_certified_orbit|slow|cli|env DIVE_ORBIT_BIN="$installed" DIVE_ORBIT_GRAPH="$orbit_graph" DIVE_ORBIT_EXPORTER="$exporter" "$py" "$repo/scripts/perf/scale/test_certified_orbit.py"'
    'test_whole_value_predicate|fast|cli|"$py" "$here/test_whole_value_predicate.py" "$installed" --native'
    'test_installed|fast|cli|"$py" -I "$here/installed-smoke.py" "$installed"'
    'probe_selftest|fast|python|"$py" "$here/differential/compare.py" selftest --exporter "$exporter" --examples "$examples" --recomp "$recomp" ${self_base:+--base "$self_base"}'
    'probe_ladder|fast|port|"$py" "$here/differential/compare.py" run --mode port --right "$probe" --exporter "$exporter" --examples "$examples" --recomp "$recomp" ${base:+--base "$base"} ${allow_ahead:+--allow-ahead}'
    'checker_rows|fast|port|"$py" "$here/differential/rowdiff.py" --complete --dive "$dive" --exporter "$exporter" --examples "$examples" --recomp "$recomp" ${rust_checker:+--rust "$rust_checker"} ${base:+--base "$base"}'
    'checker_cli_rows|slow|cli-oracle|"$py" "$here/differential/rowdiff.py" --dive "$dive" --exporter "$exporter" --examples "$examples" --recomp "$recomp" --installed "$installed" ${base:+--base "$base"}'
    'check_source_large|slow|worker|"$py" "$here/check_source.py" "$examples/KeyValueStore" --large --growth --dive "$dive" --exporter "$exporter"'
)

chosen=()
chosen_names=()
for row in "${tests[@]}"; do
    IFS='|' read -r name row_tier entry _ <<<"$row"
    case "$impl:$entry" in
        both:*|native:cli|native:worker|python:worker|python:python|rust:port) ;;
        *) continue ;;
    esac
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
    [[ " ${chosen_names[*]} " == *" $test_name "* ]] ||
        fail "no regression named $test_name in --impl $impl"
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

if [[ $impl == native ]]; then
    [[ -z $checker ]] || fail "--impl native takes its checker from --rust-checker"
fi
[[ -x $dive ]] || fail "missing $dive (cargo build --release --locked -p dive-cli --bin dive)"
[[ -x $exporter ]] || fail "missing $exporter (cargo build --release --locked -p dive-api --example symbolic_input)"
[[ " ${chosen[*]} " != *'|port|'* || -x $probe ]] ||
    fail "missing $probe (cargo build --release --locked -p dive-symbolic --example probe)"
# The orbit certificates' graph auditor and finite verifier sit beside the exporter.
orbit_graph=$(dirname "$exporter")/orbit_graph
if [[ " ${chosen[*]} " == *'test_certified_orbit|'* ]]; then
    for helper in "$orbit_graph" "$(dirname "$exporter")/orbit_proof"; do
        [[ -x $helper ]] ||
            fail "missing $helper (cargo build --release --locked -p dive-api --example orbit_graph --example orbit_proof)"
    done
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if [[ $impl == native ]]; then
    unset PYTHONPATH PYTHONHOME PYTHONUSERBASE PYTHONOPTIMIZE
    export PYTHONNOUSERSITE=1
    python=${python:-python3.11}
    "$python" -I -m venv --without-pip "$work/python"
    py=$work/python/bin/python
    "$py" -c 'import importlib.util, sys; sys.exit(
        sys.version_info[:2] != (3, 11) or importlib.util.find_spec("dd") is not None
    )' || fail "native regressions require Python 3.11 without dd"
else
    # The historical Python worker needs the dd wheel, which bundles CUDD.
    python=${python:-${DIVE_SYMBOLIC_PYTHON:-}}
    if [[ -z $python ]]; then
        python=$target/symbolic-python/bin/python
        if [[ ! -x $python ]]; then
            python3.11 -m venv "$target/symbolic-python"
            "$target/symbolic-python/bin/pip" install -q --only-binary=dd -r "$here/requirements.txt"
        fi
    fi
    py=$python
    "$py" -c 'import sys; from dd import cudd; assert sys.version_info[:2] == (3, 11)' ||
        fail "$py is not Python 3.11 with dd.cudd"
fi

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

# The Rust checker is the worker example once the port has one.
if [[ -z $rust_checker && -x $target/release/examples/symbolic_worker ]]; then
    printf -v rust_checker '%q' "$target/release/examples/symbolic_worker"
fi
installed=${install:+$install/dive}
installed=${installed:-$dive}
[[ -x $installed ]] || fail "missing installed CLI at $installed"

if [[ $impl == native ]]; then
    [[ -n $rust_checker ]] ||
        fail "missing Rust checker (cargo build --release --locked -p dive-api --example symbolic_worker)"
    export DIVE_SYMBOLIC_CHECKER=$rust_checker
elif [[ -n $checker ]]; then
    export DIVE_SYMBOLIC_CHECKER=$checker
fi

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
    elif [[ $entry == port ]] && grep -q 'not ported' "$log"; then
        result=unported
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
