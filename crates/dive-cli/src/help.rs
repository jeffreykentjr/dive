//! Help for native commands that do not have a separate command module.

pub(super) fn command(command: &str) -> Option<&'static str> {
    Some(match command {
        "parse" => {
            "USAGE: dive parse [FILE.tla] [--config FILE.cfg] [--output human|json] [--cst]\n\nParse a specification or configuration without checking a model.\n"
        }
        "analyze" => {
            "USAGE: dive analyze FILE.tla [--output human|json] [--orbit-observers]\n                         [--library-path DIR]... [--module-path DIR]...\n\nResolve modules and analyze the specification without checking a model.\nWith --output json, --orbit-observers lists choice domains and symmetry refusals.\n"
        }
        "check" => CHECK,
        "worker" => {
            "USAGE: dive worker FILE.tla --seed N --fp N --worker-key FILE\n                        [--listen IP:port] [--worker-timeout-ms N] [--worker-max-units N]\n                        [--config FILE.cfg] [--compat=tlc] [--store fp|exact]\n                        [--output human|json]\n\nServe pure Core safety work for `dive check --distributed-worker`; starting a\n\
worker proves no model. Give it the same build, FILE.tla, configuration,\n\
--seed, --fp, --compat, --store and -deadlock as the coordinator.\n\n\
    --worker-key FILE       local file holding the shared 32-byte secret\n\
    --listen IP:port        listening endpoint (default 127.0.0.1:0, printed)\n\
    --worker-timeout-ms N   per-operation and per-unit deadline, 1..60000 (5000)\n\
    --worker-max-units N    exit after N completed units (default: serve until killed)\n"
        }
        "simulate" => {
            "USAGE: dive simulate FILE.tla --traces N|unlimited [--generate] [--depth N]\n                          [--constructive-init]\n                          [--seed N] [--java-time MS] [--aril N] [--stats none|basic]\n                          [--workers COUNT] [--keep-traces K|all]\n                          [--max-report-bytes BYTES] [--max-generated N]\n                          [--sample-unbounded geometric|off] [--sample-mean N]\n                          [--liveness-extend N|auto] [--liveness-budget N|auto]\n                          [--trace-dir DIR] [--trace-format dive|json|tla]\n                          [--trace-ids A..B] [--compat=tlc]\n                          [--exit-codes native|tlc] [--output human|json]\n                          [--time-limit DURATION|none] [--max-memory BYTES|auto|none]\n\nRun sampled traces. The report is the same at any worker count; it keeps the\ndeciding trace and the first K others (default 10). --traces unlimited needs\n--time-limit. --trace-dir writes every validated trace to its own file;\n--trace-ids A..B (instead of --traces) regenerates those traces of the seed.\nMembers of Nat, Int and Seq(S) are drawn (geometric, mean 8) unless\n--sample-unbounded off or --compat=tlc. A temporal PROPERTY is checked on each\ntrace's own behaviors; --liveness-extend continues a trace cut by the depth\n(default: the depth; 0 under --compat=tlc). Successful sampling does not prove\nexhaustive correctness.\n"
        }
        "dfid" => {
            "USAGE: dive dfid FILE.tla --max-level N [--config FILE.cfg]\n                      [--seed N] [--java-time MS] [--worker-seeds S,...]\n                      [--compat=tlc] [--output human|json]\n                      [--time-limit DURATION|none] [--max-memory BYTES|auto|none]\n\nRun supported bounded iterative deepening; incomplete exploration gives no proof.\n"
        }
        "test" => {
            "USAGE: dive test FILE.tla BEFORE ACTION ASSERTION [--config FILE.cfg] [--trace TRACE.json] [--compat=tlc] [--output human|json]\n\nTake one ACTION from each state allowed by BEFORE. Check ASSERTION only on successors.\nThe optional configuration supplies constants and replacements only. A failure writes its independently validated trace to a new file with --trace.\n"
        }
        "validate-trace" => {
            "USAGE: dive validate-trace FILE.tla [--trace TRACE.json] [--inputs RUN.json]\n                                [--config FILE.cfg] [--claim ENDING] [--eval NAME]... [--sample | --repair (experimental)]\n                                [--compat=tlc] [--symmetry-liveness unreduced|refuse|tlc]\n                                [--seed N] [--fp N] [--java-time MS] [-deadlock]\n                                [--output human|json] [--library-path DIR]... [--module-path DIR]...\n\nIndependently validate a counterexample against its specification.\n--eval NAME evaluates a pure constant or state definition at each validated state. Repeat for more definitions. Unavailable with --sample or --repair.\n--repair (experimental) searches for short replacement paths for a named periodic word and requires --output json.\n"
        }
        _ => return None,
    })
}

const CHECK: &str = "USAGE: dive check FILE.tla [OPTIONS]\n\n\
Finite strategies:\n\
    --strategy auto              select a finite strategy or run Core\n\
    --strategy symbolic          exhaust reachable states with decision diagrams\n\
    --strategy compiled          exhaust reachable states in a packed layout\n\
    --strategy occupancy         exhaust reachable populations of interchangeable processes\n\
    --strategy finite-induction  establish a portable inductive predicate\n\
    --strategy symbolic-path     check bounded paths through a finite relation\n\
    --path-bound N               symbolic-path bound in Next steps (required, repeatable)\n\
    --k-induction K              add a K-step induction check to symbolic-path\n\
    --write-path-receipt FILE | --verify-path-receipt FILE\n\
    --strategy smt               check bounded paths or induction with an SMT solver\n\
    --path-bound N               smt bound in Next steps (or --prove-inductive)\n\
    --transition-filter REGEX    bounded smt branches matching step->index\n\
    --invariant-filter REGEX     bounded smt checks matching step->stateINDEX\n\
    --solver PATH                Z3-compatible solver for smt (default: sail on PATH)\n\
    --init NAME --next NAME      initial and next-state predicates, in place of the\n\
    configuration's (both, to replace a SPECIFICATION)\n\
    --type-invariant NAME        select the finite layout invariant\n\
    --const-init NAME            check every value NAME allows the unassigned constants\n\
    --property-proof NAME        prove a named invariant with symbolic\n\
    --prove-inductive            discharge induction obligations for the configured invariants\n\
    --candidate NAME --property NAME   check a named candidate with --type-invariant\n\
    --write-predicate FILE | --verify-predicate FILE\n\
    --recheck MODULE CFG         check another revision with symbolic (repeatable)\n\
    --refine-domains             learn set members for the symbolic layout\n\
    --max-error N [--view NAME]  return up to N distinct failing symbolic paths\n\
    --simulate [--seed N]        sample one symbolic path without proving a bound\n\
    --example-trace FILE         save a validated symbolic-path example or counterexample\n\
    --trace FILE                 write a validated counterexample\n\
    --run-dir DIR                write each counterexample as violation.tla,\n\
    MCviolation.out, violation.itf.json and violation.json (not with auto)\n\
    --max-orbits N               limit occupancy representations\n\
    --workers N                  1..8 workers for symbolic, compiled and auto (default 1)\n\
    --compat tlc|dive            profile, as for Core (finite-induction refuses tlc)\n\
    --time-limit DURATION|none --max-memory BYTES|auto|none (at least 1 MiB;\n\
    auto, the default, is half of physical memory or of a lower cgroup limit)\n\
    --exit-codes native|tlc      process statuses, as for Core (default tlc)\n\
    --output json|human          JSON lines (default) or readable results and trace\n\
    Finite checks exit as Core does: 0 success, 12 invariant\n\
    violation (10 native), 11 deadlock, 3 refused or inconclusive, 4 internal error,\n\
    5 stopped or interrupted.\n\n\
Core options:\n\
    --strategy bounded-path --path-bound K  check paths through K explicit Next transitions\n\
    --config FILE.cfg       configuration (default FILE.cfg beside the source)\n\
    --init NAME --next NAME predicates in place of the configuration's INIT and NEXT\n\
    --compat tlc|dive       TLC-compatible or default profile (or DIVE_COMPAT)\n\
    --workers N|auto        worker count; --sequential forces sequential search\n\
    --seed N --fp N         replay seed and fingerprint polynomial\n\
    --java-time MS          the run's JavaTime (default: the clock at start-up)\n\
    --store fp|exact        fingerprint or exact visited-state keys\n\
    --output human|json     report format (JSON schema 5)\n\
    --exit-codes native|tlc process statuses (default tlc in either profile)\n\
    -deadlock               disable deadlock checking\n\
    --time-limit DURATION|none --max-memory BYTES|auto|none\n\
    --max-states N|none --max-depth N|none\n\
    --action-composition off|tla --symmetry-liveness unreduced|refuse|tlc\n\
    --core-sample N         compare N sampled states' successors (diagnostic)\n\
    --library-path DIR --module-path DIR (repeatable)\n\n\
Supported storage options:\n\
    --frontier-memory-bytes N --frontier-directory DIR\n\
    --candidate-memory-bytes N --candidate-directory DIR --store-compact-bytes N\n\
    --predecessor-memory-bytes N --predecessor-directory DIR\n\
    --checkpoint FILE --checkpoint-after-levels N | --recover FILE\n\
    --checkpoint-counters tlc|retain\n\n\
Experimental options (tuning; flags and behavior may change):\n\
    --periodic-min-states N  first completed-level liveness check (default 65536)\n\
    --lncheck cold-fair     seek a validated fair word from selected original Init states\n\
    --cold-roots N         diversify a cold-fair search across at most N distinct roots\n\
    --cold-init-emissions N  bound original Init emissions inspected for diversification\n\
    --lncheck periodic-all  search every temporal property at each scheduled level\n\
    --independent-frontier  spill self-contained frontier chunks so values can be reclaimed\n\
    --seen-disk-entries N --partitioned-fingerprints --seen-directory DIR --seen-key-bytes N\n\
    --seen-probe-steps N --seen-summary-pairs N\n\n\
Supported distributed options (pure safety; see\n\
    https://github.com/jeffreykentjr/dive/blob/main/docs/user/distributed-safety.md):\n\
    --distributed-worker IP:port  a running `dive worker` endpoint; repeat, 2..64\n\
    --worker-key FILE       local file holding the shared 32-byte secret\n\
    --worker-timeout-ms N   per-operation and per-unit deadline, 1..60000 (5000)\n\
    --distributed-retries N retries of a lost source unit, 0..8 (2)\n\
    Requires --seed and --fp; temporal properties, SYMMETRY, VIEW and runtime\n\
    effects refuse by name. Worker loss past the retries stops with exit 3.\n\n\
Core refuses unsupported options and combinations by name (exit 3), including\n\
--symmetry-liveness tlc with SYMMETRY and temporal properties.\n\
There is no default time limit, as in TLC; the default memory\n\
limit is half of physical memory. Native process statuses are 0 success,\n\
1 rejected input, 10 property violation, 11 deadlock, 12 assumption failure,\n\
13 evaluation error; both conventions retain 2 usage, 3 unsupported/resource\n\
limit, 4 internal error and 5 stopped by a run budget (no verdict).\n";
