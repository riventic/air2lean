#!/usr/bin/env bash
# The proof-fixture checks CI runs (scripts/fixture-checks.py, docs/ci.md#full-build), under
# scripts/build-guard.py and through the shared cache; scripts/full-build.sh runs it last.
#
#   scripts/fixture-checks.sh [--logs DIR] [--only TEXT]... [--jobs N] [--rss-mib M] [--lean-threads T]
#                             [--build-lean-threads B] [--rerun] [--together | --alone]
#   scripts/fixture-checks.sh [--logs DIR] --build-only MODULE...   (no audits or pass records)
#   scripts/fixture-checks.sh [--logs DIR] --build-importers MODULE...   (include transitive importers)
#
# The units whose CI step runs alone (a timing gate) run after the others, one at a time, in a
# second guard with --exclusive, which waits until no other guard runs and holds back new ones.
# No such guard fits inside an enclosing shared admission, so there they are refused;
# --together leaves them out (scripts/full-build.sh runs them with --alone after its admission).
#
# The units' compilers are resolved first, outside the guard (a patched-compiler miss builds
# under its own guard). A unit with a recorded pass of exactly its inputs does not run
# (scripts/fixture-checks.py; --rerun: every unit runs); when no unit is left, nothing waits for
# the guard. The others run up to --jobs at once (default par.py --build-workers when elastic) in a --rss-mib
# guard (default 4096, at most an enclosing guard's admission: scripts/full-build.sh;
# docs/build-budgets.md#elastic-workloads), each unit's Lake with up to --lean-threads Lean
# processes (default 1), the longest first, each unit a sub-admission charged its measured peak
# (scripts/fixture-checks.py `schedule`), and each Lean process of the proof-fixture package's
# build one charged its module's (scripts/lean-peaks.py); Lake runs up to --build-lean-threads of
# those at once (default as scripts/full-build.sh's Lake phases: the slots they
# hold bound their memory, not the count). Without room for that (a small budget,
# inside a plain admission) the guard is plain, at most 11000 MiB or the enclosing limit, the
# units' requests share it, and the package is built with --lean-threads. Each unit's wall time, peak RSS and time by process kind go to
# DIR/units.json; the longest are printed. The guard waits up to AIR2LEAN_LOCK_WAIT seconds
# (default 3600) for the build lock. Use a fresh DIR per run. During execution,
# DIR/units/progress.txt shows starts and results in real time. Only the final
# exit status covers shared checks and whole-run failures.
set -euo pipefail
cd "$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"

logs='' args=() jobs='' rss='' threads=1 build_threads='' targets=() adaptive=() phases=(together alone)
while [ $# -gt 0 ]; do
  case $1 in
    --build-only|--build-importers)
      action=$1
      shift
      if [ "$#" = 0 ] || [ "${#args[@]}" != 0 ]; then
        echo "fixture-checks: $action needs modules and excludes --only and --rerun" >&2
        exit 2
      fi
      targets=("$@")
      for target in "$@"; do
        case "$target" in
          -*|'') echo "fixture-checks: expected a module, got '$target'" >&2; exit 2 ;;
        esac
      done
      if [ "$action" = --build-importers ]; then
        plan=$(python3 -B scripts/lean-deps.py --importers "$@")
        targets=()
        while IFS= read -r target; do targets+=("$target"); done <<< "$plan"
      fi
      break ;;
    --build-lean-threads) build_threads=${2:?--build-lean-threads needs a number}; shift 2 ;;
    --logs) logs=${2:?--logs needs a directory}; shift 2 ;;
    --jobs) jobs=${2:?--jobs needs a number}; shift 2 ;;
    --rss-mib) rss=${2:?--rss-mib needs a number}; shift 2 ;;
    --lean-threads) threads=${2:?--lean-threads needs a number}; shift 2 ;;
    --only) args+=("$1" "${2:?$1 needs a value}"); shift 2 ;;
    --rerun) args+=("$1"); shift ;;
    --together|--alone) phases=("${1#--}"); shift ;;
    -h|--help) sed -n '2,29p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "fixture-checks: unknown argument $1" >&2; exit 2 ;;
  esac
done
# The guard's mode and limit (build-guard.py `elastic_plan`).
read -r mode rss < <(python3 -B scripts/build-guard.py --elastic-plan "${rss:-4096}")
elastic=()
[ "$mode" = plain ] || elastic=(--elastic)
if [ "$mode" = plain ]; then
  jobs=${jobs:-8}
  build_threads=${build_threads:-$threads}
else
  build_threads=${build_threads:-auto}
  if [ -z "$jobs" ]; then
    jobs=$(python3 -B scripts/par.py --build-ceiling)
    adaptive=(--adaptive-jobs)
  fi
fi
[ -n "$logs" ] || logs=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-fixture-checks.XXXXXX")
mkdir -p "$logs"

guarded() {
  local name=$1
  shift
  python3 -B scripts/cas.py run -- python3 -B scripts/build-guard.py --cwd "$PWD" ${elastic[@]+"${elastic[@]}"} \
    --lean-threads "$threads" --jobs "$jobs" --rss-mib "$rss" --report "$logs/$name.json" --log "$logs/$name.log" \
    --timeout 28800 --lock-wait "${AIR2LEAN_LOCK_WAIT:-3600}" -- \
    python3 -B scripts/fixture-checks.py --build-lean-threads "$build_threads" ${adaptive[@]+"${adaptive[@]}"} "$@"
}
if [ "${#targets[@]}" != 0 ]; then
  [ "$mode" = elastic ] || build_threads=$threads
  echo "fixture-checks: build only, Lean processes $build_threads (logs: $logs)"
  status=0
  guarded build --build-only "${targets[@]}" || status=$?
  if [ "$status" != 0 ]; then
    grep -A 6 -m 10 '^error:' "$logs/build.log" >&2 || tail -20 "$logs/build.log" >&2 || true
  fi
  exit "$status"
fi
python3 -B scripts/fixture-checks.py --prepare ${args[@]+"${args[@]}"}
start=$SECONDS

# The same environment as the guarded run (the shared cache's Lake variables), so the same keys.
pending() {
  python3 -B scripts/cas.py run -- python3 -B scripts/fixture-checks.py --pending "--$1" ${args[@]+"${args[@]}"}
}

# report NAME: a phase's verdict from DIR/NAME.log.
report() {
  if [ "$2" != 0 ]; then
    grep '^fixture-checks' "$logs/$1.log" >&2 || true
    echo "fixture-checks: failed (log: $logs/$1.log)" >&2
    status=1
    return
  fi
  # The longest units (per-unit rows: the --report file), the totals, the native runs.
  sed -n '/^fixture-checks: longest/,/^fixture-checks: [0-9]/p;/native runs/p' "$logs/$1.log"
}

status=0
for phase in "${phases[@]}"; do
  if [ "$phase" = together ]; then
    pending together && continue
    code=0
    guarded fixtures --together --logs "$logs/units" --report "$logs/units.json" ${args[@]+"${args[@]}"} || code=$?
    report fixtures "$code"
    continue
  fi
  alone=$(python3 -B scripts/fixture-checks.py --list-alone --alone ${args[@]+"${args[@]}"})
  [ -n "$alone" ] || continue
  pending alone && continue
  case ${AIR2LEAN_GUARD_ADMISSION:-} in
    ''|*'"exclusive": true'*) ;;
    *) while IFS= read -r unit; do
         echo "fixture-checks: refused: $unit: runs alone, which no guard inside an enclosing shared admission can do" >&2
       done <<< "$alone"
       status=1
       continue ;;
  esac
  # 12288 MiB, one Lean thread: as docs/perf-budgets.md records.
  code=0
  python3 -B scripts/cas.py run -- python3 -B scripts/build-guard.py --cwd "$PWD" --exclusive \
    --lean-threads 1 --jobs 1 --rss-mib 12288 --report "$logs/alone.json" --log "$logs/alone.log" \
    --timeout 28800 --lock-wait "${AIR2LEAN_LOCK_WAIT:-3600}" -- \
    python3 -B scripts/fixture-checks.py --alone --logs "$logs/alone-units" --report "$logs/alone-units.json" \
    ${args[@]+"${args[@]}"} || code=$?
  report alone "$code"
done
echo "fixture-checks: $((SECONDS - start)) s"
exit "$status"
