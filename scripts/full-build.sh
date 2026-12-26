#!/usr/bin/env bash
# The full build: every Lean module of the repository's Lake packages, through scripts/build-guard.py
# and (with AIR2LEAN_CAS_DIR) the shared Lake artifact cache (docs/build-cache.md).
#
#   scripts/full-build.sh [--lean-threads N] [--rss-mib N] [--logs DIR] [--no-fixtures]
#   scripts/full-build.sh --targets      print the root package's targets, one per line
#
# A bare `lake build` builds only the default targets (ZigLean, Air2Lean, air2lean): the ZigLean
# root imports neither the full-state logic (ZigLean.Sep.*) nor Proofs, so a check run with
# `lake env lean` after it can read stale oleans. "Full build" (docs/ci.md#full-build) means this
# script:
#   - first, in every tracked Lake package, the compiled outputs of modules deleted since they
#     were built (`lean-deps.py --prune-orphans`): Lake keeps them, and a kernel replay checks them;
#   - root package (`--targets`, also what CI's `lake` job builds): `scripts/lean-deps.py --all`,
#     every library and executable of lakefile.toml and every tracked module of each library
#     without explicit roots, whether or not a library root imports it (the per-check builds,
#     `lean-deps.py --build FILES`, derive their modules the same way);
#   - tests/diff: the Outcome, ScheduleSearch, Concurrent and TestAllocator libraries (its
#     executables link archives that scripts/diff.sh builds with Zig; diff.sh builds them on use);
#   - the standalone Lean files (`lean-deps.py --elaborate`): every tracked .lean file outside the
#     libraries that imports only Lean and this package (strength logs, proof-client fixtures,
#     tutorials) is elaborated with `lake env lean`; the negative controls in
#     assurance/lean-files.json must be rejected. Cached per input.
#   - the proof-fixture checks (`scripts/fixture-checks.sh`), after the proof-fixture package
#     (tests/roadmap/lakefile.toml, `scripts/fixtures.py build`: every fixture library, built
#     first so the parallel checks find their modules built): every CI step that runs the check.sh
#     of a fixture with Lean files (they elaborate the files that import a fixture's own generated
#     modules), derived from .github/workflows/ci.yml, with the patched and stock compilers from
#     the shared cache. A unit runs unless a pass of exactly its inputs (every file of the tree,
#     the build outputs, the toolchains) is recorded: an unchanged tree runs none. --no-fixtures
#     skips this phase (scripts/worktree-init.sh).
#   - debug-ID canonicalization: complete native Func binding for every gen-integrity case,
#     plus one fresh independent Assurance replay of the generic CanonSem theorem module.
#     This phase always checks; it has no cached-success marker.
# Memory is charged by need (docs/build-budgets.md#elastic-workloads). The build is one elastic
# admission of --rss-mib (default 4096 MiB: Lake, the scripts, the assurance extractor's build),
# held for all phases. Every Lean elaboration of the Lake phases (root, diff, files and the
# proof-fixture package) takes a sub-admission of its own while it runs, charged 1.3 x its
# module's measured peak (scripts/lean-peaks.py: a guess for a changed or new module) and stopped
# and run again at 11000 MiB if it outgrows that. So does each fixture-check
# unit (its measured peak, scripts/fixture-checks.py). Lake runs up to --lean-threads Lean
# processes at once (default par.py --build-workers), each on one Lean thread; the slots they hold, not the
# thread count, bound the memory, and other workloads are admitted beside them. A budget without
# room for the base beside one 11000 MiB process gets one plain admission of 11000 MiB and one
# Lean thread instead. The guards wait up to AIR2LEAN_LOCK_WAIT seconds (default 3600) for the
# build lock. Prints each phase's time.
set -euo pipefail
cd "$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"

targets() {  # one derivation from lakefile.toml, shared with the per-check builds (lean-deps.py --build)
  python3 -B scripts/lean-deps.py --all
}

threads='' rss=4096 logs='' fixtures=1
while [ $# -gt 0 ]; do
  case $1 in
    --targets) targets; exit 0 ;;
    --lean-threads) threads=${2:?--lean-threads needs a number}; shift 2 ;;
    --rss-mib) rss=${2:?--rss-mib needs a number}; shift 2 ;;
    --logs) logs=${2:?--logs needs a directory}; shift 2 ;;
    --no-fixtures) fixtures=0; shift ;;
    -h|--help) sed -n '2,45p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "full-build: unknown argument $1" >&2; exit 2 ;;
  esac
done
[ -n "$logs" ] || logs=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-full-build.XXXXXX")
mkdir -p "$logs"

# One elastic admission for the whole build: this script runs again inside one guard, and each
# phase's guard inherits it (build-guard.py, INHERIT) instead of queueing again. The phases keep
# their own limits and reports, each within $rss; their sub-admissions hold slots of their own.
# Where the budget leaves no room for an elastic base beside one 11000 MiB Lean process, or inside
# a guard that is not elastic, the build is one plain admission of at most 11000 MiB instead, with
# one Lean process at a time (`build-guard.py --elastic-plan`).
if [ -z "${AIR2LEAN_FULL_BUILD_INNER:-}" ]; then
  # The fixture units' compilers, before the build's admission: a patched-compiler miss builds
  # under a guard of its own (16384 MiB), which cannot run inside the elastic base. Resolved only
  # inside it (scripts/fixture-checks.sh), every unit of a version the cache lacked failed after
  # the whole build ("inheritance_refused", a host with a new cache, 2026-11-24). A compiler that
  # cannot be provided fails its units in the run, naming it, as before.
  [ "$fixtures" = 0 ] || python3 -B scripts/fixture-checks.py --prepare
  read -r mode rss < <(python3 -B scripts/build-guard.py --elastic-plan "$rss")
  inner=(--rss-mib "$rss" --logs "$logs")
  if [ -n "$threads" ] || [ "$mode" = plain ]; then
    threads=${threads:-1}
    inner+=(--lean-threads "$threads")
  else
    threads=$(python3 -B scripts/par.py --build-ceiling)
  fi
  [ "$fixtures" = 1 ] || inner+=(--no-fixtures)
  elastic=()
  if [ "$mode" = elastic ]; then
    elastic=(--elastic)
    echo "full-build: elastic base $rss MiB, each Lean process charged its measured need (logs: $logs)"
  else
    echo "full-build: no room for an elastic build; one admission of $rss MiB, $threads Lean thread(s) (logs: $logs)"
  fi
  status=0
  AIR2LEAN_FULL_BUILD_INNER=$mode python3 -B scripts/build-guard.py --cwd "$PWD" ${elastic[@]+"${elastic[@]}"} \
    --lean-threads "$threads" --jobs 8 --rss-mib "$rss" --report "$logs/full-build.json" \
    --log "$logs/full-build.log" --timeout 28800 --lock-wait "${AIR2LEAN_LOCK_WAIT:-3600}" \
    -- bash "$0" "${inner[@]}" || status=$?
  grep -E '^(full-build|fixture-checks)' "$logs/full-build.log" || true
  # The units that run alone (timing gates), after the build's admission: no guard inside it could
  # exclude the others (scripts/fixture-checks.sh).
  if [ "$status" = 0 ] && [ "$fixtures" = 1 ]; then
    scripts/fixture-checks.sh --alone --logs "$logs/fixtures" || status=$?
  fi
  exit "$status"
fi
lean=()
fixture_threads=()
requested_threads=$threads
if [ -n "$threads" ]; then
  fixture_threads=(--build-lean-threads "$threads")
fi
# A busy host at admission may have spare cores by the next Lake invocation.
size_phase() {
  threads=${requested_threads:-$(python3 -B scripts/par.py --build-workers)}
  if [ "$1" != canon ]; then echo "full-build: $1 up to $threads Lean processes"; fi
}
if [ "$AIR2LEAN_FULL_BUILD_INNER" = elastic ]; then
  lean=(--lean-processes "$(lean --print-prefix)")  # the toolchain's lean, run through the guard
  # Each Lean process's guard report (module, charge, wait, time, exact peak), beside the phase logs.
  export AIR2LEAN_LEAN_REPORTS="$logs/lean-processes"
  mkdir -p "$AIR2LEAN_LEAN_REPORTS"
fi

# guarded NAME DIR [GUARD-OPTION...] -- CMD...: CMD in DIR under an inheriting build-guard of
# $rss (later options win), through the shared Lake cache. Its timeout is the build's: its Lean
# processes may wait for admission.
guarded() {
  local name=$1 dir=$2 start=$SECONDS options=()
  shift 2
  while [ "$1" != -- ]; do options+=("$1"); shift; done
  shift
  if ! python3 -B scripts/cas.py run -- python3 -B scripts/build-guard.py --cwd "$dir" \
      --lean-threads "$threads" --jobs "${jobs:-1}" --rss-mib "$rss" ${options[@]+"${options[@]}"} \
      --report "$logs/$name.json" --log "$logs/$name.log" --timeout 28800 \
      --lock-wait "${AIR2LEAN_LOCK_WAIT:-3600}" -- "$@"; then
    echo "full-build: $name failed (log: $logs/$name.log)" >&2
    # The cause in this script's own output: the log may live in a temporary directory its caller
    # removes (scripts/preflight.sh). Its error lines, else its last lines; the prefix keeps them
    # in the outer summary (above).
    { grep -m 40 'error:' "$logs/$name.log" || tail -n 20 "$logs/$name.log"; } \
      | sed "s/^/full-build: $name | /" >&2 || true
    exit 1
  fi
  echo "full-build: $name $((SECONDS - start)) s"
}

# The precompiled fsym libraries (docs/build-cache.md#precompiled-fsym): FsymDeps must be the import
# closure of Fsym and Lake must build them as listed, else an importer of Auto fails to load them.
python3 -B scripts/lean-deps.py --precompiled check || { echo 'full-build: precompiled libraries are stale' >&2; exit 1; }
# Lake never removes what it compiled from a module deleted since, and the kernel-replay receipts
# check every olean below a module's name (scripts/assumptions.py `module_needs` refuses those).
python3 -B scripts/lean-deps.py --prune-orphans
root=()
# The mandatory canon phase below includes structural case coverage (gen-integrity.py case-coverage).
while IFS= read -r target; do root+=("$target"); done < <(targets)
size_phase root
guarded root "$PWD" ${lean[@]+"${lean[@]}"} -- lake build "${root[@]}"
size_phase diff
guarded diff "$PWD/tests/diff" ${lean[@]+"${lean[@]}"} -- lake build Outcome ScheduleSearch Concurrent TestAllocator
# Lean files that only a `lake env lean` elaborates (strength logs, fixtures, tutorials): the
# libraries' modules cannot import them. Up to $threads at once; in an elastic build each `lean`
# is its own sub-admission (the guard's --rss-mib holds only the `lake env` processes). Results
# are remembered per input (lean-deps.py), so an unchanged file costs nothing.
size_phase files
jobs=$threads guarded files "$PWD" ${lean[@]+"${lean[@]}"} -- \
  python3 -B scripts/lean-deps.py --elaborate --mem-mib 256
# Retain per-case native binding evidence and the one generic kernel audit beside the logs.
canon_artifacts=$(mktemp -d "$logs/canon.XXXXXX")
# The native translations share the base admission. Allow a GiB per worker
# (two workers measured below 2 GiB). The subsequent kernel replay applies
# its own larger per-worker charge in assumptions.py.
size_phase canon
canon_jobs=$((rss / 1024))
if ((canon_jobs < 1)); then canon_jobs=1; fi
if ((canon_jobs > threads)); then canon_jobs=$threads; fi
echo "full-build: canon up to $canon_jobs concurrent translations"
jobs=$canon_jobs guarded canon "$PWD" --lean-threads 1 -- \
  python3 -I -B scripts/gen-integrity.py certify --work-dir "$canon_artifacts/work"
# The proof-fixture checks CI runs, in their own guard (scripts/fixture-checks.sh). It builds the
# proof-fixture package (tests/roadmap/lakefile.toml), every library, first, once: the checks run
# in parallel, and two Lake builds of one workspace must not build the same module at once.
if [ "$fixtures" = 1 ]; then
  # Within this build's elastic admission: the package's Lean processes and the units take
  # sub-admissions, each unit charged its measured peak (scripts/fixture-checks.py `schedule`).
  # The package is built by up to $threads Lean processes at once, like the phases above; a
  # unit's own Lake keeps one.
  scripts/fixture-checks.sh --together --logs "$logs/fixtures" --rss-mib "$rss" --lean-threads 1 \
    ${fixture_threads[@]+"${fixture_threads[@]}"} \
    || { echo 'full-build: fixtures failed' >&2; exit 1; }
fi
