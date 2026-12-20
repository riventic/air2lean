#!/usr/bin/env bash
# Fast local pre-flight before a push: every staleness check of a committed generated file or
# record that CI gates on, in a few minutes, so that a round does not fail on a file that only
# needed regenerating. It runs no proof, differential test or mutation; CI still runs everything.
#
#   scripts/preflight.sh [--no-translator] [--no-sources] [--no-materialize] [--pr] [--logs DIR]
#
# --logs DIR keeps the full build's phase logs in DIR/full-build (no full build with
# --no-translator); a failed phase also prints its error lines, else its last lines, into this
# script's output (scripts/full-build.sh).
# scripts/regen.sh regenerates what these checks find stale (`scripts/regen.sh --check` runs this).
# First it materializes the whole-tree generated files (assurance/generated.json; not committed,
# docs/ci.md#whole-tree-generated-files): `scripts/generated.py materialize` regenerates the
# coverage inventories (pinned pristine compiler sources, scripts/cas.py) and the premise index,
# and fetches the theorem inventory and the provenance fixtures from the `generated` branch when it is reachable (CI
# regenerates and strictly checks them on the PR's tree; --pr skips that fetch).
# --no-materialize uses the files already in the checkout (CI installs its own); --no-sources
# regenerates only the premise index. With AIR2LEAN_CAS_DIR set, the translator build and the
# pristine compiler sources come from the shared cache (docs/build-cache.md).
#
# Checks (each one's own error names the regeneration command):
#   CI matrix, compatibility and pins     ci-matrix.py, ci-reuse.py check-workflow, compat.py,
#                                         build-modes.py, perf-budgets.py (validate, heartbeats check)
#   support and target matrices           support-matrix.py, target-matrix.py --strict
#   premise index and theorem list        premises.py, tutorials.py lint, theorem-inventory.py check --list, no-sorry.sh
#   one proof framework (only shrinks)    proof-framework.py (base: --base or CI's base branch)
#   fsym engine ledger                    engine-ledger.py (rows, view, ROADMAP.md row count; every "ledger #N"
#                                         citation names a row; a closed row is no workaround)
#   AIR and trust                         validate-air.py, fixture-exports.py check, regen.py
#                                         --check --only pins, trust-report.py,
#                                         float-semantics.py, mutation-map.py, model inclusion
#   review ledger (structure only)        release-record.py ledger --allow-unfetched
#   coverage inventories                  coverage.py l14 over the regenerated inventories
#   C front-end record                    tests/roadmap/c-frontend/check.sh --light
#   generated modules                     gen-integrity.py check, after the full build
#                                         (scripts/full-build.sh, which first checks the
#                                         precompiled fsym libraries; skipped by --no-translator)
#   generated loop invariants             gen-integrity.py invgen (the records' hashes), and
#                                         invgen.py check --offline after the full build
#                                         (likewise; with the network disabled)
#   unit tests                            unit-tests.py: every Python unit test that needs no Lean
#                                         build and no compiler (the gates' own tests among them);
#                                         review-checks.sh (the shell scripts' regressions)
#   documentation links                   doc-links.py (every Markdown link and anchor, and every
#                                         docs/ page or anchor that a script or data file names)
#
# Exit 0: every check passed; 1: a check failed (all are run; failures are listed at the end).
set -uo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo_root" || exit 2
export PYTHONDONTWRITEBYTECODE=1
translator=1 sources=1 materialize=1 heavy=fetch logs=
usage='usage: scripts/preflight.sh [--no-translator] [--no-sources] [--no-materialize] [--pr] [--logs DIR]'
while [ $# -gt 0 ]; do
  case "$1" in
    --no-translator) translator=0 ;;
    --no-sources) sources=0 ;;
    --no-materialize) materialize=0 ;;
    --pr) heavy=skip ;;
    --logs) [ -n "${2:-}" ] || { echo "$usage" >&2; exit 2; }; logs=$2; shift ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
  shift
done

failed=()
check() {
  local label=$1
  shift
  printf '== %s\n' "$label"
  if ! "$@"; then failed+=("$label"); fi
}

if [ "$materialize" = 1 ]; then
  if [ "$sources" = 1 ]; then
    check 'whole-tree generated files (materialize)' python3 -B scripts/generated.py materialize --heavy "$heavy"
  else
    check 'premise index (regenerate)' python3 -B scripts/generated.py regen --group premise-index
  fi
fi
check 'CI matrix derived from compatibility.json' python3 scripts/ci-matrix.py check
check 'CI parts declared and guarded for reuse' python3 scripts/ci-reuse.py check-workflow
# The normal full-build/certify and retranslation checks include case coverage. Keep the
# metadata-only path covered too. Transitional hooks: ledger #case-family-enrollment.
if [ "$translator" = 0 ]; then
  check 'complete namespaced golden cases' python3 -B scripts/gen-integrity.py case-coverage
fi
# Restricted CI steps have no history; the mandatory unrestricted generated producer checks
# the authenticated event baseline before restriction. Local callers default to origin/main;
# AIR2LEAN_CASE_BASE can pin another already fetched comparison commit.
if [ "${GITHUB_ACTIONS:-}" != true ]; then
  check 'case family enrollment history' python3 -B scripts/gen-integrity.py enrollment
fi
# Per-case theorem coverage of the Gen and Open streams with a pending list that only shrinks;
# deleted with the transition markers (ledger #case-family-enrollment).
check 'case theorem coverage and pending ratchet' python3 -B scripts/case-transition.py check
check 'generated loop invariant records' python3 -B scripts/gen-integrity.py invgen
check 'generated case instances' python3 -B scripts/gen-integrity.py instances
check 'release compatibility metadata' python3 scripts/compat.py check
check 'build-mode qualification records' python3 -B scripts/build-modes.py check
# Q07: the committed upgrade record of the default Zig version (docs/coverage.md#upgrade-qualification);
# its obligations, logs and plan digest. The --before/--after staleness check needs the whole-tree
# coverage inventories of the time the record was made, so the committed record is checked on its own.
check 'upgrade qualification record' python3 -B scripts/qualify-upgrade.py check qualification/0.17.1.json
check 'performance budgets' python3 scripts/perf-budgets.py validate
check 'proof heartbeat budgets' python3 -B scripts/perf-budgets.py heartbeats check
check 'requirement register documents' python3 scripts/register.py check
check 'support matrix' python3 scripts/support-matrix.py check
check 'declared target matrix' python3 scripts/target-matrix.py check --strict
check 'theorem premise index' python3 -B scripts/premises.py check
check 'tutorial layout and premise lists' python3 -B scripts/tutorials.py lint
# The recorded results are a whole-tree generated file (group theorem-inventory, built and fully
# checked by CI's `theorem-inventory` job and the main health run); a PR's tree is not the tree of
# the copy `materialize` fetches, so only the committed list is checked here.
check 'theorem list (scopes, claims, tables)' python3 -B scripts/theorem-inventory.py check --list
check 'sorry/admit/native_decide and kernel escape hatches' scripts/no-sorry.sh
check 'one proof framework: no new judgment, tactic or legacy-logic user' python3 -B scripts/proof-framework.py
check 'fsym engine ledger: rows, view, row count, citations' python3 -B scripts/engine-ledger.py check
check 'golden AIR export validation' python3 -B scripts/validate-air.py
# No compiler: a change to zig-patch/, a fixture's source or its manifest makes its committed
# export stale (regenerate: scripts/regen.sh --only exports,pins).
check 'fixture AIR export locks' python3 -B scripts/fixture-exports.py check
check 'try-pointers exporter and translation pins' python3 -B scripts/regen.py --check --only pins
check 'stage trust report' python3 -B scripts/trust-report.py check
check 'float-semantics labels' python3 scripts/float-semantics.py check
check 'mutation map' python3 -B scripts/mutation-map.py check
check 'model inclusion evidence' python3 -B tests/roadmap/model-inclusion/inclusion.py validate
check 'review ledger (structure)' python3 scripts/release-record.py ledger --allow-unfetched
check 'runtime tag fixtures (L14)' python3 scripts/coverage.py l14 coverage/0.14.1.json coverage/0.15.2.json coverage/0.16.0.json
check 'C front-end coverage record' tests/roadmap/c-frontend/check.sh --light
check 'runtime root reaches no proof-only module (mutate.sh builds it uncut)' python3 -B scripts/lean-deps.py --runtime-root check
# Every Python unit test that needs no Lean build and no compiler: found, not listed, so a new test
# file is gated here without an edit (scripts/unit-tests.py; `--list` names the ones outside).
check 'unit tests without a Lean build or a compiler' python3 -B scripts/unit-tests.py
check 'shell check regressions' scripts/review-checks.sh
check 'documentation links and anchors' python3 -B scripts/doc-links.py

if [ "$translator" = 1 ]; then
  # The full build (docs/ci.md#full-build): the translator and every Lean module, so that nothing
  # pushed was checked against stale oleans. Through Lake's shared artifact cache when
  # AIR2LEAN_CAS_DIR is set. Its phase logs go to --logs DIR/full-build (replaced on each run,
  # kept afterwards), else to a temporary directory removed at exit.
  if [ -n "$logs" ]; then
    rm -rf "$logs/full-build" && mkdir -p "$logs" && logs=$(cd "$logs" && pwd) || exit 2
  else
    logs=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-preflight.XXXXXX") || exit 2
    trap 'rm -rf "$logs"' EXIT
  fi
  check 'full build (scripts/full-build.sh)' scripts/full-build.sh --logs "$logs/full-build"
  # These checks can start Lake or many native translators. Sample capacity
  # after the full build and keep the same guard boundary as regeneration.
  guarded_check() {
    local name=$1 jobs rss=${AIR2LEAN_REGEN_RSS_MIB:-6144}
    shift
    jobs=${AIR2LEAN_JOBS:-$(python3 -B scripts/par.py --build-workers)} || return 1
    jobs=$(AIR2LEAN_MEM_MIB="$rss" python3 -B scripts/par.py --print-jobs --jobs "$jobs" --mem-mib 1024) || return 1
    python3 -B scripts/build-guard.py --lock-wait "${AIR2LEAN_LOCK_WAIT:-21600}" --timeout 7200 \
      --jobs "$jobs" --rss-mib "$rss" \
      --report "$logs/$name.json" --log "$logs/$name.log" -- "$@" || {
        tail -n 40 "$logs/$name.log" >&2
        return 1
      }
  }
  check 'proof-fixture package: module names and mutant verdicts' \
    guarded_check fixtures-lake python3 -B -m unittest discover -s tests/roadmap/fixtures-lake -p 'test_*.py'
  check 'generated modules are fresh translations' guarded_check gen python3 -B scripts/gen-integrity.py check
  check 'generated loop invariants are fresh, with the network disabled' \
    scripts/regen.sh --check --only invgen
fi

if [ "${#failed[@]}" -gt 0 ]; then
  printf '\npreflight: %d check(s) failed:\n' "${#failed[@]}" >&2
  printf '  %s\n' "${failed[@]}" >&2
  exit 1
fi
printf '\npreflight: all checks passed\n'
