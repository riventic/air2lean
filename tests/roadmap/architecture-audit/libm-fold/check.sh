#!/usr/bin/env bash
# LLVM constant folding of float helper calls (docs/architecture-audit/2026-12-08-libm-fold.md), one
# line per counterexample:
#
#   libm-congruence   LibmFold.lean: a transcendental function (counterexample 1)
#   compiler-rt-fma   FmaFold.lean: a compiler_rt helper and an `f16` `@mulAdd` (2 and 3)
#
# Each file is a regression: `fixed` while it elaborates. If it does not, the finding is open again
# or the check is broken: `vulnerable`, with Lean's output.
#
#   tests/roadmap/architecture-audit/libm-fold/check.sh [--require-fixed [NAME...]]
#
# With --require-fixed, exit 1 if a named case (default: every case) is vulnerable. The native side:
# tests/roadmap/transcendental-probe/{libm_fold,fma_fold}.zig (their headers). Needs a built ZigLean
# and ZigLean.Float.RoutesLemmas; run it through scripts/build-guard.py.
set -uo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo_root=$(cd -- "$here/../../../.." && pwd)
cd "$repo_root"
required=()
if [ "$#" -gt 0 ]; then
  [ "$1" = --require-fixed ] || { echo "usage: $0 [--require-fixed [NAME...]]" >&2; exit 2; }
  shift
  required=("${@:-libm-congruence compiler-rt-fma}")
  for name in ${required[*]}; do
    case "$name" in
      libm-congruence|compiler-rt-fma) ;;
      *) echo "libm-fold: unknown case $name" >&2; exit 2 ;;
    esac
  done
fi
if ! echo 'import ZigLean' | lake env lean --stdin >&2; then
  echo 'libm-fold: ZigLean does not load; build it' >&2
  exit 2
fi
status=0
regression() {  # NAME FILE WHY
  local out
  if out=$(lake env lean "$here/$2" 2>&1); then
    echo "$1: fixed -- $2 elaborates ($3)"
  else
    printf '%s\n' "$out" >&2
    echo "$1: vulnerable -- $2 does not elaborate"
    case " ${required[*]:-} " in *" $1 "*) status=1 ;; esac
  fi
}
regression libm-congruence LibmFold.lean 'the native result is a run of the model'
regression compiler-rt-fma FmaFold.lean 'the model has a value only where every route gives it'
exit "$status"
