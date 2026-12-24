#!/usr/bin/env bash
# LLVM constant folding of float helper calls (docs/architecture-audit/2026-12-08-libm-fold.md), one
# line per counterexample:
#
#   libm-congruence   LibmFold.lean, a regression: the native result is a run of the model. `fixed`
#                     while the file elaborates; if it does not, the check is broken (exit 2).
#   compiler-rt-fma   FmaFold.lean, open: the model excludes the native result. `vulnerable` while the
#                     file elaborates; a fix makes it fail to elaborate.
#
#   tests/roadmap/architecture-audit/libm-fold/check.sh [--require-fixed [NAME...]]
#
# With --require-fixed, exit 1 if a named case (default: every case) is vulnerable. The native side:
# tests/roadmap/transcendental-probe/{libm_fold,fma_fold}.zig (their headers). Needs a built ZigLean;
# run it through scripts/build-guard.py.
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
if ! out=$(lake env lean "$here/LibmFold.lean" 2>&1); then
  printf '%s\n' "$out" >&2
  echo 'libm-fold: LibmFold.lean does not elaborate; build ZigLean, or the regression is broken' >&2
  exit 2
fi
echo 'libm-congruence: fixed -- LibmFold.lean elaborates (the native result is a run of the model)'
# ZigLean loads here, so a failure below is a change of the model.
if lake env lean "$here/FmaFold.lean" >/dev/null 2>&1; then
  echo 'compiler-rt-fma: vulnerable -- FmaFold.lean elaborates'
  case " ${required[*]:-} " in *' compiler-rt-fma '*) exit 1 ;; esac
else
  echo 'compiler-rt-fma: fixed -- FmaFold.lean no longer elaborates'
fi
exit 0
