#!/usr/bin/env bash
# LLVM constant folding of float helper calls (docs/architecture-audit/2026-12-08-libm-fold.md):
# reproduce the kernel-checked counterexamples. Each case prints `vulnerable` while the finding is
# open; a fix makes its file fail to elaborate (the model no longer excludes the native result).
#
#   tests/roadmap/architecture-audit/libm-fold/check.sh [--require-fixed]
#
# The native side: tests/roadmap/transcendental-probe/{libm_fold,fma_fold}.zig (their headers).
# Needs a built ZigLean; run it through scripts/build-guard.py.
set -uo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo_root=$(cd -- "$here/../../../.." && pwd)
cd "$repo_root"
require_fixed=0
[ "${1:-}" = --require-fixed ] && require_fixed=1
open=0
# A file that fails because ZigLean does not load is not a fix.
echo 'import ZigLean' | lake env lean --stdin >/dev/null 2>&1 ||
  { echo 'libm-fold: ZigLean does not elaborate; build it first' >&2; exit 2; }
for entry in libm-congruence:LibmFold.lean compiler-rt-fma:FmaFold.lean; do
  name=${entry%%:*} file=${entry#*:}
  if lake env lean "$here/$file" >/dev/null 2>&1; then
    echo "$name: vulnerable -- $file elaborates"
    open=1
  else
    echo "$name: fixed -- $file no longer elaborates"
  fi
done
[ "$require_fixed" = 1 ] && [ "$open" = 1 ] && exit 1
exit 0
