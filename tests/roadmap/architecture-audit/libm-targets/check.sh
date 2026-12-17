#!/usr/bin/env bash
# One opaque libm for every target (docs/architecture-audit/2026-12-17-libm-one-function-all-targets.md):
# the two-build regression. LibmTargets.lean holds the x86_64-linux and aarch64-macos translations
# of `f64_sin` as the translator writes them (each with its profile's `libmImpl`) and the theorem
# that both compute the same `@sin`. Prints `fixed` when that theorem is the file's one error,
# `vulnerable` when the file elaborates; any other error is a broken check (exit 2), not a fix.
#
#   tests/roadmap/architecture-audit/libm-targets/check.sh [--require-fixed]
#
# The native side: tests/roadmap/wasm-correspondence/records/0.17.1/{x86_64-linux,aarch64-macos}.json
# (`f64_sin`). Needs a built ZigLean; run it through scripts/build-guard.py.
set -uo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo_root=$(cd -- "$here/../../../.." && pwd)
cd "$repo_root"
require_fixed=0
[ "${1:-}" = --require-fixed ] && require_fixed=1
# A file that fails because ZigLean does not load is not a fix.
echo 'import ZigLean' | lake env lean --stdin >/dev/null 2>&1 ||
  { echo 'libm-targets: ZigLean does not elaborate; build it first' >&2; exit 2; }
file="$here/LibmTargets.lean"
if out=$(lake env lean "$file" 2>&1); then
  echo 'libm-one-function-all-targets: vulnerable -- f64_sin_same elaborates'
  [ "$require_fixed" = 1 ] && exit 1
  exit 0
fi
# The theorem runs to the end of the file; every error must lie in it, and there must be one.
first=$(grep -n '^theorem f64_sin_same' "$file" | cut -d: -f1)
errors=$(printf '%s\n' "$out" | grep -E ':[0-9]+:[0-9]+: error' || true)
count=$(printf '%s' "$errors" | grep -c . || true)
outside=$(printf '%s\n' "$errors" | grep . | awk -F: -v first="$first" '$2 < first' | wc -l)
if [ -z "$first" ] || [ "$count" != 1 ] || [ "$outside" != 0 ]; then
  printf '%s\n' "$out" >&2
  echo 'libm-targets: LibmTargets.lean fails outside f64_sin_same; the check is broken' >&2
  exit 2
fi
echo 'libm-one-function-all-targets: fixed -- f64_sin_same no longer elaborates'
exit 0
