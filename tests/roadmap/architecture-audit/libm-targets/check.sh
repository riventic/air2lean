#!/usr/bin/env bash
# One opaque libm for every target (docs/architecture-audit/2026-12-17-libm-one-function-all-targets.md):
# reproduce the kernel-checked counterexample. Prints `vulnerable` while the finding is open; a fix
# makes LibmTargets.lean fail to elaborate (the two targets' `@sin` are no longer one function).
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
if lake env lean "$here/LibmTargets.lean" >/dev/null 2>&1; then
  echo 'libm-one-function-all-targets: vulnerable -- LibmTargets.lean elaborates'
  [ "$require_fixed" = 1 ] && exit 1
else
  echo 'libm-one-function-all-targets: fixed -- LibmTargets.lean no longer elaborates'
fi
exit 0
