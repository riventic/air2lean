#!/usr/bin/env bash
# M05 address reuse: kernel theorems (no sorry) and executable model regressions.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo"
python3 -B scripts/lean-deps.py --build tests/roadmap/address-reuse
lake build ZigLean.Mem.Reuse ZigLean.Sep.Fsym.AutoAll ZigLean.Sep.Core.Strength
kernel=$(lake env lean tests/roadmap/address-reuse/Kernel.lean)
printf '%s\n' "$kernel"
if grep -q sorryAx <<<"$kernel"; then
  echo "address reuse: a theorem depends on sorryAx" >&2
  exit 1
fi
# The strength log of the migrated statement (tests/roadmap/strength-log).
lake env lean tests/roadmap/strength-log/AddressReuse.lean
lake env lean --run tests/roadmap/address-reuse/Check.lean
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/address-reuse/check.sh tests/roadmap/address-reuse/Check.lean \
  provenance-mode-ignored reuse-policy-ignored
# The exact outcome sets of the clients with a step on shared state, over every schedule, and
# without the stop before that step (docs/architecture-audit/2026-12-24-shared-state-scheduling-points.md).
lake env lean --run tests/roadmap/address-reuse/Schedules.lean
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/address-reuse/check.sh tests/roadmap/address-reuse/Schedules.lean \
  alloc-no-stop free-no-stop malloc-no-stop c-free-no-stop mmap-no-stop munmap-no-stop mremap-no-stop \
  malloc-size-no-stop device-no-stop pthread-kill-no-stop
