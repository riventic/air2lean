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
# A worker that frees through a function without a sync op of its own (release.zig): the retained
# translation is the fresh one, and its exact outcome sets over every schedule, with the freeing
# function as translated and in one step.
here=tests/roadmap/address-reuse
translator=${AIR2LEAN_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-address-reuse.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check address-reuse
"$translator" "$here/air/0.17.1" -o "$work/Release.lean" --namespace AddressReuse.Release \
  --prefix release. --allocator-model translated
cmp "$work/Release.lean" "$here/AddressReuse/Release.lean"
# Two threads that share the host's state through registry models (host.zig): the same.
"$translator" "$here/air-host/0.17.1" -o "$work/Host.lean" --namespace AddressReuse.Host \
  --prefix host. --model-registry "$here/registry-host.json"
cmp "$work/Host.lean" "$here/AddressReuse/Host.lean"
python3 -B scripts/fixtures.py build AddressReuse
python3 -B scripts/fixtures.py run "$work/lines" AddressReuse.Outcomes:AddressReuse.Outcomes.run \
  AddressReuse.HostOutcomes:AddressReuse.HostOutcomes.run
cat "$work/lines"/AddressReuse.*.run.txt
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/AddressReuse/Outcomes.lean" \
  release-in-one-step
# The mutant model-call-no-stop: the same translation without the stop before a model's call. Each
# client of host.zig loses a result.
mutant="$work/model-call-no-stop"
mkdir -p "$mutant/AddressReuse"
cp "$here/AddressReuse/HostModel.lean" "$here/AddressReuse/HostOutcomes.lean" "$mutant/AddressReuse"
sed 's/Zig\.callSharedC (air2lean_model_/Zig.callMC (air2lean_model_/g' \
  "$here/AddressReuse/Host.lean" > "$mutant/AddressReuse/Host.lean"
if cmp -s "$mutant/AddressReuse/Host.lean" "$here/AddressReuse/Host.lean"; then
  echo 'address reuse: model-call-no-stop changes nothing' >&2; exit 1
fi
python3 -B scripts/fixtures.py workspace address-reuse-model-call-no-stop --src "$mutant"
python3 -B scripts/fixtures.py run --workspace address-reuse-model-call-no-stop "$work/lines" \
  AddressReuse.HostOutcomes:AddressReuse.HostOutcomes.runNoStop
cat "$work/lines/AddressReuse.HostOutcomes.runNoStop.txt"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/AddressReuse/HostOutcomes.lean" \
  model-call-no-stop
