#!/usr/bin/env bash
# The x86_64 instruction model (ZigLean/Isa/X86.lean) against the CPU (A02): X86Probe.lean's probe,
# every form of the model on 324 inputs, must give the model's registers, memory and #DE, and the
# native results must refute each designated mutant.
#
#   check-x86.sh [ZIG]   ZIG is a stock Zig 0.17.1 (default: `scripts/cas.py host-zig 0.17.1`).
#
# On an x86_64 Linux host the probe runs directly, elsewhere in a `linux/amd64` container (Rosetta on
# an aarch64 Mac, docs/rosetta.md). Needs `lake build Air2Lean.AsmBackends`. Not part of any proof.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/asm-semantics
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
zig=${1:-$(python3 -B scripts/cas.py host-zig 0.17.1)}
# The container of an aarch64 Mac may run the probe under Rosetta.
if [ "$(uname -s)" = Darwin ]; then export AIR2LEAN_ROSETTA=1; fi
# shellcheck source=scripts/rosetta.sh
. scripts/rosetta.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-x86.XXXXXX")
trap 'rm -rf "$work"' EXIT
"${lean_cmd[@]}" --run "$dir/X86Probe.lean" emit > "$work/probe.zig"
# shellcheck disable=SC2086
"$zig" build-exe "$work/probe.zig" -target x86_64-linux-musl -mcpu=baseline -OReleaseSafe -fllvm \
  --cache-dir "$work/cache" -femit-bin="$work/probe" ${AIR2LEAN_ROSETTA_LINK_FLAGS:-}
if [ "$(uname -s)-$(uname -m)" = Linux-x86_64 ]; then
  "$work/probe" 2> "$work/rows.txt"
else
  docker run --rm --platform linux/amd64 -v "$work":/w:ro alpine:3 /w/probe 2> "$work/rows.txt"
fi
"${lean_cmd[@]}" --run "$dir/X86Probe.lean" check "$work/rows.txt"
python3 -B scripts/mutation_kill_log.py --check "$dir/check-x86.sh" "$dir/X86Probe.lean" \
  dword-upper-kept word-zero-extended dword-memory-extended sub-operands-swapped \
  immediate-zero-extended lzcnt-is-bsr tzcnt-zero-source div-results-swapped div-overflow-unchecked \
  div-byte-dividend
