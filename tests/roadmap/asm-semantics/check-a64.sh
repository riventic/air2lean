#!/usr/bin/env bash
# The aarch64 instruction model (ZigLean/Isa/A64.lean) and its decoder (Air2Lean/AsmIsaA64.lean)
# against the CPU (A02 phase 4). Every instance of A64Probe.lean runs natively; the model must give
# the same register and flags on every input, and the native results must refute each designated
# mutant.
#
#   check-a64.sh [ZIG]   ZIG is a stock Zig 0.17.1 (default: `scripts/cas.py host-zig 0.17.1`).
#
# The probe is built for `-mcpu=generic`, so the assembler accepts only Armv8.0-A base instructions
# (the feature table's claim, Air2Lean/AsmFeatures.lean). Rows: aarch64-macos on an aarch64 Mac, and
# aarch64-linux in a `linux/arm64` container (on an aarch64 Linux host: directly). On another host
# only the decoder tests run. Needs `lake build Air2Lean.AsmIsaA64`. Not part of any proof.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/asm-semantics
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi

# The decoder's rejections, and the kernel-checked rows of the recorded probe.
"${lean_cmd[@]}" "$dir/A64Decode.lean"
echo "aarch64 decoder tests pass"

case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    targets=aarch64-macos
    if docker info > /dev/null 2>&1; then targets+=" aarch64-linux-musl"
    else echo "aarch64-linux row skipped (no Docker)"; fi ;;
  Linux-aarch64) targets="aarch64-linux-musl" ;;
  *) echo "aarch64 native rows skipped (not an aarch64 host)"; exit 0 ;;
esac
zig=${1:-$(python3 -B scripts/cas.py host-zig 0.17.1)}
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-a64.XXXXXX")
trap 'rm -rf "$work"' EXIT
"${lean_cmd[@]}" --run "$dir/A64Probe.lean" emit > "$work/probe.zig"
for target in $targets; do
  "$zig" build-exe "$work/probe.zig" -target "$target" -mcpu=generic -OReleaseSafe \
    --cache-dir "$work/cache" -femit-bin="$work/probe-$target"
  if [ "$target" = aarch64-linux-musl ] && [ "$(uname -s)" = Darwin ]; then
    docker run --rm --platform linux/arm64 -v "$work":/w:ro alpine:3 "/w/probe-$target" 2> "$work/$target.txt"
  else
    "$work/probe-$target" 2> "$work/$target.txt"
  fi
  echo "$target:"
  "${lean_cmd[@]}" --run "$dir/A64Probe.lean" check "$work/$target.txt"
done
python3 -B scripts/mutation_kill_log.py --check "$dir/check-a64.sh" "$dir/A64Decode.lean" \
  flags-undeclared-unchecked flags-undefined-unchecked reserved-unchecked bare-narrow-unchecked \
  stack-pointer-unchecked
python3 -B scripts/mutation_kill_log.py --check "$dir/check-a64.sh" "$dir/A64Probe.lean" \
  sub-borrow w-upper-kept sxtw-unsigned condition-inverted rev32-whole logic-flags-kept \
  shift-not-reduced div-zero-ones
