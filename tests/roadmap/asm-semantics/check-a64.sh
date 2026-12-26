#!/usr/bin/env bash
# The aarch64 instruction model (ZigLean/Isa/A64.lean) and its decoder (Air2Lean/AsmIsaA64.lean)
# against the CPU (A02 phase 4). Every instance of A64Probe.lean runs natively; the model must give
# the same register and flags on every input, and the native results must refute each designated
# mutant.
#
#   check-a64.sh [ZIG...]   the stock Zigs that compile the probe (default: each supported version,
#                           `scripts/cas.py host-zig VERSION`).
#
# The probes are built with LLVM, one for each CPU feature (A64Probe.lean `groups`): for
# `-mcpu=generic` the assembler accepts only Armv8.0-A base instructions, for `generic+crc` also the
# CRC32 instructions, which it must refuse for `generic` (the feature table's claims,
# Air2Lean/AsmFeatures.lean). Each is built in both operand styles (A64Probe.lean `Operands`): the
# evidence of the aarch64 row of `asmBackendTable` (Air2Lean/AsmBackends.lean). Rows: aarch64-macos on
# an aarch64 Mac, and aarch64-linux in a `linux/arm64` container (on an aarch64 Linux host: directly).
# On another host only the decoder tests run. Needs `lake build Air2Lean.AsmBackends`. Not part of any
# proof.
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
zigs=("$@")
if [ ${#zigs[@]} = 0 ]; then
  for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
    zigs+=("$(python3 -B scripts/cas.py host-zig "$version")")
  done
fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-a64.XXXXXX")
trap 'rm -rf "$work"' EXIT
build() {  # build PROBE TARGET CPU OUT [FLAG...]
  "$zig" build-exe "$work/$1.zig" -target "$2" -mcpu="$3" -OReleaseSafe -fllvm \
    --cache-dir "$work/cache" -femit-bin="$4" "${@:5}"
}
run() {  # run TARGET BINARY FILE: the output is appended to FILE
  if [ "$1" = aarch64-linux-musl ] && [ "$(uname -s)" = Darwin ]; then
    docker run --rm --platform linux/arm64 -v "$work":/w:ro alpine:3 "/w/$2" 2>> "$work/$3"
  else
    "$work/$2" 2>> "$work/$3"
  fi
}
"${lean_cmd[@]}" --run "$dir/A64Probe.lean" env-emit > "$work/env.zig"
for target in $targets; do
  checked=
  os=$(echo "$target" | cut -d- -f2)
  for zig in "${zigs[@]}"; do
    version=$("$zig" version)
    first=1
    build env "$target" generic "$work/env-$target" -lc
    : > "$work/env.txt"
    run "$target" "env-$target" env.txt
    "${lean_cmd[@]}" --run "$dir/A64Probe.lean" env-check "$os" "$work/env.txt"
    for operands in pinned mixed; do
      probe=probe-$version-$operands
      : > "$work/$probe.txt"
      for group in base crc; do
        cpu=generic
        if [ "$group" != base ]; then cpu+=+$group; fi
        [ -f "$work/$probe-$group.zig" ] ||
          "${lean_cmd[@]}" --run "$dir/A64Probe.lean" emit "$version" "$operands" "$group" > "$work/$probe-$group.zig"
        exe=$probe-$group-$target
        build "$probe-$group" "$target" "$cpu" "$work/$exe"
        run "$target" "$exe" "$probe.txt"
      done
      # One output is checked against the model, every other must be the same.
      if [ -z "$checked" ]; then
        "${lean_cmd[@]}" --run "$dir/A64Probe.lean" check "$work/$probe.txt"
        checked=$work/$target.txt
        mv "$work/$probe.txt" "$checked"
      else
        cmp "$checked" "$work/$probe.txt"
      fi
      echo "$target, Zig $version, $operands operands: the model's results"
      if [ -n "$first" ]; then
        if build "$probe-crc" "$target" generic "$work/refused" 2> "$work/refused.txt"; then
          echo "$target, Zig $version: the assembler accepts crc32 for a CPU without crc" >&2; exit 1
        fi
        grep -q 'instruction requires: crc' "$work/refused.txt" || { cat "$work/refused.txt" >&2; exit 1; }
        first=
      fi
    done
  done
done
python3 -B scripts/mutation_kill_log.py --check "$dir/check-a64.sh" "$dir/A64Decode.lean" \
  flags-undeclared-unchecked flags-undefined-unchecked reserved-unchecked bare-narrow-unchecked \
  stack-pointer-unchecked semicolon-unchecked architecture-unchecked field-source-unchecked \
  insert-old-unchecked conditional-flags-unchecked checksum-data-size-unchecked \
  env-system-unchecked env-register-unchecked env-mixed-unchecked env-output-unchecked
python3 -B scripts/mutation_kill_log.py --check "$dir/check-a64.sh" "$dir/A64Probe.lean" \
  sub-borrow w-upper-kept sxtw-unsigned condition-inverted rev32-whole logic-flags-kept \
  shift-not-reduced div-zero-ones sbfm-unsigned bfm-clears extr-swapped ccmp-flags-kept \
  ccmp-unconditional smull-unsigned smulh-unsigned crc-polynomial-swapped crc-unreflected crc-inverted \
  crc-data-wide
