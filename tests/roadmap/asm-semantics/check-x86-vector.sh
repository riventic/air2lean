#!/usr/bin/env bash
# The vector instructions of the x86_64 model (ZigLean/Isa/X86.lean, `Instr.vec`) and their decoder
# against the CPU (A02). X86VectorProbe.lean compares the recorded lines of the native probe
# (expected_x86_64_vector.txt) with the model, and the lines must refute each designated mutant. On an
# x86_64 CPU with SHA and AVX the probe also runs, and must print the recorded lines.
#
#   check-x86-vector.sh [ZIG...]   the stock Zigs that compile the probe (default: each supported
#                                  version, `scripts/cas.py host-zig VERSION`).
#
# The probe is built with LLVM for x86_64-linux and runs directly on an x86_64 Linux host, elsewhere in
# a `linux/amd64` container. Needs `lake build Air2Lean.AsmIsaBlock`. Not part of any proof.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/asm-semantics
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi

"${lean_cmd[@]}" --run "$dir/X86VectorProbe.lean" check "$dir/expected_x86_64_vector.txt"
python3 -B scripts/mutation_kill_log.py --check "$dir/check-x86-vector.sh" "$dir/X86VectorProbe.lean" \
  sources-swapped rounds-key-high rounds-key-order msg1-next-word msg2-old-words add-whole align-bits \
  align-modulo

if [ "$(uname -s)-$(uname -m)" != Linux-x86_64 ] && ! docker info > /dev/null 2>&1; then
  echo "x86_64 native lines skipped (not an x86_64 Linux host, no Docker)"; exit 0
fi
zigs=("$@")
if [ ${#zigs[@]} = 0 ]; then
  for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
    zigs+=("$(python3 -B scripts/cas.py host-zig "$version")")
  done
fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-x86-vector.XXXXXX")
trap 'rm -rf "$work"' EXIT
for zig in "${zigs[@]}"; do
  version=$("$zig" version)
  "$zig" build-exe "$dir/probe_x86_64_vector.zig" -target x86_64-linux-musl -mcpu=x86_64_v3+sha \
    -OReleaseSafe -fllvm --cache-dir "$work/cache" -femit-bin="$work/probe-$version"
  status=0
  if [ "$(uname -s)-$(uname -m)" = Linux-x86_64 ]; then
    "$work/probe-$version" 2> "$work/$version.txt" || status=$?
  else
    docker run --rm --platform linux/amd64 -v "$work":/w:ro alpine:3 "/w/probe-$version" \
      2> "$work/$version.txt" || status=$?
  fi
  if [ "$status" = 3 ]; then
    cat "$work/$version.txt"; echo "x86_64 native lines skipped (the CPU cannot run them)"; exit 0
  fi
  [ "$status" = 0 ] || { cat "$work/$version.txt" >&2; exit 1; }
  diff "$dir/expected_x86_64_vector.txt" "$work/$version.txt"
  echo "x86_64-linux, Zig $version: the recorded lines"
done
