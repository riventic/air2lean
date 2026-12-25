#!/usr/bin/env bash
# Nested constant pointer bases (L06): retained translation, generated-client proofs and CLI
# rejections. Needs a built translator and `lake build ZigLean ZigLean.Mem.ConstPtr`; runs no
# compiler. The rows of slice_fields.zig in the model are the native ones at both pointer widths
# (expected-slices-*.txt), and slice_mutants.py's wrong offsets are found. `--native` instead runs
# the source fixture with a stock stage2_x86_64 Zig on x86_64 Linux (AIR2LEAN_ZIG_NATIVE),
# llvm_correspondence.zig on LLVM and stage2_x86_64, and `--native-slices` slice_fields.zig under
# Node's WASI (wasm32) and on the host (64 bits), on any host.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/const-bases
if [ "${1:-}" = --native ]; then
  : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig}"
  "$AIR2LEAN_ZIG_NATIVE" test "$here/const_bases.zig" -OReleaseSafe -fno-llvm -fno-lld \
    -target x86_64-linux-musl -mcpu=baseline
  # LLVM correspondence: the misplaced base differs from its run-time projection exactly on LLVM.
  for backend in -fllvm -fno-llvm; do
    "$AIR2LEAN_ZIG_NATIVE" test "$here/llvm_correspondence.zig" -OReleaseSafe "$backend" \
      -target x86_64-linux-musl -mcpu=baseline
  done
fi
if [ "${1:-}" = --native ] || [ "${1:-}" = --native-slices ]; then
  : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig}"
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-const-bases.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  # Named, not `native`: Zig 0.14.1 does not link against a newer macOS SDK.
  case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) host=aarch64-macos ;;
    Linux-*) host="$(uname -m)-linux-musl" ;;
    *) echo "const-bases: no host target for $(uname -sm)" >&2; exit 1 ;;
  esac
  for mode in Debug ReleaseSafe ReleaseFast; do
    for target in wasm32-wasi "$host"; do
      "$AIR2LEAN_ZIG_NATIVE" build-exe "-O$mode" -target "$target" -femit-bin="$work/slices" \
        --dep roots "-Mroot=$here/slice_native.zig" "-Mroots=$here/slice_fields.zig"
      bits=64 run=()
      case $target in
        wasm32-*) bits=32 run=(node --no-warnings tests/roadmap/pointer-width/run-wasi.mjs) ;;
      esac
      ${run[@]+"${run[@]}"} "$work/slices" 2> "$work/rows.txt"
      diff "$here/expected-slices-$bits.txt" "$work/rows.txt"
    done
  done
  echo "const-bases native slices: Zig $("$AIR2LEAN_ZIG_NATIVE" version) ok"
  exit 0
fi
python3 -B scripts/lean-deps.py --build tests/roadmap/const-bases
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-const-bases.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/ConstBases"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
# The retained translation is the fresh one, byte for byte.
"$translator" "$here/air/0.16.0" -o "$work/ConstBases/Gen.lean" \
  --namespace ConstBases --prefix const_bases. --allow-unqualified-build-mode
cmp "$work/ConstBases/Gen.lean" "$here/ConstBases/Gen.lean"
"${lean_cmd[@]}" -R "$work" -o "$work/ConstBases/Gen.olean" "$work/ConstBases/Gen.lean"
"${lean_cmd[@]}" -R "$here" "$here/ConstBases/Proofs.lean"
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
# The slice fields in the model, for every version at both pointer widths, and the wrong offsets.
for air in "$here"/air-slices/*/*; do
  case $air in */wasm32-*) bits=32 ;; *) bits=64 ;; esac
  dir="$work/slices-$(basename "$(dirname "$air")")-$bits"
  python3 -B "$here/slice_mutants.py" rows "$translator" "$air" "$dir"
  diff "$here/expected-slices-$bits.txt" "$dir/rows.txt"
done
python3 -B "$here/slice_mutants.py" mutants "$translator" "$work"
