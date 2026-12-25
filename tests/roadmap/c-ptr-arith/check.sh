#!/usr/bin/env bash
# X01: signed item offsets of C pointers (`[*c]T`, docs/null-pointers.md §Item offsets). Needs a
# built translator and `lake build ZigLean`; runs no compiler.
# * signed.zig: load, store, `ptr_add`/`ptr_sub`, runtime and constant indices of either sign, for
#   1- to 16-byte items, on every Zig version for x86_64-linux and wasm32-wasi (air/). Eval.lean
#   gives expected.txt (the native rows) for each export and checks that every index that leaves the
#   array is `.illegal`, also where the wrapped byte offset is in the array.
# * cursor.c: translate-c's Zig (cursor.zig: `zig translate-c -target x86_64-linux-musl cursor.c` of
#   stock Zig 0.17.1) gives C's results (CPtrArith/Eval.lean, expected-cursor.txt); its functions are
#   specified and proved by `fsym` (CPtrArith/Proofs.lean, the library CPtrArith).
# * the mutant `c-ptr-index-unsigned`: the translation with the unsigned index of a `[*]T`; rejected.
# `--native` runs signed_native.zig and cursor_native.zig (with cursor.c compiled by `zig cc`) with a
# stock Zig 0.17.1 (AIR2LEAN_ZIG_NATIVE) on x86_64-linux, and signed_native.zig on wasm32-wasi
# under Node. `--native-signed` runs only signed_native.zig on wasm32-wasi (any Zig version, any host).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/c-ptr-arith
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-c-ptr-arith.XXXXXX")
trap 'rm -rf "$work"' EXIT
case ${1:-} in
--native | --native-signed)
  : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig}"
  zig=$AIR2LEAN_ZIG_NATIVE
  flags=(-OReleaseSafe --cache-dir "$work/cache" --global-cache-dir "$work/cache")
  "$zig" build-exe "${flags[@]}" -target wasm32-wasi "$here/signed_native.zig" -femit-bin="$work/signed.wasm"
  node --no-warnings tests/roadmap/pointer-width/run-wasi.mjs "$work/signed.wasm" 2> "$work/signed-wasm.txt"
  diff "$here/expected.txt" "$work/signed-wasm.txt"
  if [ "$1" = --native ]; then
    source scripts/rosetta.sh
    linux=(-target x86_64-linux-musl -mcpu=baseline)
    "$zig" build-exe "${flags[@]}" "${linux[@]}" "$here/signed_native.zig" \
      -femit-bin="$work/signed" ${AIR2LEAN_ROSETTA_LINK_FLAGS:-}
    "$work/signed" 2> "$work/signed.txt"
    diff "$here/expected.txt" "$work/signed.txt"
    # C's functions under names of their own: the translated Zig exports the same symbols.
    "$zig" cc "${linux[@]}" -O2 -fsanitize=undefined -fsanitize-trap=undefined -Dentry=entry_c \
      -Dspan=span_c -Ditem_at=item_at_c -Dswap_prev=swap_prev_c -c "$here/cursor.c" -o "$work/cursor.o"
    "$zig" build-exe "${flags[@]}" "${linux[@]}" "$here/cursor_native.zig" "$work/cursor.o" \
      -femit-bin="$work/cursor" ${AIR2LEAN_ROSETTA_LINK_FLAGS:-}
    "$work/cursor" 2> "$work/cursor.txt"
    diff "$here/expected-cursor.txt" "$work/cursor.txt"
  fi
  echo "c-ptr-arith native: ok"
  exit 0
  ;;
'') ;;
*) echo "usage: check.sh [--native | --native-signed]" >&2; exit 2 ;;
esac
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
python3 -B scripts/lean-deps.py --build tests/roadmap/c-ptr-arith
python3 -B scripts/fixture-exports.py check c-ptr-arith
# The retained translation is the fresh one, byte for byte; the library holds its proofs.
"$translator" "$here/air/0.17.1/cursor" -o "$work/Gen.lean" --allocator-model translated \
  --namespace CPtrArith --prefix cursor.
cmp "$work/Gen.lean" "$here/CPtrArith/Gen.lean"
python3 -B scripts/fixtures.py build CPtrArith
# (by module: Eval.lean, for a translation that this script makes, is no module of the library)
python3 -B scripts/fixtures.py audit CPtrArith.Gen CPtrArith.Eval CPtrArith.Proofs
python3 -B scripts/fixtures.py run "$work" CPtrArith.Eval:CPtrArith.Eval.entry
diff "$here/expected-cursor.txt" "$work/CPtrArith.Eval.entry.txt"
export LEAN_PATH="$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
# Each export's translation is the module Signed.Gen of a workspace of its own, which Lake builds
# (scripts/fixtures.py workspace: elaborated again only when its trace changed); Eval.lean, with that
# workspace's Signed.Gen as the only one on the path, prints the rows on every run.
for air in "$here"/air/*/signed/*; do
  dir=$work/${air//\//-}
  name=${air#"$here"/air/}
  name=c-ptr-arith-${name//[.\/]/_}
  mkdir -p "$dir/Signed"
  "$translator" "$air" -o "$dir/Signed/Gen.lean" --namespace Signed --prefix signed.
  python3 -B scripts/fixtures.py workspace "$name" --src "$dir"
  cp "$here/Eval.lean" "$dir/Eval.lean"
  cp "$here/expected.txt" "$dir/expected.txt"
  case $air in */0.14.1/signed/wasm32-wasi)
    # Zig 0.14.1 aligns `u128` to 8 bytes on wasm32, which the model rejects: no 128-bit roots.
    grep -v 128 "$here/Eval.lean" > "$dir/Eval.lean"
    grep -v 128 "$here/expected.txt" > "$dir/expected.txt"
    ;;
  esac
  # (Lean prints its errors to stdout)
  LEAN_PATH="$repo_root/tests/roadmap/.lake/workspaces/$name/.lake/build/lib/lean:$LEAN_PATH" \
    "${lean_cmd[@]}" --run "$dir/Eval.lean" > "$dir/out.txt" || { cat "$dir/out.txt" >&2; exit 1; }
  diff "$dir/expected.txt" "$dir/out.txt"
  echo "c-ptr-arith: $air ok"
done
# eval_signed DIR: elaborates DIR/Signed/Gen.lean, on every run, and prints the rows of DIR/Eval.lean
# over it, the only Signed.Gen on the path.
eval_signed() {
  LEAN_PATH="$1:$LEAN_PATH" "${lean_cmd[@]}" -R "$1" -o "$1/Signed/Gen.olean" "$1/Signed/Gen.lean" &&
    LEAN_PATH="$1:$LEAN_PATH" "${lean_cmd[@]}" --run "$1/Eval.lean"
}
# The mutant: every signed index read as unsigned.
dir=$work/mutant
mkdir -p "$dir/Signed"
cp "$here/Eval.lean" "$dir/Eval.lean"
sed -e 's/\.elemSigned /.elemOf /g' -e 's/\.elemSubSigned /.elemSubOf /g' \
  "$work/${here//\//-}-air-0.17.1-signed-x86_64-linux/Signed/Gen.lean" > "$dir/Signed/Gen.lean"
eval_signed "$dir" > "$dir/out.txt"
if diff "$here/expected.txt" "$dir/out.txt" > /dev/null; then
  echo "c-ptr-arith: the mutant c-ptr-index-unsigned passes" >&2
  exit 1
fi
grep -q '^read32: .*illegal' "$dir/out.txt"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/check.sh" 'c-ptr-index-unsigned'
echo "c-ptr-arith: ok"
