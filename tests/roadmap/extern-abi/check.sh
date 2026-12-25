#!/usr/bin/env bash
# X01: the C-ABI conversion at a bound extern call (docs/c-frontend.md §C-ABI conversion). Needs a
# built translator and `lake build ZigLean`; runs no compiler. The library ExternAbi holds the
# retained translations of translate-c's Zig (`zig translate-c -target x86_64-linux-musl -lc` of
# stock Zig 0.17.1, its host paths written `$ZIG_LIB_DIR/`) with Zig 0.17.1's libc, whose weak
# definitions the declarations bind to (EXT-07):
# * abi.c, pointers (ExternAbi.Gen): it evaluates to expected.txt and to `.illegal` for each value
#   the definition's type does not admit (ExternAbi/Eval.lean).
# * order.c, comparators (ExternAbi.Order): `qsort`, `qsort_r` and `bsearch` evaluate to
#   expected-order.txt, a null comparator to `.illegal` (ExternAbi/OrderEval.lean); qsort's call of
#   the program's comparator is proved by `fsym` (ExternAbi/OrderProofs.lean).
# fnptr.zig (air-fnptr): function pointers of every converted kind, on every Zig version for
# x86_64-linux, aarch64-macos and wasm32-wasi (Fnptr/Eval.lean; Fnptr/Text.lean for the versions
# that export sentinel values; expected-fnptr.txt).
# mutations.py: translations with one conversion dropped or one call misdirected; each is rejected.
# test_cli.py checks the conversions and the pairs left rejected (air-reject: rejected.c;
# air-fnptr-reject: fnptr_reject.zig; air-fnptr-names: fnptr_names.zig). exports.lock.json pins the AIR (scripts/fixture-exports.py).
# `--native` runs native.zig, order_native.zig and fnptr_native.zig with a stock Zig 0.17.1
# (AIR2LEAN_ZIG_NATIVE) on x86_64-linux, `--native-fnptr` only fnptr_native.zig (any Zig version) on
# an aarch64-macos host and on wasm32-wasi under Node.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/extern-abi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-extern-abi.XXXXXX")
trap 'rm -rf "$work"' EXIT
case ${1:-} in
--native | --native-fnptr)
  : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig}"
  zig=$AIR2LEAN_ZIG_NATIVE
  flags=(-OReleaseSafe --cache-dir "$work/cache" --global-cache-dir "$work/cache")
  if [ "$1" = --native ]; then
    source scripts/rosetta.sh
    # (native.zig's and order_native.zig's libc is Zig's, as in the exports)
    while read -r source expected; do
      "$zig" build-exe "${flags[@]}" -target x86_64-linux-musl -mcpu=baseline -lc "$here/$source.zig" \
        -femit-bin="$work/$source" ${AIR2LEAN_ROSETTA_LINK_FLAGS:-}
      "$work/$source" 2> "$work/$source.txt"
      diff "$here/$expected" "$work/$source.txt"
    done <<< $'native expected.txt\norder_native expected-order.txt\nfnptr_native expected-fnptr.txt'
  else
    "$zig" build-exe "${flags[@]}" -target aarch64-macos "$here/fnptr_native.zig" -femit-bin="$work/host"
    "$work/host" 2> "$work/host.txt"
    diff "$here/expected-fnptr.txt" "$work/host.txt"
    "$zig" build-exe "${flags[@]}" -target wasm32-wasi "$here/fnptr_native.zig" -femit-bin="$work/fnptr.wasm"
    node --no-warnings tests/roadmap/pointer-width/run-wasi.mjs "$work/fnptr.wasm" 2> "$work/wasm.txt"
    diff "$here/expected-fnptr.txt" "$work/wasm.txt"
  fi
  echo "extern-abi native: ok"
  exit 0
  ;;
'') ;;
*) echo "usage: check.sh [--native | --native-fnptr]" >&2; exit 2 ;;
esac
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
python3 -B scripts/lean-deps.py --build tests/roadmap/extern-abi
python3 -B scripts/fixture-exports.py check extern-abi
# The retained translations are the fresh ones, byte for byte.
"$translator" "$here/air/0.17.1" -o "$work/Gen.lean" --allocator-model translated \
  --assume-weak-exports --namespace ExternAbi --prefix abi.
cmp "$work/Gen.lean" "$here/ExternAbi/Gen.lean"
"$translator" "$here/air-order/0.17.1" -o "$work/Order.lean" --allocator-model translated \
  --assume-weak-exports --namespace ExternAbi.Order --prefix order.
cmp "$work/Order.lean" "$here/ExternAbi/Order.lean"
python3 -B scripts/fixtures.py build ExternAbi
# (by module: the checks in Fnptr/, for translations that this script makes, are no modules of it)
python3 -B scripts/fixtures.py audit ExternAbi.Gen ExternAbi.Eval ExternAbi.Order \
  ExternAbi.OrderEval ExternAbi.OrderProofs
# Each export's translation is the module Fnptr.Gen of a workspace of its own, with the checks of it.
for air in "$here"/air-fnptr/*/*; do
  name=${air#"$here"/air-fnptr/}
  name=extern-abi-${name//[.\/]/_}
  mkdir -p "$work/$name/Fnptr"
  "$translator" "$air" -o "$work/$name/Fnptr/Gen.lean" --namespace Fnptr --prefix fnptr.
  cp "$here/Fnptr/Eval.lean" "$work/$name/Fnptr"
  # (0.15.2 and 0.14.1 do not export a sentinel's value: their exports leave text_case out)
  case $air in */air-fnptr/0.1[67].*) cp "$here/Fnptr/Text.lean" "$work/$name/Fnptr" ;; esac
  python3 -B scripts/fixtures.py workspace "$name" --src "$work/$name"
done
# The mutants: the translation builds, the module of checks or proofs that mutations.py names fails.
python3 -B "$here/mutations.py" generate "$work/extern-abi-0_17_1_x86_64-linux" "$work/mutants" > "$work/mutants.txt"
while read -r name module; do
  python3 -B scripts/fixtures.py mutant "extern-abi-$name" --src "$work/mutants/$name" --fails "$module"
  python3 -B "$here/mutations.py" kill "$name"
done < "$work/mutants.txt"
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
echo "extern-abi: ok"
