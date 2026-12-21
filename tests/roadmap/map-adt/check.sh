#!/usr/bin/env bash
# P04: finite maps behind an interface (docs/interfaces.md). map.zig's `Map` is a context pointer
# and two function pointers, opened by registry-map.json (premise EXT-05); the library's map
# contract (ZigLean/Sep/Full/MapIface.lean, `FnSpec` with `mapGetPre`/`mapGetPost`/`mapPutPre`/
# `mapPutPost`) is met by both implementations, `Direct` (MapAdt/Direct.lean) and `Bits`
# (MapAdt/Bits.lean), each function one fsym walk of its translated code; the clients `swap` and
# `bump` are proved once from the contract with the representation as a parameter
# (MapAdt/Clients.lean) and instantiated to both implementations and to a map of the environment
# (MapAdt/Instances.lean). Every Zig version's export translates under the registry and
# elaborates, and the proofs hold over each version's translation (0.17.1 in the checkout, the
# others in a check tree); the 0.17.1 translation is the retained MapAdt/Gen.lean, byte for byte.
# Without the registry the calls through `getFn`/`putFn` keep the closed `.illegal` arm. Every
# theorem depends on the standard axioms only; seeded mutants must fail (mutants.sh). Needs a
# built translator; runs no patched compiler. With AIR2LEAN_NATIVE_ZIG (a stock Zig 0.17.1),
# also builds and runs native.zig and compares it with expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/map-adt
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-map-adt.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check map-adt
translate() {  # translate VERSION OUT [REGISTRY]
  # `--allocator-model translated`: the implementations recover their header from the interface's
  # `*anyopaque` (`@ptrCast(@alignCast(ctx))`), which only that model admits (Air2Lean/Check.lean).
  "$translator" "$here/air/$1" -o "$2" --namespace MapAdt --prefix map. --profile abi64-le-v1 \
    --allocator-model translated ${3:+--model-registry "$3"}
}
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  translate "$version" "$work/Gen-$version.lean" "$here/registry-map.json"
  # Closed: without the registry no call through `getFn` or `putFn` reaches an environment.
  translate "$version" "$work/Closed-$version.lean"
  if grep -q 'extCall\|class Ext' "$work/Closed-$version.lean" ||
      [ "$(grep -c 'else throw .illegal)' "$work/Closed-$version.lean")" != 2 ]; then
    echo "map-adt: the closed $version translation has an open call" >&2
    exit 1
  fi
done
# The retained translation is the fresh 0.17.1 one, byte for byte (Lake builds the retained file).
cmp "$work/Gen-0.17.1.lean" "$here/MapAdt/Gen.lean"
python3 -B scripts/fixtures.py build MapAdt
# The same proofs over the other versions' translations, in a check tree each (the tree clones
# the checkout's build: only Gen and the proofs rebuild there).
# Their `bool` is `store i1` (`Zig.boolEncLoose`, MapAdt/Layout.lean), and so is `direct`'s.
sed 's/^abbrev flagEnc : Zig.Enc Bool := inferInstance$/abbrev flagEnc : Zig.Enc Bool := Zig.boolEncLoose/' \
  "$here/MapAdt/Layout.lean" > "$work/Layout-loose.lean"
grep -q ':= Zig.boolEncLoose$' "$work/Layout-loose.lean"
for version in 0.16.0 0.15.2 0.14.1; do
  tree=$repo_root/.lake/check-tree/map-adt-$version
  python3 -B scripts/check-tree.py create "$tree" \
    --replace "$here/MapAdt/Gen.lean=$work/Gen-$version.lean" \
    --replace "$here/MapAdt/Layout.lean=$work/Layout-loose.lean"
  (cd "$tree" && python3 -B scripts/fixtures.py build MapAdt)
done
named=()
for name in Direct.get_thread Direct.put_thread Bits.get_thread Bits.put_thread \
    Map_get_spec Map_put_spec swap_spec swap_absent_left \
    swap_absent_right bump_present bump_absent Direct.get_fn Direct.put_fn \
    Bits.get_fn Bits.put_fn Direct_map_spec Bits_map_spec swap_direct swap_bits bump_direct \
    bump_bits swap_env; do
  named+=(--declaration "MapAdt.$name")
done
python3 -B scripts/fixtures.py audit --library MapAdt "${named[@]}"
bash "$here/mutants.sh"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  "$AIR2LEAN_NATIVE_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe "$here/native.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
fi
echo "map-adt: ok"
