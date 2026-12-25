# Sourced by a fixture's check.sh: the lines of a program that takes a `std.mem.Allocator`, run
# over the translated TestAllocator (tests/diff/TestAllocator.lean) for every Zig version.
#
#   test_allocator_lines WORK GEN MODULE PREFIX AIR OBSERVATIONS EXPECTED
#
# GEN is the retained Zig 0.17.1 open translation of the export AIR (`{v}`: the version), of
# module and namespace MODULE, and must equal a fresh one. OBSERVATIONS (`.../LIB/NAME.lean`) is
# the module that imports it and whose `main` prints the lines. Each other version runs the same
# module over its own translation, in a workspace. Every version's lines must equal EXPECTED,
# which the caller compares with the native run. The current directory is the repository root.
test_allocator_lines() {
  local work=$1 gen=$2 module=$3 prefix=$4 air=$5 observations=$6 expected=$7
  local translator=${AIR2LEAN_TRANSLATOR:-"$PWD/.lake/build/bin/air2lean"}
  local lib name main version src workspace
  lib=$(basename "$(dirname "$observations")")
  name=$lib.$(basename "$observations" .lean)
  main=$name:$name.main
  for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
    src=$work/open-$version
    mkdir -p "$src/$lib" "$src/${module%%.*}"
    "$translator" "${air//\{v\}/$version}" -o "$src/${module//./\/}.lean" --namespace "$module" \
      --prefix "$prefix" --profile abi64-le-v1 --allocator-model translated \
      --model-registry tests/roadmap/interfaces/registry-alloc.json
    if [ "$version" = 0.17.1 ]; then
      cmp "$src/${module//./\/}.lean" "$gen"
      python3 -B scripts/fixtures.py build "$name"
      python3 -B scripts/fixtures.py run "$work/lines-$version" "$main"
    else
      cp "$observations" "$src/$lib/"
      cp tests/diff/{ListsEnvironment,TestAllocator}.lean "$src/"
      workspace=${name//./-}-${version//./_}
      python3 -B scripts/fixtures.py workspace "$workspace" --src "$src"
      python3 -B scripts/fixtures.py run --workspace "$workspace" "$work/lines-$version" "$main"
    fi
    diff -u "$expected" "$work/lines-$version/$name.main.txt"
    echo "$name: $(wc -l < "$expected" | tr -d ' ') lines over the translated TestAllocator (Zig $version)"
  done
}
