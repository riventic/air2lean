#!/usr/bin/env bash
# T03 byte-order fixtures. One source (`big_endian.zig`) exported by each Zig version of
# exports.json (0.17.1, 0.16.0, 0.15.2, 0.14.1) for s390x-linux and mips64-linux (big endian) and
# x86_64-linux (little endian); the exports of one version differ only in their profile.
#
#   check.sh [--check]        per version: re-translate the retained AIR, compare with the
#                             retained BigEndian/<V>/<T>/Gen.lean files byte for byte, check that
#                             every Diff module is the written one (0.17.1 x86_64-linux) renamed
#                             and every older version's BigEndian/<V>/Proofs.lean the written
#                             0.16.0 one renamed, build the library BigEndian
#                             (tests/roadmap/lakefile.toml: the translations, their Diff modules
#                             and the BigEndian.<V>.Proofs), compare the
#                             model's lines with the retained native observations
#                             (observed/<version>-<arch>-linux-musl-ReleaseSafe.txt) and, for a
#                             fixture with a `<source>_native.zig` (f80.zig,
#                             heap_word_run.zig), its Diff module's lines with
#                             observed/<source>-<version>-<arch>-linux.txt, and check the
#                             big-endian rejections of every version (test_cli.py)
#   check.sh --native VERSION build native.zig and the endian-aware test of each fixture that
#                             VERSION exports with a stock Zig VERSION (AIR2LEAN_ZIG_NATIVE) for
#                             s390x-linux-musl, mips64-linux-muslabi64 and x86_64-linux-musl, run
#                             each, and compare native.zig's output with the retained observation
#                             (which the default run compares with the model); likewise each
#                             fixture's `<source>_native.zig`, after running the fixture's test
#
# The AIR is declared in exports.json and pinned by exports.lock.json (the default run checks the
# lock; scripts/fixture-exports.py verify|export big-endian re-exports it).
# Runners for --native: AIR2LEAN_S390X_RUN / AIR2LEAN_MIPS64_RUN / AIR2LEAN_X86_64_RUN name a
# command prefix that runs a static Linux binary (`qemu-s390x-static`, or empty for the host);
# `docker` (the default for a target that is not the host) runs it in `alpine:3` with
# `--platform linux/<arch>`.
# Needs `lake build ZigLean Air2Lean air2lean ZigLean.EndianLemmas`; Lake builds the library
# (scripts/fixtures.py): run it under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
case_dir=tests/roadmap/big-endian
# Each source of exports.json with each Zig version it is exported for, one `source version` line;
# every entry of a source has the same versions.
exports_table=$(python3 -B -c 'import json, sys
sets = {}
for e in json.load(open(sys.argv[1]))["exports"]:
    sets.setdefault(e["source"], set()).add(tuple(e["versions"]))
for source, vs in sorted(sets.items()):
    assert len(vs) == 1, f"{source} entries differ in their versions: {vs}"
    for v in sorted(vs.pop()):
        print(source, v)' "$case_dir/exports.json")
# The Zig versions exports.json exports SOURCE.zig for (`wide_align.zig`: every supported version).
versions_of() { awk -v s="$1.zig" '$1 == s { print $2 }' <<<"$exports_table"; }
read -ra versions <<<"$(versions_of big_endian | tr '\n' ' ')"
[ "${#versions[@]}" -gt 0 ] || { echo 'exports.json exports big_endian.zig for no version' >&2; exit 1; }
pairs=(S390x:s390x-linux:s390x Mips64:mips64-linux:mips64 X64:x86_64-linux:x86_64)
# The fixtures with their own translations, proofs or Diff module, and endian-aware native test:
# library:source.
fixtures=(Names:names PackedBits:packed_bits PaddedPacked:padded_packed VectorLanes:vector_lanes
  WideAlign:wide_align AggBytes:agg_bytes F80:f80 HeapWord:heap_word HeapWordRun:heap_word_run
  ErrCasts:err_casts)
# translate LIBRARY ARG...: the translator with the library's options. HeapWord calls an open
# `std.mem.Allocator` (its vtable's entries are the environment's); HeapWordRun is translated
# down to std's FixedBufferAllocator.
translate() {
  local options=()
  [ "$1" != HeapWord ] || options=(--model-registry tests/roadmap/interfaces/registry-alloc.json)
  shift
  "$translator" "$@" ${options[@]+"${options[@]}"}
}
case "${1:---check}" in
  --native)
    [ "$#" -eq 2 ] || { echo 'usage: check.sh --native VERSION' >&2; exit 2; }
    version=$2
    [[ " ${versions[*]} " == *" $version "* ]] ||
      { echo "exports.json exports big_endian.zig for no Zig $version" >&2; exit 2; }
    # The endian-aware tests of the fixtures exported by this version.
    tests=()
    for fixture in "${fixtures[@]}"; do
      # `grep` reads the whole list (no `-q`): an early exit would SIGPIPE the writer and, under
      # pipefail, silently drop the fixture.
      if versions_of "${fixture#*:}" | grep -xF "$version" >/dev/null; then tests+=("${fixture#*:}"); fi
    done
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig of that version}"
    [ "$("$AIR2LEAN_ZIG_NATIVE" version)" = "$version" ] ||
      { echo "AIR2LEAN_ZIG_NATIVE is not Zig $version" >&2; exit 1; }
    work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-big-endian.XXXXXX")
    trap 'rm -rf "$work"' EXIT
    host_arch=$(uname -m)
    [ "$host_arch" = arm64 ] && host_arch=aarch64
    # run ARCH NAME: run the static binary $work/NAME on ARCH, its stderr to stdout.
    run() {
      local var runner
      var=AIR2LEAN_$(tr a-z A-Z <<<"$1")_RUN
      if [ -n "${!var+set}" ]; then runner=${!var}
      elif [ "$host_arch" = "$1" ] && [ "$(uname -s)" = Linux ]; then runner=
      else runner=docker; fi
      if [ "$runner" = docker ]; then
        docker run --rm --platform "linux/$([ "$1" = s390x ] && echo s390x || echo amd64)" \
          -v "$work:/w:ro" alpine:3 sh -c "/w/$2 2>&1"
      else
        # shellcheck disable=SC2086
        $runner "$work/$2" 2>&1
      fi
    }
    for pair in "${pairs[@]}"; do
      arch=$(cut -d: -f3 <<<"$pair")
      abi=musl
      [ "$arch" = mips64 ] && abi=muslabi64
      bins=("${tests[@]}" native)
      "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target "$arch-linux-$abi" \
        -femit-bin="$work/native-$arch" "$case_dir/native.zig"
      # The endian-aware tests of names.zig (`@tagName`, `@errorName`, a stored name's length
      # bytes), packed_bits.zig (packed unions, packed structs with a float field),
      # padded_packed.zig (packed types with padding bytes), vector_lanes.zig (vectors in memory,
      # lane pointers), wide_align.zig (alignment caps), agg_bytes.zig (the bytes of an optional, a
      # tagged union and an auto struct), f80.zig (`f80` in memory), heap_word.zig and
      # heap_word_run.zig (an atomic word from an allocator), and err_casts.zig (error storage in a
      # `@bitCast`).
      for test in "${tests[@]}"; do
        "$AIR2LEAN_ZIG_NATIVE" test -OReleaseSafe -target "$arch-linux-$abi" --test-no-exec \
          -femit-bin="$work/$test-$arch" "$case_dir/$test.zig"
        # A fixture with a `<source>_native.zig` prints lines its Diff module prints from the
        # model: its output is retained per version and target.
        if [ -f "$case_dir/${test}_native.zig" ]; then
          "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target "$arch-linux-$abi" \
            -femit-bin="$work/${test}_native-$arch" "$case_dir/${test}_native.zig"
          bins+=("${test}_native")
        fi
      done
      # mips64 runs through the Docker VM's qemu-mips64 binfmt handler (concurrency.sh).
      [ "$arch" != mips64 ] || for bin in "${bins[@]}"; do
        python3 "$case_dir/elf-abiversion.py" "$work/$bin-$arch"
      done
      run "$arch" "native-$arch" > "$work/native-$arch.txt"
      diff -u "$case_dir/observed/$version-$arch-linux-musl-ReleaseSafe.txt" "$work/native-$arch.txt"
      echo "native $arch-linux-$abi ($version) matches the retained observation ($(wc -l < "$work/native-$arch.txt" | tr -d " ") lines)"
      for test in "${tests[@]}"; do
        run "$arch" "$test-$arch"
        [ -f "$case_dir/${test}_native.zig" ] || continue
        run "$arch" "${test}_native-$arch" > "$work/${test}_native-$arch.txt"
        diff -u "$case_dir/observed/$test-$version-$arch-linux.txt" "$work/${test}_native-$arch.txt"
        echo "native ${test}_native $arch-linux-$abi ($version) matches the retained observation"
      done
    done
    exit ;;
  --check) [ "$#" -le 1 ] || { echo 'usage: check.sh [--check|--native VERSION]' >&2; exit 2; } ;;
  *) echo 'usage: check.sh [--check|--native VERSION]' >&2; exit 2 ;;
esac
python3 -B scripts/fixture-exports.py check big-endian
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-big-endian.XXXXXX")
trap 'rm -rf "$work"' EXIT
# A retained translation with its version as a namespace component: `BigEndian.<V>.` dropped.
unversioned() { sed -E 's/BigEndian\.V[0-9_]+\./BigEndian./' "$1"; }
mains=()
observations=()
for v in "${versions[@]}"; do
  V="V${v//./_}"
  gen="$case_dir/BigEndian/$V"
  for pair in "${pairs[@]}"; do
    ns=$(cut -d: -f1 <<<"$pair")
    t=$(cut -d: -f2 <<<"$pair")
    # The retained translation is the fresh one, byte for byte (Lake builds the retained file).
    "$translator" "$case_dir/air/$v/$t" -o "$work/$V-$ns.lean" \
      --namespace "BigEndian.$V.$ns" --prefix big_endian.
    cmp "$work/$V-$ns.lean" "$gen/$ns/Gen.lean"
    # One model for every version and target: the written one, the version and target renamed.
    [ "$V/$ns" = V0_17_1/X64 ] || python3 -B scripts/fixtures.py instance \
      "$case_dir/BigEndian/V0_17_1/X64/Diff.lean" --subst "V0_17_1=$V" --subst "X64=$ns"
    mains+=("BigEndian.$V.$ns.Diff:BigEndian.$V.$ns.Diff.main")
  done
  # The byte-order facts: written for 0.17.1 (`@bitCast` in logical order) and for 0.16.0 (memory
  # reinterpretation); an older version's are 0.16.0's renamed.
  # A version without a written file: up to 0.16 it shares 0.16.0's `@bitCast`; a later one needs
  # its own (fail closed).
  minor=${v#*.} minor=${minor%%.*}
  case "$V" in
    V0_17_1|V0_16_0) ;;
    *) [ "$minor" -lt 17 ] || { echo "$v: write BigEndian/$V/Proofs.lean (no proofs to instance)" >&2; exit 1; }
       python3 -B scripts/fixtures.py instance "$case_dir/BigEndian/V0_16_0/Proofs.lean" --subst "V0_16_0=$V" ;;
  esac
  # The two big-endian translations differ only in the profile header and the namespace.
  body_diff=$(diff "$gen/S390x/Gen.lean" "$gen/Mips64/Gen.lean" | grep '^[<>]' \
    | grep -v -e 'air2lean-profile' -e "BigEndian\.$V\.\(S390x\|Mips64\)$" || true)
  [ -z "$body_diff" ] || { echo "$v: the s390x and mips64 translations differ: $body_diff" >&2; exit 1; }
  # The big- and little-endian translations differ only in the profile header, the namespace, the
  # opened big-endian instances and the byte order of the two bit-pointer accesses.
  diff <(unversioned "$gen/S390x/Gen.lean") <(unversioned "$gen/X64/Gen.lean") \
    | grep '^[<>]' | sed -E 's/^([<>]) .*air2lean-profile.*/\1 PROFILE/' > "$work/gen-$v.diff" || true
  # Compared as sorted lines: GNU diff and macOS's diff order the lines of one hunk differently.
  cmp <(sort "$work/gen-$v.diff") <(sort "$case_dir/expected-gen.diff")
done
# names.zig (`@tagName`, `@errorName`), packed_bits.zig (packed unions, packed structs with a
# float field), padded_packed.zig (packed types with padding bytes), vector_lanes.zig (vectors in
# memory), wide_align.zig (alignment caps),
# agg_bytes.zig (aggregates' bytes), f80.zig (`f80` in memory), heap_word.zig (an atomic word from
# any allocator), heap_word_run.zig (from std's FixedBufferAllocator) and err_casts.zig (error
# storage in a `@bitCast`), each at the versions
# exports.json exports it for: the retained translations are the fresh ones, and the version's
# proofs (BigEndian.<Lib>.<V>.Proofs, built with the library; heap_word_run.zig has a Diff module
# alone) are the written ones of the newest version renamed.
for fixture in "${fixtures[@]}"; do
  lib=${fixture%%:*} src=${fixture#*:}
  written=$(versions_of "$src" | tail -1) written="V${written//./_}"
  for v in $(versions_of "$src"); do
    V="V${v//./_}"
    for pair in "${pairs[@]}"; do
      ns=$(cut -d: -f1 <<<"$pair")
      t=$(cut -d: -f2 <<<"$pair")
      translate "$lib" "$case_dir/air/$v/$src/$t" -o "$work/$src-$V-$ns.lean" \
        --namespace "BigEndian.$lib.$V.$ns" --prefix "$src."
      cmp "$work/$src-$V-$ns.lean" "$case_dir/BigEndian/$lib/$V/$ns/Gen.lean"
    done
    if [ "$V" != "$written" ] && [ -f "$case_dir/BigEndian/$lib/$written/Proofs.lean" ]; then
      python3 -B scripts/fixtures.py instance \
        "$case_dir/BigEndian/$lib/$written/Proofs.lean" --subst "$written=$V"
    fi
    # A fixture with a `<source>_native.zig`: its Diff module (the written 0.17.1 one renamed)
    # prints the model's lines per target (a `main` named after the architecture).
    [ -f "$case_dir/${src}_native.zig" ] || continue
    [ "$V" = "$written" ] || python3 -B scripts/fixtures.py instance \
      "$case_dir/BigEndian/$lib/$written/Diff.lean" --subst "$written=$V"
    for pair in "${pairs[@]}"; do
      arch=$(cut -d: -f3 <<<"$pair")
      mains+=("BigEndian.$lib.$V.Diff:BigEndian.$lib.$V.Diff.$arch")
      observations+=("$src-$v-$arch-linux:BigEndian.$lib.$V.Diff.$arch")
    done
  done
done
python3 -B scripts/fixtures.py build BigEndian
python3 -B scripts/fixtures.py run "$work/out" "${mains[@]}"
for o in "${observations[@]}"; do
  diff -u "$case_dir/observed/${o%%:*}.txt" "$work/out/${o#*:}.txt"
  echo "${o%%:*}: the model's $(wc -l < "$work/out/${o#*:}.txt" | tr -d ' ') lines match the native observation"
done
for v in "${versions[@]}"; do
  V="V${v//./_}"
  for pair in "${pairs[@]}"; do
    ns=$(cut -d: -f1 <<<"$pair")
    arch=$(cut -d: -f3 <<<"$pair")
    lines="$work/out/BigEndian.$V.$ns.Diff.main.txt"
    diff -u "$case_dir/observed/$v-$arch-linux-musl-ReleaseSafe.txt" "$lines"
    echo "$v $arch: the model's $(wc -l < "$lines" | tr -d ' ') lines match the native observation"
  done
  # The fixtures observe byte order: the two profiles disagree on most lines. Up to 0.16 every
  # `@bitCast` to or from bytes does too; from 0.17 on it is logical, and only the memory views
  # do (docs/bitcast-semantics.md).
  minor=${v#*.} minor=${minor%%.*}
  floor=60
  [ "$minor" -lt 17 ] || floor=50
  differ=$(paste -d'\n' "$case_dir/observed/$v-s390x-linux-musl-ReleaseSafe.txt" \
    "$case_dir/observed/$v-x86_64-linux-musl-ReleaseSafe.txt" | paste - - | awk -F'\t' '$1 != $2' | wc -l)
  [ "$differ" -ge "$floor" ] || { echo "$v: only $differ lines depend on the byte order" >&2; exit 1; }
  cmp "$case_dir/observed/$v-s390x-linux-musl-ReleaseSafe.txt" "$case_dir/observed/$v-mips64-linux-musl-ReleaseSafe.txt"
done
# Byte-order mutants of the retained 0.17.1 s390x translations and of the 0.15.2 futex rows
# (mutations.py): the translation builds, the byte-order theorems or futex guards of the module it
# names fail on it.
python3 -B "$case_dir/mutations.py" --self-test
python3 -B "$case_dir/mutations.py" generate "$work/mutants" | while read -r name proofs; do
  python3 -B scripts/fixtures.py mutant "big-endian-$name" --src "$work/mutants/$name" --fails "$proofs"
  python3 -B "$case_dir/mutations.py" kill "$name"
done
python3 "$case_dir/test_cli.py" "$translator"
echo 'big-endian translation, proof, observation and rejection gates passed'
