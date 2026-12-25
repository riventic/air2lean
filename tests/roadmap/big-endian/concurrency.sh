#!/usr/bin/env bash
# T03 concurrency and allocator models at both byte orders (`concurrency.zig`, README.md
# §Concurrency). Exports for s390x-linux and mips64-linux (big endian) and x86_64-linux (little
# endian) with Zig 0.17.1, and 0.15.2 and 0.14.1 (which also have `std.Thread.Futex`).
#
#   concurrency.sh [--check]          translate air/<version>/concurrency/<target>, compare with
#                                     BigEndian/Conc/<version>/<target>/Gen.lean, check that every
#                                     version's and target's Run and Diff modules are the
#                                     written ones (0.17.1 x86_64-linux) renamed, and every
#                                     futex version's and target's Futex module the written one
#                                     (0.15.2 x86_64-linux) renamed,
#                                     build the library BigEndian (tests/roadmap/lakefile.toml),
#                                     run Diff's and (0.15.2, 0.14.1) Futex's `main`
#                                     (24 scheduler oracles per case) and compare with
#                                     observed/concurrency-<version>-<target>.txt
#   concurrency.sh --native VERSION   build concurrency_native.zig with a stock Zig VERSION
#                                     (AIR2LEAN_ZIG_NATIVE) for each target, run it and compare
#                                     with the retained observation: s390x in Docker
#                                     linux/s390x, mips64 and x86_64 in Docker linux/amd64 (mips64
#                                     through the Docker VM's qemu-mips64 binfmt handler, which
#                                     matches ELF ABI version 0: the copy that runs has
#                                     EI_ABIVERSION cleared, the code is unchanged);
#                                     AIR2LEAN_<ARCH>_RUN names a direct runner (empty: the host)
#   the AIR: exports.json, pinned by exports.lock.json (scripts/fixture-exports.py)
# Lake builds the library (scripts/fixtures.py): run it under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/big-endian
versions=(0.14.1 0.15.2 0.17.1)
# The versions with `std.Thread.Futex` (0.16.0 moved futexes to `std.Io`): their Futex module.
futex_version() { [ "$1" = 0.14.1 ] || [ "$1" = 0.15.2 ]; }
targets=(s390x-linux mips64-linux x86_64-linux)
case "${1:---check}" in
  --native)
    [ "$#" -eq 2 ] || { echo 'usage: concurrency.sh --native VERSION' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig of that version}"
    work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-be-conc.XXXXXX")
    trap 'rm -rf "$work"' EXIT
    for t in "${targets[@]}"; do
      arch=${t%-linux}
      abi=musl
      [ "$arch" = mips64 ] && abi=muslabi64
      "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target "$t-$abi" -femit-bin="$work/$arch" \
        "$dir/concurrency_native.zig"
      platform=linux/amd64
      [ "$arch" = s390x ] && platform=linux/s390x
      [ "$arch" = mips64 ] && python3 "$dir/elf-abiversion.py" "$work/$arch"
      var=AIR2LEAN_$(tr a-z A-Z <<<"$arch")_RUN
      if [ -n "${!var+set}" ]; then
        # shellcheck disable=SC2086
        ${!var} "$work/$arch" 2> "$work/$arch.txt"
      else
        docker run --rm --platform "$platform" -v "$work:/w:ro" alpine:3 "/w/$arch" \
          > "$work/$arch.txt" 2>&1
      fi
      diff -u "$dir/observed/concurrency-$2-$t.txt" "$work/$arch.txt"
      echo "native $t ($2) matches the retained observation"
    done
    exit ;;
  --check) [ "$#" -le 1 ] || { echo 'usage: concurrency.sh [--check]' >&2; exit 2; } ;;
  *) echo 'usage: concurrency.sh [--check|--native VERSION]' >&2; exit 2 ;;
esac
python3 -B scripts/fixture-exports.py check big-endian
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-be-conc.XXXXXX")
trap 'rm -rf "$work"' EXIT
conc="$dir/BigEndian/Conc"
ns() { case "$1" in s390x-linux) echo S390x ;; mips64-linux) echo Mips64 ;; x86_64-linux) echo X64 ;; esac; }
mains=()
for v in "${versions[@]}"; do
  V="V${v//./_}"
  for t in "${targets[@]}"; do
    T=$(ns "$t")
    # The retained translation is the fresh one, byte for byte (Lake builds the retained file).
    # `heapWord` allocates through the hand-written model (docs/allocator-model.md, G4a).
    "$translator" "$dir/air/$v/concurrency/$t" -o "$work/$V-$T.lean" --namespace "BigEndian.Conc.$V.$T" \
      --prefix concurrency. --allocator-model std
    cmp "$work/$V-$T.lean" "$conc/$V/$T/Gen.lean"
    # One model for every version and target: the written one, the version and target renamed.
    if [ "$V/$T" != V0_17_1/X64 ]; then
      for m in Run Diff; do
        python3 -B scripts/fixtures.py instance "$conc/V0_17_1/X64/$m.lean" --subst "V0_17_1=$V" --subst "X64=$T"
      done
    fi
    mains+=("BigEndian.Conc.$V.$T.Diff:BigEndian.Conc.$V.$T.Diff.main")
    # The futex waits are std's, translated down to the OS futex WAIT row (OSF-01) at the
    # target's byte order and errno numbering (`Zig.Os.Linux.Abi`).
    if futex_version "$v"; then
      if [ "$V/$T" != V0_15_2/X64 ]; then
        python3 -B scripts/fixtures.py instance "$conc/V0_15_2/X64/Futex.lean" --subst "V0_15_2=$V" --subst "X64=$T"
      fi
      mains+=("BigEndian.Conc.$V.$T.Futex:BigEndian.Conc.$V.$T.Futex.main")
    fi
  done
done
python3 -B scripts/fixtures.py build BigEndian
python3 -B scripts/fixtures.py run "$work/out" "${mains[@]}"
for v in "${versions[@]}"; do
  V="V${v//./_}"
  for t in "${targets[@]}"; do
    T=$(ns "$t")
    lines="$work/out/BigEndian.Conc.$V.$T.Diff.main.txt"
    observed="$dir/observed/concurrency-$v-$t.txt"
    if futex_version "$v"; then
      cat "$lines" "$work/out/BigEndian.Conc.$V.$T.Futex.main.txt" > "$work/$V-$T.txt"
      lines="$work/$V-$T.txt"
    fi
    diff -u "$observed" "$lines"
    echo "$v $t: the model's $(wc -l < "$lines" | tr -d ' ') lines match the native observation"
  done
done
# The big-endian lines differ from the little-endian ones where the bytes are observed, and the
# two big-endian targets agree.
for v in "${versions[@]}"; do
  differ=$(paste -d'\n' "$dir/observed/concurrency-$v-s390x-linux.txt" \
    "$dir/observed/concurrency-$v-x86_64-linux.txt" | paste - - | awk -F'\t' '$1 != $2' | wc -l)
  [ "$differ" -ge 5 ] || { echo "$v: only $differ lines depend on the byte order" >&2; exit 1; }
  cmp "$dir/observed/concurrency-$v-s390x-linux.txt" "$dir/observed/concurrency-$v-mips64-linux.txt"
done
echo 'big-endian concurrency translation, schedule and observation gates passed'
