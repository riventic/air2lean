#!/usr/bin/env bash
# T02 pointer-width fixtures. `--export DIR` writes fresh AIR of pointer_width.zig and
# reject.zig (Zig 0.16.0) for every profile with a patched compiler; names.zig, c_ints.zig,
# atomics.zig, vectors.zig, vectors_f80.zig, cptrs.zig and c_char.zig (0.17.1 to 0.14.1),
# vectors_runtime.zig (0.15.2, 0.14.1), the 0.17.1, 0.15.2 and 0.14.1 exports of
# pointer_width.zig and the 0.17.1 export of reject.zig are declared in exports.json and pinned
# by exports.lock.json
# (scripts/fixture-exports.py verify|export pointer-width).
# `--native` runs the sources' layout/boundary/name tests on the host, under wasm32-wasi (Node
# WASI) and on x86_64-linux (Docker off such a host), and atomics_native.zig under Node's WASI and on x86_64-linux (Docker off such a
# host). The default re-translates the retained AIR, compares it with the retained Gen.lean
# files byte for byte, builds the fresh files and the proofs as one workspace of the proof-fixture
# package (scripts/fixtures.py workspace), checks the rejections against it, and compares the
# model's lines with the native observations.
# Needs `lake build ZigLean Air2Lean air2lean ZigLean.Mem.WidthLemmas`. All tool invocations
# must run in the root's serialized build queue.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
case_dir=tests/roadmap/pointer-width
src=$case_dir/pointer_width.zig
targets=(wasm32-freestanding wasm32-wasi x86_64-linux)
case "${1:---check}" in
  --export)
    [ "$#" -eq 2 ] || { echo 'usage: check.sh --export OUTPUT_DIR' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_AIR:?set a patched Zig 0.16.0 with the repository exporter}"
    for t in "${targets[@]}"; do
      out="$2/$t"
      mkdir -p "$out"
      [ -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)" ] || { echo "$out must be empty" >&2; exit 1; }
      cpu=()
      [ "$t" = x86_64-linux ] && cpu=(-mcpu=baseline)
      ZIG_AIR_JSON_DIR="$(cd -- "$out" && pwd)" ZIG_AIR_JSON_FILTER=pointer_width. \
        "$AIR2LEAN_ZIG_AIR" build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing \
        -target "$t" "${cpu[@]}" "$src"
    done
    out="$2/wasm32-reject"
    mkdir -p "$out"
    [ -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)" ] || { echo "$out must be empty" >&2; exit 1; }
    ZIG_AIR_JSON_DIR="$(cd -- "$out" && pwd)" ZIG_AIR_JSON_FILTER=reject. \
      "$AIR2LEAN_ZIG_AIR" build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing \
      -target wasm32-freestanding "$case_dir/reject.zig"
    exit ;;
  --native)
    [ "$#" -eq 1 ] || { echo 'usage: check.sh --native' >&2; exit 2; }
    # A stock Zig of a supported version (0.14.1 to 0.17.1). On macOS the host tests of 0.15.2
    # and 0.14.1 do not link with the current SDK: run those versions on a Linux host.
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig}"
    wasm_dir=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-pointer-width-wasi.XXXXXX")
    trap 'rm -rf "$wasm_dir"' EXIT
    source scripts/rosetta.sh
    # on_x64 BINARY: run an x86_64-linux binary in $wasm_dir (on such a host directly, else in
    # Docker linux/amd64), its stderr and stdout on stdout.
    on_x64() {
      if [ "$(uname -s)-$(uname -m)" = Linux-x86_64 ]; then
        "$1" 2>&1
      else
        docker run --rm --platform linux/amd64 -v "$wasm_dir:/w:ro" alpine:3 "/w/$(basename "$1")" 2>&1
      fi
    }
    for s in "$src" "$case_dir/names.zig" "$case_dir/c_ints.zig" "$case_dir/handles.zig"; do
      "$AIR2LEAN_ZIG_NATIVE" test -OReleaseSafe "$s"
      # Compiled for wasm32-freestanding: pointer_width.zig's comptime layout asserts are
      # evaluated for that target's ABI.
      "$AIR2LEAN_ZIG_NATIVE" build-obj -OReleaseSafe -target wasm32-freestanding -fno-emit-bin "$s"
      # The wasm32-wasi test binary runs under Node's WASI (32-bit usize boundaries).
      "$AIR2LEAN_ZIG_NATIVE" test -OReleaseSafe -target wasm32-wasi --test-no-exec \
        -femit-bin="$wasm_dir/test.wasm" "$s"
      node --no-warnings "$case_dir/run-wasi.mjs" "$wasm_dir/test.wasm"
      # The x86_64-linux test binary (the exported 64-bit target).
      # shellcheck disable=SC2086
      "$AIR2LEAN_ZIG_NATIVE" test -OReleaseSafe -target x86_64-linux-musl -mcpu=baseline \
        ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} --test-no-exec -femit-bin="$wasm_dir/test-x64" "$s"
      on_x64 "$wasm_dir/test-x64"
    done
    # atomics_native.zig: wasm32-wasi under Node's WASI (the observation of both wasm32
    # translations; wasm32-freestanding has no runner) and x86_64-linux (on an x86_64-linux host
    # directly, else in Docker linux/amd64).
    # The same for vectors_native.zig, cptrs_native.zig, and with Zig 0.15.2 or 0.14.1 for
    # vectors_runtime_native.zig (later versions reject its runtime lane index);
    # cptrs_misaligned.zig (the model's `#guard`: a panic) must panic with "incorrect alignment"
    # on both.
    natives=(atomics vectors cptrs)
    zig_version=$("$AIR2LEAN_ZIG_NATIVE" version)
    case "$zig_version" in 0.15.2|0.14.1) natives+=(vectors_runtime) ;; esac
    for s in "${natives[@]/%/_native}" cptrs_misaligned; do
      "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target wasm32-wasi \
        -femit-bin="$wasm_dir/$s.wasm" "$case_dir/$s.zig"
      # shellcheck disable=SC2086
      "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target x86_64-linux-musl -mcpu=baseline \
        ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -femit-bin="$wasm_dir/$s-x64" "$case_dir/$s.zig"
    done
    for s in "${natives[@]}"; do
      node --no-warnings "$case_dir/run-wasi.mjs" "$wasm_dir/${s}_native.wasm" 2> "$wasm_dir/$s-wasm32.txt"
      diff -u "$case_dir/observed/$s-wasm32.txt" "$wasm_dir/$s-wasm32.txt"
      on_x64 "$wasm_dir/${s}_native-x64" > "$wasm_dir/$s-x64.txt"
      diff -u "$case_dir/observed/$s-x86_64-linux.txt" "$wasm_dir/$s-x64.txt"
      echo "${s}_native.zig ($zig_version): wasm32-wasi and x86_64-linux match the observations"
    done
    # ORD-06 evidence for wasm32 (assurance/premises.json memory_model.targets.wasm32-*: qualified
    # without the `atomics` CPU feature). The default-CPU modules with atomics.zig's ops (wasm32-wasi
    # program, wasm32-freestanding exports) have no shared memory, no wasi-threads interface and no
    # atomic instruction; with `+atomics,+bulk_memory --shared-memory` the inspector sees the shared
    # memory and the atomic instructions (control); without `atomics`, `--shared-memory` does not
    # link.
    "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target wasm32-freestanding -fno-entry -rdynamic \
      -femit-bin="$wasm_dir/atomics_export.wasm" "$case_dir/atomics_export.zig"
    for m in atomics_native atomics_export; do
      python3 -B "$case_dir/wasm_threads.py" check-sequential "$wasm_dir/$m.wasm"
    done
    for t in wasm32-wasi:atomics_native wasm32-freestanding:atomics_export; do
      entry=()
      [ "${t#*:}" = atomics_native ] || entry=(-fno-entry -rdynamic --import-memory)
      "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target "${t%%:*}" -mcpu=lime1+atomics+bulk_memory \
        --shared-memory ${entry[@]+"${entry[@]}"} -femit-bin="$wasm_dir/shared.wasm" "$case_dir/${t#*:}.zig"
      python3 -B "$case_dir/wasm_threads.py" check-threaded "$wasm_dir/shared.wasm"
      if "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target "${t%%:*}" --shared-memory ${entry[@]+"${entry[@]}"} \
          -femit-bin="$wasm_dir/unshared.wasm" "$case_dir/${t#*:}.zig" > "$wasm_dir/unshared.txt" 2>&1; then
        echo "pointer-width: ${t%%:*} linked a shared memory without the atomics feature" >&2; exit 1
      fi
      grep -qi 'shared.memory' "$wasm_dir/unshared.txt" || { cat "$wasm_dir/unshared.txt" >&2; exit 1; }
    done
    echo "wasm32 ($zig_version): no shared memory, thread interface or atomic instruction without atomics"
    if node --no-warnings "$case_dir/run-wasi.mjs" "$wasm_dir/cptrs_misaligned.wasm" 2> "$wasm_dir/mis.txt"; then
      echo 'cptrs_misaligned.zig did not panic on wasm32-wasi' >&2; exit 1
    fi
    grep -q 'incorrect alignment' "$wasm_dir/mis.txt"
    if on_x64 "$wasm_dir/cptrs_misaligned-x64" > "$wasm_dir/mis-x64.txt"; then
      echo 'cptrs_misaligned.zig did not panic on x86_64-linux' >&2; exit 1
    fi
    grep -q 'incorrect alignment' "$wasm_dir/mis-x64.txt"
    echo "cptrs_misaligned.zig ($zig_version): panics on wasm32-wasi and x86_64-linux"
    # c_char_native.zig under Node's WASI, on x86_64-linux and on aarch64-linux (directly on such
    # a host, else in Docker linux/arm64); c_char_overflow.zig must panic on all three.
    "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target wasm32-wasi \
      -femit-bin="$wasm_dir/c_char.wasm" "$case_dir/c_char_native.zig"
    node --no-warnings "$case_dir/run-wasi.mjs" "$wasm_dir/c_char.wasm" 2> "$wasm_dir/c_char-wasm32.txt"
    diff -u "$case_dir/observed/c_char-wasm32.txt" "$wasm_dir/c_char-wasm32.txt"
    "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target wasm32-wasi \
      -femit-bin="$wasm_dir/c_char_overflow.wasm" "$case_dir/c_char_overflow.zig"
    if node --no-warnings "$case_dir/run-wasi.mjs" "$wasm_dir/c_char_overflow.wasm" 2> "$wasm_dir/overflow.txt"; then
      echo 'c_char_overflow.zig did not panic on wasm32-wasi' >&2; exit 1
    fi
    grep -q 'integer overflow' "$wasm_dir/overflow.txt"
    for pair in x86_64:amd64:x86_64-linux aarch64:arm64:aarch64-linux; do
      IFS=: read -r arch platform observed <<<"$pair"
      link=""
      [ "$arch" != x86_64 ] || link=${AIR2LEAN_ROSETTA_LINK_FLAGS:-}
      for s in c_char_native c_char_overflow; do
        # shellcheck disable=SC2086
        "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target "$arch-linux-musl" -mcpu=baseline \
          $link -femit-bin="$wasm_dir/$s-$arch" "$case_dir/$s.zig"
      done
      # A runner named by AIR2LEAN_<ARCH>_RUN (qemu-aarch64-static in CI, as nan-bits/check.sh)
      # runs the binary on a host of another architecture; without one, Docker does.
      runner_var="AIR2LEAN_$(tr '[:lower:]' '[:upper:]' <<<"$arch")_RUN"
      run_linux() {  # run_linux BINARY OUT: its stderr in OUT
        if [ "$(uname -s)-$(uname -m)" = "Linux-$arch" ]; then
          "$wasm_dir/$1" 2> "$2"
        elif [ -n "${!runner_var:-}" ]; then
          # shellcheck disable=SC2086
          ${!runner_var} "$wasm_dir/$1" 2> "$2"
        else
          docker run --rm --platform "linux/$platform" -v "$wasm_dir:/w:ro" alpine:3 "/w/$1" 2> "$2"
        fi
      }
      run_linux "c_char_native-$arch" "$wasm_dir/c_char-$arch.txt"
      diff -u "$case_dir/observed/c_char-$observed.txt" "$wasm_dir/c_char-$arch.txt"
      if run_linux "c_char_overflow-$arch" "$wasm_dir/overflow-$arch.txt"; then
        echo "c_char_overflow.zig did not panic on $observed" >&2; exit 1
      fi
      grep -q 'integer overflow' "$wasm_dir/overflow-$arch.txt"
    done
    echo "c_char_native.zig ($("$AIR2LEAN_ZIG_NATIVE" version)): wasm32-wasi, x86_64-linux and aarch64-linux match the observations; c_char_overflow.zig panics on each"
    # L09's vector-layouts probe under Node's WASI: 0.17.1 prints its record, the older versions
    # aarch64-macos-ReleaseSafe.txt (the 64-bit model's lines).
    "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target wasm32-wasi \
      -femit-bin="$wasm_dir/probe.wasm" tests/roadmap/vector-layouts/probe.zig
    node --no-warnings "$case_dir/run-wasi.mjs" "$wasm_dir/probe.wasm" 2> "$wasm_dir/probe.txt"
    record=tests/roadmap/vector-layouts/aarch64-macos-ReleaseSafe.txt
    [ "$zig_version" != 0.17.1 ] || record=tests/roadmap/vector-layouts/wasm32-wasi-0.17.1.txt
    diff -u "$record" "$wasm_dir/probe.txt"
    echo "vector-layouts probe ($zig_version): wasm32-wasi prints $record"
    exit ;;
  --check) [ "$#" -le 1 ] || { echo 'usage: check.sh [--check]' >&2; exit 2; } ;;
  *) echo 'usage: check.sh [--check|--native|--export OUTPUT_DIR]' >&2; exit 2 ;;
esac
python3 -B scripts/lean-deps.py --build tests/roadmap/pointer-width
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-pointer-width.XXXXXX")
trap 'rm -rf "$work"' EXIT
# The sources of the workspace `pointer-width`: the fresh translations and the proofs.
modules=$work/modules
gens=()
translate() {  # translate AIR NAMESPACE PREFIX: the fresh translation is the retained one
  local gen=${2//.//}/Gen.lean
  mkdir -p "$(dirname "$modules/$gen")"
  "$translator" "$1" -o "$modules/$gen" --namespace "$2" --prefix "$3"
  cmp "$modules/$gen" "$case_dir/$gen"
  gens+=("$gen")
}
for pair in Wasm32:wasm32-freestanding Wasi:wasm32-wasi X64:x86_64-linux; do
  translate "$case_dir/air/0.16.0/${pair#*:}" "PointerWidth.${pair%%:*}" pointer_width.
done
# Rules.lean: the width-generic fsym rules, `copy4` proved by `fsym` over the three translations (the
# wasm32 theorems carry ORD-06 under memory_model's wasm32 condition, test_memory_model.py).
cp "$case_dir/PointerWidth/Proofs.lean" "$case_dir/PointerWidth/Rules.lean" "$modules/PointerWidth/"
# pointer_width.zig exported by Zig 0.17.1, 0.15.2 and 0.14.1 (exports.json): the same proofs,
# instantiated from the 0.16.0 file (which the T05 wasm-correspondence claims name) one namespace
# deeper.
python3 -B scripts/fixture-exports.py check pointer-width
for v in 0.17.1 0.15.2 0.14.1; do
  V="V${v//./_}"
  for pair in Wasm32:wasm32-freestanding Wasi:wasm32-wasi X64:x86_64-linux; do
    translate "$case_dir/air/$v/pointer_width/${pair#*:}" "PointerWidth.$V.${pair%%:*}" pointer_width.
  done
  python3 -B scripts/fixtures.py instance "$case_dir/PointerWidth/Proofs.lean" \
    --subst "PointerWidth=PointerWidth.$V"
  cp "$case_dir/PointerWidth/$V/Proofs.lean" "$modules/PointerWidth/$V/"
done
# names.zig (`@tagName`, `@errorName`) and c_ints.zig (the C integer types, `isize`, extern
# struct layouts) per Zig version of exports.json and target. The proofs are stated once (0.17.1)
# and instantiated for 0.16.0, 0.15.2 and 0.14.1 (scripts/fixtures.py instance).
for source in names:Names c_ints:CInts; do
  stem=${source%%:*}
  dir=${source#*:}
  for v in 0.17.1 0.16.0 0.15.2 0.14.1; do
    V="V${v//./_}"
    for pair in Wasm32:wasm32-freestanding Wasi:wasm32-wasi X64:x86_64-linux; do
      translate "$case_dir/air/$v/$stem/${pair#*:}" "PointerWidth.$dir.$V.${pair%%:*}" "$stem."
    done
    [ "$V" = V0_17_1 ] || python3 -B scripts/fixtures.py instance \
      "$case_dir/PointerWidth/$dir/V0_17_1/Proofs.lean" --subst "V0_17_1=$V"
    cp "$case_dir/PointerWidth/$dir/$V/Proofs.lean" "$modules/PointerWidth/$dir/$V/"
  done
done
# handles.zig (a `std.Thread` handle in memory) likewise, for the two targets with threads
# (wasm32-freestanding has an empty handle: rejected, test_cli.py).
for v in 0.17.1 0.16.0 0.15.2 0.14.1; do
  V="V${v//./_}"
  for pair in Wasi:wasm32-wasi X64:x86_64-linux; do
    translate "$case_dir/air/$v/handles/${pair#*:}" "PointerWidth.Handles.$V.${pair%%:*}" handles.
  done
  [ "$V" = V0_17_1 ] || python3 -B scripts/fixtures.py instance \
    "$case_dir/PointerWidth/Handles/V0_17_1/Proofs.lean" --subst "V0_17_1=$V"
  cp "$case_dir/PointerWidth/Handles/$V/Proofs.lean" "$modules/PointerWidth/Handles/$V/"
done
# layouts.zig (`extern` structs and unions with natural, under- and over-aligned, zero-sized and
# nested fields) per exported Zig version and target: each translation passes the C layout rule and
# compiles. test_cli.py has the rejections on changed type tables.
for dir in "$case_dir"/air/*/layouts/*; do
  t=$(basename "$dir")
  v=$(basename "$(dirname "$(dirname "$dir")")")
  mkdir -p "$modules/Layouts/V${v//./_}"
  "$translator" "$dir" -o "$modules/Layouts/V${v//./_}/${t//-/_}.lean" --namespace Layouts --prefix layouts.
done
# atomics.zig (atomic ops at both widths) per Zig version of exports.json and target: the model's
# lines (PointerWidth/Atomics/<V>/<T>/Lines.lean, written for 0.17.1 wasm32-freestanding and
# instantiated for the others; 24 scheduler oracles per case) are the native observation of the
# target's width (observed/atomics-<wasm32|x86_64-linux>.txt; `--native` re-observes it).
# vectors.zig (vectors in memory at both widths) likewise: PointerWidth/Vectors/<V>/<T>/Lines.lean
# against observed/vectors-<wasm32|x86_64-linux>.txt. The lane layouts are the 64-bit model's on
# wasm32 too: L09's probe under Node's WASI (vector-layouts/wasm32-wasi-0.17.1.txt; 0.16.0 to
# 0.14.1 print aarch64-macos-ReleaseSafe.txt) except 0.17.1's `f80x2` (rejected, test_cli.py).
# vectors_runtime.zig (runtime-index lane stores, Zig 0.15.2 and 0.14.1) likewise, its Lines.lean
# written for 0.15.2. cptrs.zig (C and allowzero pointers as values at both widths) likewise:
# PointerWidth/CPtrs/<V>/<T>/Lines.lean against observed/cptrs-<wasm32|x86_64-linux>.txt; its
# `#guard`s are the misaligned-address rejections.
# c_char.zig (`c_char` under each C ABI) likewise, also for aarch64-linux (unsigned `c_char`):
# PointerWidth/CChar/<V>/<T>/Lines.lean against observed/c_char-<target>.txt; its `#guard` is the
# overflow of `maxInt(c_char)`.
# Each source: STEM:DIR:WRITTEN-VERSION:VERSIONS:TARGETS (NAMESPACE,TRIPLE-DIR,OBSERVATION).
three="Wasm32,wasm32-freestanding,wasm32 Wasi,wasm32-wasi,wasm32 X64,x86_64-linux,x86_64-linux"
lines=()  # each Lines.lean to run: STEM VERSION TRIPLE-DIR OBSERVATION DIRECTORY
for source in "atomics:Atomics:0.17.1:0.17.1 0.16.0 0.15.2 0.14.1:$three" \
    "vectors:Vectors:0.17.1:0.17.1 0.16.0 0.15.2 0.14.1:$three" \
    "vectors_runtime:VectorsRuntime:0.15.2:0.15.2 0.14.1:$three" \
    "cptrs:CPtrs:0.17.1:0.17.1 0.16.0 0.15.2 0.14.1:$three" \
    "c_char:CChar:0.17.1:0.17.1 0.16.0 0.15.2 0.14.1:$three A64,aarch64-linux,aarch64-linux"; do
  IFS=: read -r stem dir written versions targets <<<"$source"
  W="V${written//./_}"
  for v in $versions; do
    V="V${v//./_}"
    for target in $targets; do
      IFS=, read -r ns t observed <<<"$target"
      translate "$case_dir/air/$v/$stem/$t" "PointerWidth.$dir.$V.$ns" "$stem."
      [ "$V/$ns" = "$W/Wasm32" ] || python3 -B scripts/fixtures.py instance \
        "$case_dir/PointerWidth/$dir/$W/Wasm32/Lines.lean" --subst "$W=$V" --subst "Wasm32=$ns"
      lines+=("$stem $v $t $observed PointerWidth/$dir/$V/$ns")
    done
  done
done

# Every translation and every proof above, elaborated by Lake (scripts/fixtures.py workspace,
# docs/build-cache.md#proof-fixtures): only a module whose trace changed is elaborated again. The
# steps below run against these modules on every run.
python3 -B scripts/fixtures.py workspace pointer-width --src "$modules"
built=$repo_root/tests/roadmap/.lake/workspaces/pointer-width/.lake/build/lib/lean
export LEAN_PATH="$built:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

# Negative: with a 3-byte source the 4-byte `@memcpy` of Rules.lean is provable for no translation
# (elaborated with Lake's native fsym, as Rules.lean itself is).
native_lean=(python3 -B scripts/lean-deps.py --lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then native_lean=("$AIR2LEAN_LEAN"); fi
for t in w32 wasi x64; do
  # Only copy4_$t gets the short source: its line, and no other, must fail.
  sed -e "/theorem copy4_$t /s/(hs : bs.size = 4)/(hs : bs.size = 3)/" "$case_dir/PointerWidth/Rules.lean" \
    > "$work/RulesShort.lean"
  line=$(grep -n "theorem copy4_$t .*bs.size = 3" "$work/RulesShort.lean" | cut -d: -f1)
  [ -n "$line" ] || { echo "pointer-width: no copy4_$t to shorten" >&2; exit 1; }
  if "${native_lean[@]}" "$work/RulesShort.lean" > "$work/rules-short.out" 2>&1; then
    echo "pointer-width: copy4_$t from a 3-byte source was proved" >&2; exit 1
  fi
  errors=$(grep -o "RulesShort.lean:[0-9]*:[0-9]*: error" "$work/rules-short.out" | cut -d: -f2 | sort -u)
  grep -q "RulesShort.lean:[0-9]*:[0-9]*: error: unsolved goals" "$work/rules-short.out" \
    && [ "$(wc -l <<<"$errors" | tr -d ' ')" = 1 ] && [ "$errors" -ge "$line" ] && [ "$errors" -le $((line + 3)) ] \
    || { cat "$work/rules-short.out" >&2; echo "pointer-width: wrong failure of the negative copy4_$t" >&2; exit 1; }
done
# Container layouts: the checker controls.
"${lean_cmd[@]}" --run "$case_dir/LayoutChecker.lean"
# The lines are no modules of the workspace: each file defines `main`, and mutations.py runs it too.
for entry in "${lines[@]}"; do
  read -r stem v t observed dir <<<"$entry"
  "${lean_cmd[@]}" -R "$case_dir" --run "$case_dir/$dir/Lines.lean" > "$work/$stem.txt"
  diff -u "$case_dir/observed/$stem-$observed.txt" "$work/$stem.txt"
  echo "$stem $v $t: the model's $(wc -l < "$work/$stem.txt" | tr -d ' ') lines match the native observation"
done
"${lean_cmd[@]}" --run tests/roadmap/vector-layouts/Model.lean tests/roadmap/vector-layouts/wasm32-wasi-0.17.1.txt --skip f80x2
# Layout, overflow and bounds mutants of the retained translations (mutations.py): each builds,
# and its proofs (PointerWidth.Proofs or PointerWidth.CInts.V0_17_1.Proofs) fail in the theorems
# of the changed fact; the atomics mutants change exactly their cases' lines. Every mutant is
# elaborated on every run, over copies of the clean Gen.olean files.
for gen in "${gens[@]}"; do
  mkdir -p "$work/$(dirname "$gen")"
  cp "$built/${gen%.lean}.olean" "$work/${gen%.lean}.olean"
done
python3 -B "$case_dir/mutations.py" --self-test
python3 -B "$case_dir/mutations.py" run "$work"
python3 "$case_dir/test_cli.py" "$translator"
# ORD-06 on wasm32: qualified for the default-CPU exports, rejected for the `+atomics` export.
python3 -B "$case_dir/test_memory_model.py" "$translator"
# The f80-arithmetic rejection's translator mutants (f80_mutants.py `run`, a translator build per
# mutant, killed by test_cli.py's `check_f80`): here only their anchors.
python3 -B "$case_dir/f80_mutants.py" --self-test
echo 'pointer-width translation, layout, proof and rejection gates passed'
