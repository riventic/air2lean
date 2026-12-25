#!/usr/bin/env bash
# L04 pointer-try lifetimes and native runs (README.md). Lake builds the library TryLifetimes
# (tests/roadmap/lakefile.toml; scripts/fixtures.py, run it under scripts/build-guard.py).
#   check.sh [--check]          translate air/<version>/, air-heap/<version>/ (both with the
#                               translated allocator, the heap union open at its vtable),
#                               air-payloads/<version>/ and
#                               air-width/<version>/bits<N>/ (0.14.1, 0.15.2, 0.16.0, 0.17.1),
#                               compare with TryLifetimes/<version>/ Gen.lean, HeapGen.lean,
#                               PayloadsGen.lean and Bits<N>Gen.lean, check that each version's
#                               proof modules are the 0.17.1 ones with the version (and the width)
#                               renamed, that without its error numbering the heap export is
#                               rejected, build the library, audit the axioms and run each
#                               version's `main`s (32 scheduler oracles; the payload-shape runtime
#                               cases), then build each mutant of mutations.py and require its
#                               module to fail
#   check.sh --native VERSION   with a stock Zig VERSION (AIR2LEAN_ZIG_NATIVE): the tests of
#                               try_pointers.zig, try_aliases.zig, try_lifetimes.zig and
#                               try_payloads.zig, for x86_64-linux-musl, ReleaseSafe and
#                               Debug, and the checks of try_widths.zig under both error limits,
#                               ReleaseSafe, in Docker linux/amd64
#                               (AIR2LEAN_X86_64_RUN overrides the runner; empty: the host)
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/try-pointers/lifetimes
versions=(0.14.1 0.15.2 0.16.0 0.17.1)
case "${1:---check}" in
  --native)
    [ "$#" -eq 2 ] || { echo 'usage: check.sh --native VERSION' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig of that version}"
    work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-try-native.XXXXXX")
    trap 'rm -rf "$work"' EXIT
    run_native() {
      if [ -n "${AIR2LEAN_X86_64_RUN+set}" ]; then
        # shellcheck disable=SC2086
        ${AIR2LEAN_X86_64_RUN} "$1"
      else
        docker run --rm --platform linux/amd64 -v "$work:/w:ro" alpine:3 "/w/$(basename "$1")"
      fi
    }
    for src in tests/roadmap/try-pointers/try_pointers.zig tests/roadmap/try-pointers/try_aliases.zig \
        "$dir/try_lifetimes.zig" "$dir/try_payloads.zig"; do
      for mode in ReleaseSafe Debug; do
        bin="$work/$(basename "$src" .zig)-$mode"
        "$AIR2LEAN_ZIG_NATIVE" test "$src" "-O$mode" -target x86_64-linux-musl --test-no-exec \
          -femit-bin="$bin"
        run_native "$bin"
        echo "$2 x86_64-linux-musl $mode: $(basename "$src") tests pass"
      done
    done
    # Another width of the error code is another compilation. ReleaseSafe only (LLVM): `std`'s Debug
    # start code does not compile under these limits from 0.16.0 on, and the self-hosted x86_64
    # backend, 0.15.2's Debug default, writes a constant error union with a 16-bit code.
    for limit in 1000 100000; do
      bin="$work/try_widths-$limit"
      "$AIR2LEAN_ZIG_NATIVE" build-exe "$dir/try_widths_main.zig" -OReleaseSafe -fllvm -lc \
        -fno-error-tracing --error-limit "$limit" -target x86_64-linux-musl -femit-bin="$bin"
      run_native "$bin"
      echo "$2 x86_64-linux-musl ReleaseSafe --error-limit $limit: try_widths.zig checks pass"
    done
    exit ;;
  --check) [ "$#" -le 1 ] || { echo 'usage: check.sh [--check]' >&2; exit 2; } ;;
  *) echo 'usage: check.sh [--check|--native VERSION]' >&2; exit 2 ;;
esac
# air/<version>: try-pointers/exports.json, pinned by its exports.lock.json.
python3 -B scripts/fixture-exports.py check try-pointers
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-try-lifetimes.XXXXXX")
trap 'rm -rf "$work"' EXIT
modules=() mains=() theorems=()
for v in "${versions[@]}"; do
  t="V${v//./_}"
  # The retained translations are the fresh ones, byte for byte (Lake builds the retained files).
  "$translator" "$dir/air/$v" -o "$work/$t.lean" --namespace "TryLifetimes.$t" \
    --prefix try_lifetimes. --allocator-model translated
  cmp "$work/$t.lean" "$dir/TryLifetimes/$t/Gen.lean"
  "$translator" "$dir/air-payloads/$v" -o "$work/$t.payloads.lean" \
    --namespace "TryLifetimes.$t.Payloads" --prefix try_payloads.
  cmp "$work/$t.payloads.lean" "$dir/TryLifetimes/$t/PayloadsGen.lean"
  heap=(--namespace "TryLifetimes.$t.Heap" --prefix try_lifetimes. --profile abi64-le-v1
    --model-registry tests/roadmap/interfaces/registry-alloc.json --allocator-model translated)
  "$translator" "$dir/air-heap/$v" -o "$work/$t.heap.lean" "${heap[@]}"
  cmp "$work/$t.heap.lean" "$dir/TryLifetimes/$t/HeapGen.lean"
  # `create` and `destroy` view the union as bytes, whose codes only the numbering gives.
  cp -R "$dir/air-heap/$v" "$work/$t.unnumbered"
  rm "$work/$t.unnumbered/error-table.air2lean"
  if "$translator" "$work/$t.unnumbered" -o "$work/$t.unnumbered.lean" "${heap[@]}" \
      > "$work/$t.unnumbered.log" 2>&1; then
    echo "$v: a heap error union was translated without the error numbering" >&2; exit 1
  fi
  grep -q 'a pointer cast exposing symbolic error storage .* requires finalized error ordinals' \
    "$work/$t.unnumbered.log" || { cat "$work/$t.unnumbered.log" >&2; exit 1; }
  # Another `--error-limit`: the code is 10 or 17 bits wide.
  for bits in Bits10 Bits17; do
    "$translator" "$dir/air-width/$v/${bits/B/b}" -o "$work/$t.$bits.lean" \
      --namespace "TryLifetimes.$t.$bits" --prefix try_widths.
    cmp "$work/$t.$bits.lean" "$dir/TryLifetimes/$t/${bits}Gen.lean"
    modules+=("TryLifetimes.$t.$bits")
    for n in writeAlias8_owned writeAlias32_owned writeAliasAny_owned cleanup8_owned \
        resetOnError32_owned payloadBytes32_owned incrementPayload_owned readPayload_shared \
        readPayload_thread writeAlias8_thread writeAlias8_native payloadBytes32_native; do
      theorems+=(--declaration "TryLifetimes.$t.$bits.$n")
    done
  done
  widths=(--subst Bits10=Bits17 --rename Bits10Gen=Bits17Gen)
  [ "$t" = V0_17_1 ] || widths+=(--subst "V0_17_1=$t")
  python3 -B scripts/fixtures.py instance "$dir/TryLifetimes/V0_17_1/Bits10.lean" "${widths[@]}"
  # Every version's modules state the same theorems: the 0.17.1 ones, the version renamed.
  for primary in Lifetimes Payloads HeapUnion HeapPage Bits10; do
    [ "$t" = V0_17_1 ] || python3 -B scripts/fixtures.py instance \
      "$dir/TryLifetimes/V0_17_1/$primary.lean" --subst "V0_17_1=$t"
  done
  modules+=("TryLifetimes.$t.Lifetimes" "TryLifetimes.$t.Payloads"
    "TryLifetimes.$t.HeapUnion" "TryLifetimes.$t.HeapPage")
  mains+=("TryLifetimes.$t.Lifetimes:TryLifetimes.$t.Lifetimes.main"
    "TryLifetimes.$t.Payloads:TryLifetimes.$t.PayloadRules.main")
  theorems+=(--declaration "TryLifetimes.$t.HeapPage.freeOnError_ok"
    --declaration "TryLifetimes.$t.HeapPage.freeOnError_error"
    --declaration "TryLifetimes.$t.HeapPage.readDangling_illegal"
    --declaration "TryLifetimes.$t.HeapPage.readDangling_unsafe"
    --declaration "TryLifetimes.$t.Lifetimes.concurrentWrites_every"
    --declaration "TryLifetimes.$t.Lifetimes.concurrentReads_ok_every"
    --declaration "TryLifetimes.$t.Lifetimes.concurrentReads_error_every"
    --declaration "TryLifetimes.$t.Lifetimes.racingAliases_rejected"
    --declaration "TryLifetimes.$t.Lifetimes.concurrent_complete"
    --declaration "TryLifetimes.$t.HeapUnion.freeOnError_spec"
    --declaration "TryLifetimes.$t.HeapUnion.danglingPayload_spec"
    --declaration "TryLifetimes.$t.PayloadRules.unionPayloadByte_owned"
    --declaration "TryLifetimes.$t.PayloadRules.unionPayloadByte_native"
    --declaration "TryLifetimes.$t.PayloadRules.unionPayloadByte_error"
    --declaration "TryLifetimes.$t.PayloadRules.unionClearCode_native"
    --declaration "TryLifetimes.$t.PayloadRules.unionCodeByte_native"
    --declaration "TryLifetimes.$t.PayloadRules.unionCodeByte_error"
    --declaration "TryLifetimes.$t.PayloadRules.cleanup64_owned"
    --declaration "TryLifetimes.$t.PayloadRules.resetOnErrorPair_owned"
    --declaration "TryLifetimes.$t.PayloadRules.payloadBytes32_owned"
    --declaration "TryLifetimes.$t.PayloadRules.payloadHalves64_owned"
    --declaration "TryLifetimes.$t.PayloadRules.payloadBytes32_native"
    --declaration "TryLifetimes.$t.PayloadRules.payloadHalves64_native"
    --declaration "TryLifetimes.$t.PayloadRules.payloadBytes32_error"
    --declaration "TryLifetimes.$t.PayloadRules.payloadHalves64_error")
done
python3 -B scripts/fixtures.py build TryLifetimes
# Compiled and audited (axioms, sorry, kernel replay), not only run: they are indexed (F2).
python3 -B scripts/fixtures.py audit "${modules[@]}" "${theorems[@]}"
python3 -B scripts/fixtures.py run "$work/out" "${mains[@]}"
# Mutants (mutations.py): each translation builds, and only the module over it fails.
python3 -B "$dir/mutations.py" --self-test
mapfile -t mutants < <(python3 -B "$dir/mutations.py" generate "$work/mutants")
[ "${#mutants[@]}" -gt 0 ] || { echo 'mutations.py generated no mutant' >&2; exit 1; }
for line in "${mutants[@]}"; do
  read -r name module <<< "$line"
  python3 -B scripts/fixtures.py mutant "try-lifetimes-$name" --src "$work/mutants/$name" \
    --fails "$module"
  python3 -B "$dir/mutations.py" kill "$name"
done
for v in "${versions[@]}"; do
  t="V${v//./_}"
  echo "$v: $(cat "$work/out/TryLifetimes.$t.Lifetimes.main.txt")"
  echo "$v: $(cat "$work/out/TryLifetimes.$t.PayloadRules.main.txt")"
done
