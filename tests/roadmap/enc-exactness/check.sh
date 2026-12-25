#!/usr/bin/env bash
# Encode/decode exactness (docs/architecture-audit/enc-exactness.md, README.md).
#
#   check.sh [--check]            translate each retained export (0.14.1 0.15.2 0.16.0 0.17.1) of
#                                 enc_exactness.zig, opaque_bytes.zig and union_padding.zig,
#                                 compare with EncExactness/<version>/{Gen,Opaque,UnionPadding}.lean,
#                                 check that each version's Model.lean is the 0.17.1 one with the version renamed,
#                                 build the library EncExactness (tests/roadmap/lakefile.toml: the
#                                 translations, the kernel proofs of the models and of
#                                 EncExactness/Rows.lean), audit their axioms, and compare each
#                                 model's lines with the recorded LLVM native outputs
#                                 expected/<version>-{x86_64,aarch64,aarch64-macos}-ReleaseSafe.txt,
#                                 -x86_64-Debug-llvm.txt and -{aarch64,aarch64-macos}-Debug.txt;
#                                 opt_error.zig (BUG-3): rejected for 0.17.1 (LLVM), translated with
#                                 kernel-checked results equal to expected/opt-error-* up to 0.16.0
#   check.sh --native VERSION     build native.zig with a stock Zig VERSION (AIR2LEAN_ZIG_NATIVE)
#                                 for x86_64-linux-musl and aarch64-linux-musl (ReleaseSafe and
#                                 Debug), run them (Docker linux/amd64 and linux/arm64, unless
#                                 AIR2LEAN_X86_64_RUN / AIR2LEAN_AARCH64_RUN is set; empty: the
#                                 host), and compare with expected/VERSION-<arch>-<mode>.txt; on an
#                                 aarch64-macos host also for aarch64-macos, run on the host
#                                 (Debug x86_64 from 0.15.2 is the self-hosted backend; the
#                                 exports are LLVM, so those lines are the native evidence for
#                                 `Dialect.intExtOrder?` on that backend)
#
# The exports are declared in exports.json and pinned by exports.lock.json
# (scripts/fixture-exports.py check|verify|export enc-exactness; the default run checks the lock).
# A model line `unspecified` matches any native value. Needs a built translator; Lake builds the
# library with what it imports (scripts/fixtures.py; run it under scripts/build-guard.py).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/enc-exactness
versions=(0.14.1 0.15.2 0.16.0 0.17.1)
arches=(x86_64:amd64 aarch64:arm64)

# `model` against `native`: equal lines, except that `unspecified` matches any value.
compare() {
  python3 - "$1" "$2" <<'PY'
import sys
model, native = (open(p).read().splitlines() for p in sys.argv[1:3])
ok = len(model) == len(native)
for m, n in zip(model, native):
    mn, _, mv = m.partition(": ")
    nn, _, nv = n.partition(": ")
    if mn != nn or (mv != "unspecified" and mv != nv):
        print(f"model {m!r} != native {n!r}", file=sys.stderr); ok = False
if not ok:
    sys.exit(f"{sys.argv[1]} does not match {sys.argv[2]}")
PY
}

# The AIR files of `$1` written to `$2` under another profile: `legacy` (schema 11, no profile) or
# the backend `$3`.
relabel() {
  python3 - "$1" "$2" "$3" <<'PY'
import json, pathlib, sys
source, out, relabel = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3]
out.mkdir()
for path in source.glob("*.json"):
    doc = json.loads(path.read_text())
    if relabel == "legacy":
        del doc["profile"]
        doc["schema"] = 11
    else:
        doc["profile"]["backend"] = relabel
    (out / path.name).write_text(json.dumps(doc))
PY
}

# Builds `opt_error_native.zig` (mode `$3`, target arch `$2`) to the object `$4` with the stock
# compiler of version `$1`. Status 0: built. Status 3: the compiler itself died of SIGSEGV on a `?E`
# in memory at the padded error width, confirmed on a two-line reproducer next to a control that
# builds: the undefined behaviour of docs/upstream/optional-error-padded-store.md (`Type.intInfo`
# is `unreachable` in `FuncGen.store`/`load` of the 0.17.1 LLVM backend; a release compiler goes
# on with a sign extension on some hosts and crashes on others, e.g. x86_64-linux), so no native
# output exists on this host and the expected file is the evidence of a host that went on. Any
# other failure fails the check.
opt_error_object() {
  local status=0 flags=(-fno-error-tracing --error-limit 63)
  "$AIR2LEAN_ZIG_NATIVE" build-obj "-O$3" -target "$2-linux-musl" "${flags[@]}" \
    -femit-bin="$4" "$dir/opt_error_native.zig" || status=$?
  [ "$status" -ne 0 ] || return 0
  if [ "$1" = 0.17.1 ] && [ "$status" -eq 139 ]; then
    local probe="$work/crash-probe" control=0 repro=0
    mkdir -p "$probe"
    echo 'export fn f(p: *anyerror) bool { return p.* == error.A; }' > "$probe/control.zig"
    echo 'export fn f(p: *?anyerror) bool { return p.* == null; }' > "$probe/repro.zig"
    "$AIR2LEAN_ZIG_NATIVE" build-obj "-O$3" -target "$2-linux-musl" "${flags[@]}" \
      -femit-bin="$probe/control.o" "$probe/control.zig" || control=$?
    "$AIR2LEAN_ZIG_NATIVE" build-obj "-O$3" -target "$2-linux-musl" "${flags[@]}" \
      -femit-bin="$probe/repro.o" "$probe/repro.zig" || repro=$?
    if [ "$control" -eq 0 ] && [ "$repro" -eq 139 ]; then
      echo "native opt_error $2-linux-musl $3 ($1): the stock compiler crashes on a ?E in memory" \
        "(docs/upstream/optional-error-padded-store.md); no native output on this host" >&2
      return 3
    fi
  fi
  echo "native opt_error $2-linux-musl $3 ($1): the stock compiler failed with status $status" >&2
  return "$status"
}

case "${1:---check}" in
  --native)
    [ "$#" -eq 2 ] || { echo 'usage: check.sh --native VERSION' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig of that version}"
    work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-enc-exactness.XXXXXX")
    trap 'rm -rf "$work"' EXIT
    # x86_64-linux under Rosetta (docs/rosetta.md): AIR2LEAN_ROSETTA_LINK_FLAGS. On a Mac the
    # binary runs in Docker's linux/amd64, under Rosetta (as scripts/build-mode-docker.sh).
    [ "$(uname -s)" != Darwin ] || export AIR2LEAN_ROSETTA=${AIR2LEAN_ROSETTA:-1}
    source scripts/rosetta.sh
    for entry in "${arches[@]}"; do
      IFS=: read -r arch platform <<<"$entry"
      flags=""
      [ "$arch" != x86_64 ] || flags=${AIR2LEAN_ROSETTA_LINK_FLAGS:-}
      modes=(ReleaseSafe Debug)
      # x86_64 Debug from 0.15.2 is the self-hosted backend: LLVM's Debug code is a row of its own.
      [ "$arch" != x86_64 ] || modes+=(Debug-llvm)
      for mode in "${modes[@]}"; do
        backend=""
        [ "$mode" != Debug-llvm ] || backend=-fllvm
        exe="native-$arch-$mode"
        # shellcheck disable=SC2086
        "$AIR2LEAN_ZIG_NATIVE" build-exe "-O${mode%-llvm}" $backend -target "$arch-linux-musl" $flags \
          -femit-bin="$work/$exe" "$dir/native.zig"
        runner_var="AIR2LEAN_$(tr '[:lower:]' '[:upper:]' <<<"$arch")_RUN"
        if [ -n "${!runner_var+set}" ]; then
          # shellcheck disable=SC2086
          ${!runner_var} "$work/$exe" 2> "$work/$exe.txt"
        else
          docker run --rm --platform "linux/$platform" -v "$work:/w:ro" alpine:3 \
            sh -c "/w/$exe 2>&1" > "$work/$exe.txt"
        fi
        cmp "$dir/expected/$2-$arch-$mode.txt" "$work/$exe.txt" ||
          { echo "native $arch-linux-musl $mode ($2) differs from expected/$2-$arch-$mode.txt" >&2; exit 1; }
        echo "native $arch-linux-musl $mode ($2) matches expected/$2-$arch-$mode.txt"
        [ "$mode" != Debug-llvm ] || continue
        # opt_error.zig at a 6-bit error width: an object (std's start code does not compile at
        # that width) linked with a C main.
        exe="opt-error-$arch-$mode"
        built=0
        opt_error_object "$2" "$arch" "$mode" "$work/$exe.o" || built=$?
        if [ "$built" -eq 3 ]; then
          echo "native opt_error $arch-linux-musl $mode ($2): compiler crash, the recorded expected/opt-error-$2-$arch-$mode.txt is not rechecked on this host"
          continue
        fi
        [ "$built" -eq 0 ] || exit "$built"
        "$AIR2LEAN_ZIG_NATIVE" cc -target "$arch-linux-musl" "$dir/opt_error_main.c" "$work/$exe.o" \
          -o "$work/$exe"
        if [ -n "${!runner_var+set}" ]; then
          # shellcheck disable=SC2086
          ${!runner_var} "$work/$exe" 2> "$work/$exe.txt"
        else
          docker run --rm --platform "linux/$platform" -v "$work:/w:ro" alpine:3 \
            sh -c "/w/$exe 2>&1" > "$work/$exe.txt"
        fi
        cmp "$dir/expected/opt-error-$2-$arch-$mode.txt" "$work/$exe.txt" ||
          { echo "native opt_error $arch-linux-musl $mode ($2) differs from expected/opt-error-$2-$arch-$mode.txt" >&2; exit 1; }
        echo "native opt_error $arch-linux-musl $mode ($2) matches expected/opt-error-$2-$arch-$mode.txt"
      done
    done
    # aarch64-macos on the host, at macOS 15.0 (0.14.1 and 0.15.2 link no newer SDK). Elsewhere
    # (CI's Linux runners) expected/VERSION-aarch64-macos-*.txt stay the dev Mac's observation.
    if [ "$(uname -sm)" != "Darwin arm64" ]; then
      echo "native aarch64-macos ($2): not an aarch64-macos host, the recorded rows are not rerun"
      exit
    fi
    for mode in ReleaseSafe Debug; do
      exe="native-aarch64-macos-$mode"
      "$AIR2LEAN_ZIG_NATIVE" build-exe "-O$mode" -target aarch64-macos.15.0 \
        -femit-bin="$work/$exe" "$dir/native.zig"
      "$work/$exe" 2> "$work/$exe.txt"
      cmp "$dir/expected/$2-aarch64-macos-$mode.txt" "$work/$exe.txt" ||
        { echo "native aarch64-macos $mode ($2) differs from expected/$2-aarch64-macos-$mode.txt" >&2; exit 1; }
      echo "native aarch64-macos $mode ($2) matches expected/$2-aarch64-macos-$mode.txt"
    done
    exit ;;
  --check) [ "$#" -le 1 ] || { echo 'usage: check.sh [--check]' >&2; exit 2; } ;;
  *) echo 'usage: check.sh [--check|--native VERSION]' >&2; exit 2 ;;
esac
python3 -B scripts/fixture-exports.py check enc-exactness
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-enc-exactness.XXXXXX")
trap 'rm -rf "$work"' EXIT
primary="$dir/EncExactness/V0_17_1/Model.lean"
opt_primary="$dir/EncExactness/V0_16_0/OptErrorModel.lean"
modules=(EncExactness.Rows) mains=() theorems=()
for v in "${versions[@]}"; do
  t="V${v//./_}"
  w="$work/$v"
  mkdir -p "$w"
  # The retained translations are the fresh ones, byte for byte (Lake builds the retained files).
  "$translator" "$dir/air/$v/enc_exactness" -o "$w/Gen.lean" --namespace "EncExactness.$t" --prefix enc_exactness.
  cmp "$w/Gen.lean" "$dir/EncExactness/$t/Gen.lean"
  # An allocator's `vtable` word (docs/architecture-audit/model-handle-bytes.md): an address, read as
  # no value.
  "$translator" "$dir/air/$v/opaque_bytes" -o "$w/Opaque.lean" \
    --namespace "EncExactness.$t.Opaque" --prefix opaque_bytes. --allocator-model translated
  cmp "$w/Opaque.lean" "$dir/EncExactness/$t/Opaque.lean"
  # Packed unions whose fields have padding bits (BUG-4).
  "$translator" "$dir/air/$v/union_padding" -o "$w/UnionPadding.lean" \
    --namespace "EncExactness.$t.UnionPadding" --prefix union_padding.
  cmp "$w/UnionPadding.lean" "$dir/EncExactness/$t/UnionPadding.lean"
  # Every version's model states the same theorems: the 0.17.1 one, the version renamed.
  [ "$t" = V0_17_1 ] || python3 -B scripts/fixtures.py instance "$primary" --subst "V0_17_1=$t"
  modules+=("EncExactness.$t.Model")
  mains+=("EncExactness.$t.Model:EncExactness.$t.Model.main")
  theorems+=(--declaration "EncExactness.$t.Model.i24RoundTrip_exact"
             --declaration "EncExactness.$t.Model.boolByte_stored"
             --declaration "EncExactness.$t.Model.boolOfU8_one"
             --declaration "EncExactness.$t.Model.boolOfBitStore_unspecified"
             --declaration "EncExactness.$t.Model.allocatorWord_unspecified"
             --declaration "EncExactness.$t.Model.initThenUnsigned24_stored"
             --declaration "EncExactness.$t.Model.sameField24_exact"
             --declaration "EncExactness.$t.Model.wholeCast24_exact"
             --declaration "EncExactness.$t.Model.signedThenUnsigned32_exact")
  # `?E` and `E!void` in memory at a 6-bit error width (row `?E` of the audit): translated up to
  # 0.16.0 and rejected for 0.17.1 with the LLVM backend (`checkErrIntStorage`). The same 0.17.1 AIR
  # relabelled to the self-hosted x86_64 backend is not under that rule, but its 1-byte error code is
  # outside the subset there (`checkErrorWidth`; build-modes/stage2_rules.py has both at 10 bits).
  if [ "$t" = V0_17_1 ]; then
    if "$translator" "$dir/air/$v/opt_error" -o "$w/OptError.lean" --namespace X \
        --prefix opt_error. 2> "$w/opt_error.err"; then
      echo "$v: opt_error.zig (a ?E in memory at a 6-bit error width) translated" >&2; exit 1
    fi
    grep -q 'with a zero-bit `T` in memory' "$w/opt_error.err" || { cat "$w/opt_error.err" >&2; exit 1; }
    relabel "$dir/air/$v/opt_error" "$w/opt_error_x86" stage2_x86_64
    if "$translator" "$w/opt_error_x86" -o "$w/OptErrorX86.lean" --namespace X --prefix opt_error. \
        --allow-unqualified-build-mode 2> "$w/opt_error_x86.err"; then
      echo "$v: opt_error.zig (a 1-byte error code on stage2_x86_64) translated" >&2; exit 1
    fi
    grep -q 'at a 6-bit error width .* with backend stage2_x86_64' "$w/opt_error_x86.err" ||
      { cat "$w/opt_error_x86.err" >&2; exit 1; }
  else
    "$translator" "$dir/air/$v/opt_error" -o "$w/OptError.lean" \
      --namespace "EncExactness.$t.OptError" --prefix opt_error.
    cmp "$w/OptError.lean" "$dir/EncExactness/$t/OptError.lean"
    [ "$t" = V0_16_0 ] || python3 -B scripts/fixtures.py instance "$opt_primary" --subst "V0_16_0=$t"
    modules+=("EncExactness.$t.OptErrorModel")
    mains+=("EncExactness.$t.OptErrorModel:EncExactness.$t.OptErrorModel.main")
    theorems+=(--declaration "EncExactness.$t.OptErrorModel.sameOptAndErr_true"
               --declaration "EncExactness.$t.OptErrorModel.unionRoundTrip_true")
  fi
done
# The library: the translations, the models and the version-independent regression rows
# (EncExactness/Rows.lean: one row per value kind, exact round trip and foreign bytes).
python3 -B scripts/fixtures.py build EncExactness
# Compiled and audited (axioms, sorry, kernel replay), not only run: they are indexed (F2).
python3 -B scripts/fixtures.py audit "${modules[@]}" "${theorems[@]}" \
  --declaration EncRows.row_f32_exact --declaration EncRows.row_f80_padding \
  --declaration EncRows.row_bool_loose_set --declaration EncRows.row_bool_loose_part
python3 -B scripts/fixtures.py run "$work/lines" "${mains[@]}"
for v in "${versions[@]}"; do
  w="$work/$v"
  lines="$work/lines/EncExactness.V${v//./_}.Model.main.txt"
  # The model's lines against the retained native observations of the three targets.
  for target in "${arches[@]%%:*}" aarch64-macos; do
    compare "$lines" "$dir/expected/$v-$target-ReleaseSafe.txt"
  done
  # LLVM's Debug code too: a poison read shows its padding there (x86_64, union_padding.zig).
  for row in x86_64-Debug-llvm aarch64-Debug aarch64-macos-Debug; do
    compare "$lines" "$dir/expected/$v-$row.txt"
  done
  echo "$v: translation, kernel proofs and $(wc -l < "$lines" | tr -d ' ') model lines match x86_64-linux, aarch64-linux and aarch64-macos"
  opt_lines="$work/lines/EncExactness.V${v//./_}.OptErrorModel.main.txt"
  for entry in "${arches[@]}"; do
    native="$dir/expected/opt-error-$v-${entry%%:*}-ReleaseSafe.txt"
    if [ "$v" = 0.17.1 ]; then
      # The counterexample of the rejection: native code compares a sign-extended `?E` byte
      # with a zero-extended `E` byte where the older versions' model reads equal errors.
      grep -qx 'sameOptAndErr: 0x0' "$native" ||
        { echo "$native no longer records the 0.17.1 counterexample" >&2; exit 1; }
    else
      compare "$opt_lines" "$native"
    fi
  done
  # The same AIR under a profile whose backend has no known padding encoding (`Dialect.intPadding`
  # `unknown`): a legacy profile (no backend) and a backend other than LLVM and self-hosted
  # x86_64. Both reject the integers with padding bits in memory instead of guessing an encoding.
  for label in legacy stage2_aarch64; do
    relabel "$dir/air/$v/enc_exactness" "$w/$label" "$label"
    args=(--profile legacy-abi64-le)
    [ "$label" = legacy ] || args=(--allow-unqualified-build-mode)
    if "$translator" "$w/$label" -o "$w/$label.lean" --namespace EncExactness \
        --prefix enc_exactness. "${args[@]}" 2> "$w/$label.err"; then
      echo "$v: the $label profile translated integers with padding bits" >&2; exit 1
    fi
    grep -q 'an integer with padding bits in memory' "$w/$label.err" ||
      { cat "$w/$label.err" >&2; exit 1; }
  done
  echo "$v: a legacy profile and an unknown backend reject integers with padding bits in memory"
done
echo 'enc-exactness translation, proof and native-agreement gates passed'
