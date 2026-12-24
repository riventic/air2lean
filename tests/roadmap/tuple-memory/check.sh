#!/usr/bin/env bash
# Tuples in memory (L07, docs/aggregate-casts.md §Tuples in memory, README.md).
#
#   check.sh [--check]            translate each retained export (0.14.1 0.15.2 0.16.0 0.17.1),
#                                 compare with TupleMemory/<version>/{Gen,Fields}.lean, check that
#                                 each version's Model.lean, Walk.lean and FieldsWalk.lean are the
#                                 0.17.1 ones with the version renamed, build the library TupleMemory
#                                 (tests/roadmap/lakefile.toml: the translations, the kernel
#                                 proofs of the models, `fsym`'s walks of the field accesses and
#                                 RecordShape.lean: struct encodings emitted as `Zig.Enc.record`
#                                 equal the literal instances), audit their axioms, compare
#                                 the lines each model's `main` prints with the recorded
#                                 native outputs expected/<version>-{x86_64,aarch64}.txt,
#                                 reject every wrong model of expected/wrong.txt by that comparison,
#                                 and run test_cli.py (the checker's rejections)
#   check.sh --native VERSION     build native.zig with a stock Zig VERSION (AIR2LEAN_ZIG_NATIVE)
#                                 for x86_64-linux-musl and aarch64-linux-musl (ReleaseSafe and
#                                 Debug), run them (Docker linux/amd64 and linux/arm64, unless
#                                 AIR2LEAN_X86_64_RUN / AIR2LEAN_AARCH64_RUN is set; empty: the
#                                 host), and compare with expected/VERSION-<arch>.txt
#
# The exports are declared in exports.json and pinned by exports.lock.json
# (scripts/fixture-exports.py check|verify|export tuple-memory; the default run checks the lock).
# Needs a built translator; Lake builds the library with what it imports (scripts/fixtures.py;
# run it under scripts/build-guard.py).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/tuple-memory
versions=(0.14.1 0.15.2 0.16.0 0.17.1)
arches=(x86_64:amd64 aarch64:arm64)

# `model` against `native`: equal lines.
compare() {
  python3 - "$1" "$2" <<'PY'
import sys
model, native = (open(p).read().splitlines() for p in sys.argv[1:3])
ok = len(model) == len(native)
for m, n in zip(model, native):
    if m != n:
        print(f"model {m!r} != native {n!r}", file=sys.stderr); ok = False
if not ok:
    sys.exit(f"{sys.argv[1]} does not match {sys.argv[2]}")
PY
}

# Negative control (`wrong_models_rejected MODEL NATIVE`): every wrong result of
# expected/wrong.txt (`name: value`, `#` comments) put in place of MODEL's line of that name must
# make `compare` fail against NATIVE. Each name is a designated mutant of
# assurance/mutation-map.json (L07).
wrong_models_rejected() {
  local wrong name count=0 killed=()
  while IFS= read -r wrong; do
    wrong=${wrong%%#*}
    wrong=${wrong%"${wrong##*[![:space:]]}"}
    name=${wrong%%: *}
    [ -n "$wrong" ] && grep -q "^$name: " "$1" || continue
    awk -v n="$name: " -v w="$wrong" 'index($0, n) == 1 { print w; next } { print }' "$1" > "$1.wrong"
    if compare "$1.wrong" "$2" 2>/dev/null; then
      echo "the wrong model '$wrong' matches $2" >&2; return 1
    fi
    count=$((count + 1))
    case " ${killed[*]-} " in *" $name "*) echo "expected/wrong.txt has two lines for $name" >&2; return 1 ;; esac
    killed+=("$name")
  done < "$dir/expected/wrong.txt"
  [ "$count" -gt 0 ] || { echo "no wrong model of expected/wrong.txt applies to $2" >&2; return 1; }
  python3 -B scripts/mutation_kill_log.py --check "$dir/check.sh" "$dir/expected/wrong.txt" "${killed[@]}"
  echo "$count wrong models rejected by the comparison with $(basename "$2")"
}

case "${1:---check}" in
  --native)
    [ "$#" -eq 2 ] || { echo 'usage: check.sh --native VERSION' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig of that version}"
    work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-tuple-memory.XXXXXX")
    trap 'rm -rf "$work"' EXIT
    for entry in "${arches[@]}"; do
      IFS=: read -r arch platform <<<"$entry"
      for mode in ReleaseSafe Debug; do
        exe="native-$arch-$mode"
        "$AIR2LEAN_ZIG_NATIVE" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -target "$arch-linux-musl" \
          -femit-bin="$work/$exe" "$dir/native.zig"
        runner_var="AIR2LEAN_$(tr '[:lower:]' '[:upper:]' <<<"$arch")_RUN"
        if [ -n "${!runner_var+set}" ]; then
          # shellcheck disable=SC2086
          ${!runner_var} "$work/$exe" > "$work/$exe.txt" 2>&1 ||
            { echo "native $arch-linux-musl $mode ($2) failed:" >&2; cat "$work/$exe.txt" >&2; exit 1; }
        else
          docker run --rm --cpus 2 --platform "linux/$platform" -v "$work:/w:ro" alpine:3 \
            sh -c "/w/$exe 2>&1" > "$work/$exe.txt"
        fi
        cmp "$dir/expected/$2-$arch.txt" "$work/$exe.txt" ||
          { echo "native $arch-linux-musl $mode ($2) differs from expected/$2-$arch.txt" >&2; exit 1; }
        echo "native $arch-linux-musl $mode ($2) matches expected/$2-$arch.txt"
      done
    done
    exit ;;
  --check) [ "$#" -le 1 ] || { echo 'usage: check.sh [--check]' >&2; exit 2; } ;;
  *) echo 'usage: check.sh [--check|--native VERSION]' >&2; exit 2 ;;
esac
python3 -B scripts/fixture-exports.py check tuple-memory
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-tuple-memory.XXXXXX")
trap 'rm -rf "$work"' EXIT
models=() mains=() theorems=()
for v in "${versions[@]}"; do
  t="V${v//./_}"
  # The retained translation is the fresh one, byte for byte (Lake builds the retained file).
  "$translator" "$dir/air/$v/tuple_memory" -o "$work/$t.lean" --namespace "TupleMemory.$t" \
    --prefix tuple_memory.
  cmp "$work/$t.lean" "$dir/TupleMemory/$t/Gen.lean"
  "$translator" "$dir/air/$v/tuple_fields" -o "$work/$t-Fields.lean" \
    --namespace "TupleMemory.$t.Fields" --prefix tuple_fields.
  cmp "$work/$t-Fields.lean" "$dir/TupleMemory/$t/Fields.lean"
  # Every version's model and field walks state the same theorems: the 0.17.1 ones, the version renamed.
  if [ "$t" != V0_17_1 ]; then
    for m in Model Walk FieldsWalk; do
      python3 -B scripts/fixtures.py instance "$dir/TupleMemory/V0_17_1/$m.lean" --subst "V0_17_1=$t"
    done
  fi
  models+=("TupleMemory.$t.Model" "TupleMemory.$t.Walk" "TupleMemory.$t.FieldsWalk")
  for s in sumPtr fieldPtr nested inStruct; do theorems+=(--declaration "TupleMemory.$t.Walk.${s}_sep"); done
  for s in comptimeTuple comptimeFieldPtr comptimeStruct coerceUnion coerceOptional coerceTuple coercePayload; do
    theorems+=(--declaration "TupleMemory.$t.FieldsWalk.${s}_sep")
  done
  theorems+=(--declaration "TupleMemory.$t.FieldsWalk.lacking_not_readsBack")
  mains+=("TupleMemory.$t.Model:TupleMemory.$t.Model.main")
  theorems+=(--declaration "TupleMemory.$t.Model.byteAt_order" --declaration "TupleMemory.$t.Model.t3_lawful")
done
# Struct encodings emitted as `Zig.Enc.record` equal the literal instances (RecordShape.lean).
models+=(TupleMemory.RecordShape)
for s in waitGroup tally holder box; do theorems+=(--declaration "TupleMemory.RecordShape.${s}_shape"); done
python3 -B scripts/fixtures.py build TupleMemory
python3 -B scripts/fixtures.py audit "${models[@]}" "${theorems[@]}"
# A translation whose record reads `Holder`'s fields at each other's offsets builds, and
# RecordShape.lean fails on it.
mut="$work/mutants/record-offsets"
mkdir -p "$mut/TupleMemory/V0_17_1"
sed 's#(Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 #(Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 8 #' \
  "$dir/TupleMemory/V0_17_1/Gen.lean" > "$mut/TupleMemory/V0_17_1/Gen.lean"
if cmp -s "$dir/TupleMemory/V0_17_1/Gen.lean" "$mut/TupleMemory/V0_17_1/Gen.lean"; then
  echo 'the record-offsets mutation did not apply' >&2; exit 1
fi
cp "$dir/TupleMemory/RecordShape.lean" "$mut/TupleMemory/"
python3 -B scripts/fixtures.py mutant tuple-memory-record-offsets --src "$mut" \
  --fails TupleMemory.RecordShape
python3 -B scripts/mutation_kill_log.py --check "$dir/check.sh" "$dir/check.sh" \
  tuple-memory-record-offsets
python3 -B scripts/fixtures.py run "$work/lines" "${mains[@]}"
for v in "${versions[@]}"; do
  lines="$work/lines/TupleMemory.V${v//./_}.Model.main.txt"
  for entry in "${arches[@]}"; do
    compare "$lines" "$dir/expected/$v-${entry%%:*}.txt"
    cp "$lines" "$work/model.txt"
    wrong_models_rejected "$work/model.txt" "$dir/expected/$v-${entry%%:*}.txt"
  done
  echo "$v: translation, kernel proofs and $(wc -l < "$lines" | tr -d ' ') model lines match x86_64 and aarch64"
done
# A zero-bit tuple field: a runtime field at offset 0 from 0.16, a comptime field before (no
# component of the value).
for v in "${versions[@]}"; do
  out="$work/zero-$v.lean"
  "$translator" "$dir/air/$v/zero_bit" -o "$out" --namespace Z --prefix zero_bit.
  case $v in
    0.14.*|0.15.*) want='Zig.Enc (BitVec 8 × BitVec 16) := Zig.Enc.tupleCons 0 .*Zig.Enc.tupleLast 4 2 2' ;;
    *) want='Zig.Enc.tupleCons 0 .*Zig.Enc.tupleCons 0 .*Zig.Enc.tupleLast 4 2 2' ;;
  esac
  grep -q "$want" "$out" || { echo "$v zero_bit.zig: no tuple dictionary '$want'" >&2; exit 1; }
  echo "$v zero_bit.zig: translated ($want)"
done
# A zero-bit field with the largest alignment (docs/upstream/tuple-size-alignment.md): from 0.16
# the export's size 1 is not a multiple of its alignment 8 (rejected); before, the `[0]u64` field
# is a comptime field and the tuple its `u8`.
for v in "${versions[@]}"; do
  out="$work/za-$v.lean"
  case $v in
    0.14.*|0.15.*)
      "$translator" "$dir/air/$v/zero_align" -o "$out" --namespace Z --prefix zero_align.
      echo "$v zero_align.zig: translated"
      continue ;;
  esac
  want='is not the tuple rule: its size 1 is not a multiple of its alignment 8'
  if "$translator" "$dir/air/$v/zero_align" -o "$out" --namespace Z --prefix zero_align. 2> "$work/za-$v.err"; then
    echo "$v zero_align.zig: translated, expected the rejection: $want" >&2; exit 1
  fi
  grep -qF "$want" "$work/za-$v.err" || { cat "$work/za-$v.err" >&2; exit 1; }
  echo "$v zero_align.zig: rejected ($want)"
done
python3 -B "$dir/test_cli.py" "$translator"
echo 'tuple-memory translation, proof, native-agreement and rejection gates passed'
