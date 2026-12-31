#!/usr/bin/env bash
# Illegal-behaviour gate (docs/illegal-behavior.md). Every compiler invocation runs sequentially.
#   - translates the retained 0.16.0 AIR of ib.zig (air/) and compares it with Gen.lean;
#   - translates each probe.zig function alone (probe-air/) and checks expected.json;
#   - runs Runtime.lean (runtime ops) and Cases.lean (generated functions) and the
#     emitter-output mutants of mutations.py, each of which Cases.lean must reject.
# The AIR (air/, probe-air/, for-air/, align-air/, fnalign-air/<version>/<target>/, shift-air/, operand-air/<version>/, sentinel-air/<version>/,
# parent-air/<version>/, tuple-air/, copylen-air/<version>/, move-air/<version>/ and slicelen-air/<version>/) is declared in exports.json and pinned by
# exports.lock.json (checked here; scripts/fixture-exports.py verify illegal-behavior re-exports it).
# Optional: AIR2LEAN_ZIG=stock 0.16.0 zig reruns native.zig in ReleaseSafe and ReleaseFast and compares
# its rows with native/<mode>.txt, and sentinels_native.zig with native/sentinels.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
python3 -B scripts/lean-deps.py --build tests/roadmap/illegal-behavior
here=tests/roadmap/illegal-behavior
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-illegal.XXXXXX")
trap 'rm -rf "$work"' EXIT
lake build ZigLean Air2Lean air2lean

python3 -B scripts/fixture-exports.py check illegal-behavior

lake exe air2lean "$here/air" -o "$work/Gen.lean" --namespace IllegalBehavior --prefix ib.
cmp "$work/Gen.lean" "$here/Gen.lean"
python3 -B "$here/probes.py" "$repo_root/.lake/build/bin/air2lean"

lake env lean --run "$here/Runtime.lean"
lake env lean --run "$here/SafetyCheck.lean"
lake env lean -R "$work" -o "$work/Gen.olean" "$work/Gen.lean"
LEAN_PATH="$work:$(lake env printenv LEAN_PATH)" lake env lean -R "$work" --run "$here/Cases.lean"

# `@alignCast` with runtime safety off (aligncast.zig, row 20), every supported version: each
# translation gives `.illegal` for a misaligned operand in every cast shape (AlignCases.lean).
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  lake exe air2lean "$here/align-air/$version" -o "$work/Align-$version.lean" --namespace AlignCast \
    --prefix aligncast.
  cat "$here/AlignCases.lean" >> "$work/Align-$version.lean"
  lake env lean --run "$work/Align-$version.lean"
done

# Casts to a pointer to a function (fnalign.zig, row 20), every supported version, at each target
# with its function alignment (FnAlignCases.lean): `.illegal` for a misaligned address. The mutant
# without the check must fail those cases where functions have an alignment. A profile without a
# known function alignment (a legacy one) rejects every such cast.
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  for run in aarch64-linux:4 mips64-linux:8 s390x-linux:2 x86_64-linux:1; do
    IFS=: read -r target align <<< "$run"
    name=$version-$target
    lake exe air2lean "$here/fnalign-air/$version/$target" -o "$work/FnAlign-$name.lean" --namespace FnAlign \
      --prefix fnalign.
    cat "$work/FnAlign-$name.lean" "$here/FnAlignCases.lean" > "$work/FnAlignCases-$name.lean"
    lake env lean --run "$work/FnAlignCases-$name.lean" "$align"
    [ "$align" != 1 ] || continue
    mutant=fn-align-unchecked
    python3 -B "$here/mutations.py" "$work/FnAlign-$name.lean" "$work/m-FnAlign-$name" "$mutant"
    cat "$work/m-FnAlign-$name/$mutant/Gen.lean" "$here/FnAlignCases.lean" > "$work/m-FnAlignCases.lean"
    if lake env lean --run "$work/m-FnAlignCases.lean" "$align" > "$work/m.log" 2>&1 ||
        ! grep -q "^uncaught exception: illegal-behavior case ptrToFn at" "$work/m.log"; then
      echo "mutant $mutant survived ($name)" >&2; cat "$work/m.log" >&2; exit 1
    fi
    echo "mutant $mutant killed ($name)"
    [ "$name" != 0.17.1-aarch64-linux ] ||
      python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutations.py" "$mutant"
  done
done
for fn in ptrToFn optToFn optToOptFn intToFn intToOptFn raiseFn; do
  rm -rf "$work/legacy" && mkdir "$work/legacy"
  python3 -B -c 'import json, sys
j = json.load(open(sys.argv[1]))
del j["profile"]
j["schema"] = 11
json.dump(j, open(sys.argv[2], "w"))' "$here/fnalign-air/0.17.1/aarch64-linux/fnalign.$fn.json" "$work/legacy/$fn.json"
  if lake exe air2lean "$work/legacy" -o "$work/Legacy.lean" --namespace FnAlign --prefix fnalign. \
      --profile legacy-abi64-le > "$work/legacy.log" 2>&1 ||
      ! grep -q 'a cast to a pointer to a function is outside the subset' "$work/legacy.log"; then
    echo "$fn with a legacy profile is not rejected" >&2; cat "$work/legacy.log" >&2; exit 1
  fi
done

# Shifts of a 24-bit integer with Sema's shift-amount check on some paths only (shiftguard.zig,
# row 14), every supported version: a shift is total only where its own check guards it, and
# every other one gives `.illegal` for an amount of 24 or more (ShiftCases.lean).
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  lake exe air2lean "$here/shift-air/$version" -o "$work/Shift-$version.lean" --namespace ShiftGuard \
    --prefix shiftguard.
  cat "$here/ShiftCases.lean" >> "$work/Shift-$version.lean"
  lake env lean --run "$work/Shift-$version.lean"
done
# Hand-made AIR: a signed or wider shift amount is rejected, and a check that is not next to its
# `>>` does not guard it.
python3 -B "$here/shift_cli.py" "$repo_root/.lake/build/bin/air2lean"
# Hand-made AIR: value ops whose operands or result disagree in type are rejected (operands.zig,
# docs/input-validation.md §Operand agreement), every supported version.
python3 -B "$here/operand_cli.py" "$repo_root/.lake/build/bin/air2lean"
# Arrays with a sentinel made at runtime (sentinels.zig), every supported version: each item and
# the sentinel read as natively (the rows of native/sentinels.txt, SentinelCases.lean).
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  lake exe air2lean "$here/sentinel-air/$version" -o "$work/Sentinel-$version.lean" \
    --namespace Sentinels --prefix sentinels.
  cat "$here/SentinelCases.lean" >> "$work/Sentinel-$version.lean"
  lake env lean --run "$work/Sentinel-$version.lean" "$here/native/sentinels.txt"
done

# `@fieldParentPtr` to every kind of parent (parents.zig, row 40) and copies with runtime safety
# off (copylen.zig, and movelen.zig from 0.15.2 on, row 25), every supported version: a parent
# with no defined layout around a lone field and unequal copy lengths are `.illegal`
# (ParentCases.lean, CopyLenCases.lean, MoveLenCases.lean), also with one comptime-known length
# (the export's `copy_len` fact); equal lengths copy, also the legal `s[0..2]`. A slicing with a
# comptime-known length (slicelen.zig, rows 5, 24, 15) past the end, with a wrong sentinel or of a
# null C pointer is `.illegal` (SliceLenCases.lean). The mutants that drop the parent check, the
# copy length fact's check, every `@memmove` length check and each slice fact's check must fail
# those cases.
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  for run in parent-air:parents:Parents:ParentCases:parent-unchecked \
      copylen-air:copylen:CopyLen:CopyLenCases:copy-length-unchecked \
      'move-air:movelen:MoveLen:MoveLenCases:copy-length-unchecked memmove-length-unchecked' \
      'slicelen-air:slicelen:SliceLen:SliceLenCases:slice-end-fact-unchecked slice-sentinel-fact-unchecked slice-nonnull-fact-unchecked'; do
    IFS=: read -r dir prefix ns cases mutants <<< "$run"
    [ -d "$here/$dir/$version" ] || continue
    gen=$work/$ns-$version.lean
    lake exe air2lean "$here/$dir/$version" -o "$gen" --namespace "$ns" --prefix "$prefix."
    cat "$gen" "$here/$cases.lean" > "$work/$cases-$version.lean"
    lake env lean --run "$work/$cases-$version.lean"
    for mutant in $mutants; do
      python3 -B "$here/mutations.py" "$gen" "$work/m-$ns-$version" "$mutant"
      if [ "$mutant" = slice-nonnull-fact-unchecked ]; then
        cat "$work/m-$ns-$version/$mutant/Control.lean" "$here/$cases.lean" > "$work/control.lean"
        lake env lean --run "$work/control.lean"
      fi
      cat "$work/m-$ns-$version/$mutant/Gen.lean" "$here/$cases.lean" > "$work/m-$cases-$version.lean"
      if lake env lean --run "$work/m-$cases-$version.lean" > "$work/m.log" 2>&1 ||
          ! grep -q "^uncaught exception: illegal-behavior case" "$work/m.log"; then
        echo "mutant $mutant survived ($ns, $version)" >&2; cat "$work/m.log" >&2; exit 1
      fi
      echo "mutant $mutant killed ($ns, $version)"
      [ "$version" != 0.17.1 ] ||
        python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutations.py" "$mutant"
    done
  done
done

# A tuple parent pointer follows the same checks as an auto struct (TupleCases.lean).
lake exe air2lean "$here/tuple-air" -o "$work/Tuple.lean" --namespace TupleParent --prefix tupleparent.
cat "$work/Tuple.lean" "$here/TupleCases.lean" > "$work/TupleCases.lean"
lake env lean --run "$work/TupleCases.lean"
# An export without one of its unchecked-IB facts (`Check.checkUncheckedIbFacts`): each 0.17.1
# function below with that fact removed from `unchecked_ib` is rejected, each alone (the
# translator stops at the first rejection).
for run in copylen-air:copylen.copyToArray:copy_len copylen-air:copylen.copySlices:copy_len \
    slicelen-air:slicelen.readPrefix:slice_end slicelen-air:slicelen.readSentinel:slice_sentinel \
    slicelen-air:slicelen.readCPrefix:slice_nonnull slicelen-air:slicelen.cPrefixPtr:slice_nonnull; do
  IFS=: read -r dir fn fact <<< "$run"
  rm -rf "$work/nofact" && mkdir -p "$work/nofact"
  python3 -B -c 'import json, sys
j = json.load(open(sys.argv[1]))
j["unchecked_ib"] = [f for f in j["unchecked_ib"] if f != sys.argv[3]]
json.dump(j, open(sys.argv[2], "w"))' "$here/$dir/0.17.1/$fn.json" "$work/nofact/$fn.json" "$fact"
  if lake exe air2lean "$work/nofact" -o "$work/NoFact.lean" --namespace NoFact \
      --prefix "${fn%%.*}." > "$work/nofact.log" 2>&1 ||
      ! grep -q "${fn//./\\.}: inst [0-9]*: .* in an export without the \`$fact\` fact" "$work/nofact.log"; then
    echo "$fn without the $fact fact is not rejected" >&2; cat "$work/nofact.log" >&2; exit 1
  fi
done

python3 -B "$here/mutations.py" "$work/Gen.lean" "$work/mutants"
# Each mutant in its own directory, in parallel (scripts/par.py, AIR2LEAN_JOBS).
lean_path=$(lake env printenv LEAN_PATH)
# shellcheck disable=SC2016  # expanded by the job's shell
python3 -B scripts/par.py --mem-mib 2048 -- bash -c 'set -euo pipefail
dir=$1 name=$(basename "$1")
lake env lean -R "$dir" -o "$dir/Gen.olean" "$dir/Gen.lean"
status=0
LEAN_PATH="$dir:$2" lake env lean -R "$dir" --run "$3/Cases.lean" > "$dir/log" 2>&1 || status=$?
if [ "$status" = 0 ] || ! grep -q "^uncaught exception: illegal-behavior case" "$dir/log"; then
  echo "mutant $name survived (status $status)" >&2; cat "$dir/log" >&2; exit 1
fi
echo "mutant $name killed"
python3 -B scripts/mutation_kill_log.py --check "$3/check.sh" "$3/mutations.py" "$name"' mutant {} "$lean_path" "$here" ::: "$work"/mutants/*/

if [ -n "${AIR2LEAN_ZIG:-}" ]; then
  [ "$("$AIR2LEAN_ZIG" version)" = 0.16.0 ] || { echo 'native.zig needs stock Zig 0.16.0' >&2; exit 1; }
  for mode in ReleaseSafe ReleaseFast; do
    "$AIR2LEAN_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -mcpu=baseline -femit-bin="$work/native-$mode" \
      --dep ib -Mroot="$here/native.zig" -Mib="$here/ib.zig"
    "$work/native-$mode" 2> "$work/$mode.txt"
    # The values are illegal behaviour (LLVM poison in places), so only the rows must agree; a
    # changed value is reported, not failed.
    cmp <(cut -d' ' -f1,2 "$work/$mode.txt") <(cut -d' ' -f1,2 "$here/native/$mode.txt")
    diff "$here/native/$mode.txt" "$work/$mode.txt" || echo "note: $mode values differ from native/$mode.txt"
  done
  # The sentinel rows are legal code: every value must agree (0.17.1, 0.15.2 and 0.14.1 give the
  # same rows).
  "$AIR2LEAN_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe -mcpu=baseline \
    -femit-bin="$work/native-sentinels" --dep sentinels -Mroot="$here/sentinels_native.zig" \
    -Msentinels="$here/sentinels.zig"
  "$work/native-sentinels" 2> "$work/sentinels.txt"
  cmp "$work/sentinels.txt" "$here/native/sentinels.txt"
fi
python3 -B tests/roadmap/architecture-audit/trust-chain/check.py --require-fixed unchecked-memcpy
echo 'illegal-behavior passed'
