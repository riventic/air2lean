#!/usr/bin/env bash
# F03 flagged float operations (docs/research/F03.md). Runs no Zig:
#   - check.py: the recorded native results show the rewrites that the research note lists;
#   - test_regions.py: which programs of regions.zig and ceil.zig the translator admits, and why it rejects each
#     other one;
#   - the library FastMath (tests/roadmap/lakefile.toml): the generated dot product, proved by fsym at every
#     version. The retained AIR is the export that exports.lock.json pins, the retained translations are the
#     translator's output, and every proof is the 0.17.1 one renamed;
#   - the other admitted programs, which use every flagged operation, elaborate;
#   - interp/: the AIR interpreter gives what these programs' generated code gives, for several sequences of the
#     oracle's words (docs/air-semantics.md, flagged floats);
#   - mutations.py: the analysis, the model, a rule or the translation with one change is rejected;
#   - Membership.lean: each recorded native result of a region is permitted by the model.
# Run it under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/fast-math
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-fast-math.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B "$here/check.py"
python3 -B scripts/fixture-exports.py check fast-math
lake build air2lean ZigLean ZigLean.Sep.Fsym.FastFloat
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
python3 -B "$here/test_regions.py" "$translator"
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  name=V${version//./_}
  "$translator" "$here/air/dot/$version" -o "$work/Gen.lean" --namespace "FastMath.$name" --prefix regions.dot.
  cmp "$work/Gen.lean" "$here/FastMath/$name/Gen.lean"
  renames=()
  # Zig 0.14.1 emits other instructions before the loop, so its generated names have other numbers.
  [ "$version" != 0.14.1 ] || renames=(--rename loop22=loop20 --rename br21=br19 --rename i9=i8 --rename i12=i10
    --rename i13=i11)
  [ "$version" = 0.17.1 ] || python3 -B scripts/fixtures.py instance "$here/FastMath/V0_17_1/Proofs.lean" \
    --subst "V0_17_1=$name" ${renames[@]+"${renames[@]}"}
done
python3 -B scripts/fixtures.py build FastMath
# (by module: Membership.lean is a program, no module of the library)
modules=() named=()
for name in V0_14_1 V0_15_2 V0_16_0 V0_17_1; do
  modules+=("FastMath.$name.Gen" "FastMath.$name.Proofs")
  named+=(--declaration "FastMath.$name.dot_total" --declaration "FastMath.$name.dot_error")
done
python3 -B scripts/fixtures.py audit "${modules[@]}" "${named[@]}"
for export in ops/0.14.1 ops/0.15.2 ops/0.16.0 ops/0.17.1 convert/0.15.2 convert/0.17.1 ceil/0.17.1; do
  "$translator" "$here/air/$export" -o "$work/Program.lean" --namespace Program
  lake env lean "$work/Program.lean"
done
# The AIR interpreter on the lowered program against the generated code (interp/): every admitted export of regions.zig
# with a function of its own per operation, the loop, and ceil.zig.
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  src=$work/interp-$version
  mkdir -p "$src/FastInterp/Gen"
  cp "$here/interp/FastInterp/Run.lean" "$here/interp/FastInterp/Ops.lean" "$src/FastInterp/"
  mains=(FastInterp.Ops:FastInterp.Ops.main)
  programs=(Ops:ops:regions.ops. Dot:dot:regions.dot.)
  if [ "$version" != 0.14.1 ]; then
    cp "$here/interp/FastInterp/Convert.lean" "$src/FastInterp/"
    mains+=(FastInterp.Convert:FastInterp.Convert.main) programs+=(Convert:convert:regions.convert.)
  fi
  if [ "$version" = 0.17.1 ]; then
    cp "$here/interp/FastInterp/Ceil.lean" "$src/FastInterp/"
    mains+=(FastInterp.Ceil:FastInterp.Ceil.main) programs+=(Ceil:ceil:ceil.)
  fi
  for program in "${programs[@]}"; do
    IFS=: read -r name export prefix <<< "$program"
    "$translator" "$here/air/$export/$version" -o "$src/FastInterp/Gen/$name.lean" --namespace "FastInterp.Gen.$name" \
      --prefix "$prefix"
  done
  python3 -B scripts/fixtures.py workspace "fast-math-interp-${version//./_}" --src "$src"
  FAST_OPS=$repo_root/$here/air/ops/$version FAST_DOT=$repo_root/$here/air/dot/$version \
    FAST_CONVERT=$repo_root/$here/air/convert/$version FAST_CEIL=$repo_root/$here/air/ceil/$version \
    python3 -B scripts/fixtures.py run --workspace "fast-math-interp-${version//./_}" "$work/interp-out-$version" \
    "${mains[@]}"
  cat "$work/interp-out-$version"/*.txt
done
python3 -B "$here/mutations.py"
lake env lean --run "$here/Membership.lean" "$here/operands.json" "$here"/records/*.json
echo 'fast-math passed'
