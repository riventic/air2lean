#!/usr/bin/env bash
# L07: Zig ≤0.16 representation casts and optional-pointer conversions. Needs a built translator
# and `lake build ZigLean ZigLean.ReprCast Air2Lean`; runs no compiler
# (`scripts/fixture-exports.py verify aggregate-casts` re-exports with the patched compilers). `--native` also runs
# `probe.zig` with a stock Zig (AIR2LEAN_ZIG_NATIVE, 0.14.1-0.16.0) and compares its output.
# The optional-pointer conversions are also exported for every version (`opt_pointers.zig`,
# `air-opt/<version>`): their model lines (`OptModel.lean`) must equal the retained native output
# of each version (`opt-native/<version>.txt`), and each wrong model of `opt-native/wrong.txt`
# must not. `check.sh --native-opt VERSION` builds `opt_probe.zig` and `opt_panic.zig` with a
# stock Zig VERSION (AIR2LEAN_ZIG_NATIVE) for x86_64-linux-musl (ReleaseSafe and Debug), runs
# them (Docker linux/amd64) and compares with `opt-native/VERSION.txt`.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/aggregate-casts
if [ "${1:-}" = --native-opt ]; then
  [ "$#" -eq 2 ] || { echo 'usage: check.sh --native-opt VERSION' >&2; exit 2; }
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig of that version}
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-opt-native.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  # The panicking cases in OptModel.lean's order; case `i` is `opt_panic.zig`'s `case` `i`.
  panics=(opt_panic_misaligned_from opt_panic_null_unwrap opt_panic_null_align_unwrap
    opt_panic_misaligned_align_unwrap)
  for mode in ReleaseSafe Debug; do
    mkdir "$work/$mode"
    "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -target x86_64-linux-musl \
      -femit-bin="$work/$mode/probe" "$here/opt_probe.zig"
    for c in "${!panics[@]}"; do
      echo "pub const case: u8 = $c;" > "$work/$mode/case$c.zig"
      "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -target x86_64-linux-musl \
        -femit-bin="$work/$mode/${panics[$c]}" --dep opt_case -Mroot="$here/opt_panic.zig" \
        -Mopt_case="$work/$mode/case$c.zig"
    done
    # A panicking case prints `<case> panic` when the process stops with Zig's safety panic
    # message (`incorrect alignment` or `cast causes pointer to be null`), else `<case> returned`.
    docker run --rm --platform linux/amd64 -v "$work/$mode:/w:ro" alpine:3 sh -c '
      /w/probe 2>&1
      for name in "$@"; do
        if out=$(sh -c "/w/$name" 2>&1); then echo "$name returned"
        elif echo "$out" | grep -qE "panic: (incorrect alignment|cast causes pointer to be null)"; then
          echo "$name panic"
        else echo "$name failed: $out"; fi
      done' sh "${panics[@]}" > "$work/$mode.txt"
    cmp "$work/$mode.txt" "$here/opt-native/$2.txt" ||
      { diff "$work/$mode.txt" "$here/opt-native/$2.txt" >&2; exit 1; }
    echo "native x86_64-linux-musl $mode ($2): the optional-pointer conversions match opt-native/$2.txt"
  done
  exit
fi
python3 -B scripts/lean-deps.py --build tests/roadmap/aggregate-casts
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-aggregate-casts.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/AggregateCasts"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
# The committed exports are the recorded compiler outputs (no compiler runs here).
python3 -B scripts/fixture-exports.py check aggregate-casts
# The retained translation is the fresh 0.16.0 export's, byte for byte; the 0.15.2 and 0.14.1
# exports translate to the same text except the profile header (the version).
"$translator" "$here/air/0.16.0" -o "$work/AggregateCasts/Gen.lean" \
  --namespace AggregateCasts --prefix aggregate_casts.
cmp "$work/AggregateCasts/Gen.lean" "$here/AggregateCasts/Gen.lean"
for version in 0.15.2 0.14.1; do
  "$translator" "$here/air/$version" -o "$work/Gen-$version.lean" \
    --namespace AggregateCasts --prefix aggregate_casts.
  cmp <(tail -n +2 "$work/Gen-$version.lean") <(tail -n +2 "$here/AggregateCasts/Gen.lean")
done
# The ReleaseFast export, without the safety checks, translates too: all 14 functions.
"$translator" "$here/air-fast/0.16.0" --allow-unqualified-build-mode -o "$work/Gen-fast.lean" \
  --namespace AggregateCasts --prefix aggregate_casts.
[ "$(ls "$here/air-fast/0.16.0" | wc -l)" -eq 14 ] &&
  [ "$(grep -c '^attribute \[zig_run\]' "$work/Gen-fast.lean")" -eq 14 ] ||
  { echo 'air-fast/0.16.0: not 14 translated functions' >&2; exit 1; }
# The casts of `[2]u24` are rejected on a backend whose padding encoding the model does not have,
# each alone: how a load reads a `u24`'s padding byte is the backend's. The altered input is the
# export with only `profile.backend` changed to `stage2_c`.
for f in u24x2ToU56 u56ToU24x2; do
  mkdir "$work/reject-$f"
  python3 - "$here/air/0.16.0/aggregate_casts.$f.json" "$work/reject-$f" <<'PY'
import json, sys
from pathlib import Path
doc = json.loads(Path(sys.argv[1]).read_text())
doc['profile']['backend'] = 'stage2_c'
(Path(sys.argv[2]) / Path(sys.argv[1]).name).write_text(json.dumps(doc))
PY
  if out=$("$translator" "$work/reject-$f" --allow-unqualified-build-mode -o "$work/reject-$f.lean" \
      --namespace Reject --prefix aggregate_casts. 2>&1); then
    echo "$f translated on a backend without a padding encoding" >&2; exit 1
  fi
  [ ! -e "$work/reject-$f.lean" ] || { echo "the rejected $f wrote a translation" >&2; exit 1; }
  grep -qF "aggregate_casts.$f: near line" <<<"$out" &&
    grep -qF "a Zig ≤0.16 representation \`@bitCast\` of an integer with padding bits" <<<"$out" &&
    grep -qF "is outside the subset for backend 'stage2_c'" <<<"$out" || { echo "$out" >&2; exit 1; }
done
echo 'ReleaseFast export: 14 functions translate; the 2 padded casts are rejected on stage2_c'
"${lean_cmd[@]}" -R "$work" -o "$work/AggregateCasts/Gen.olean" "$work/AggregateCasts/Gen.lean"
"${lean_cmd[@]}" -R "$here" "$here/AggregateCasts/Proofs.lean"
"${lean_cmd[@]}" --run "$here/Model.lean" "$here/aarch64-macos-ReleaseSafe.txt"
"${lean_cmd[@]}" --run "$here/Checker.lean"
python3 "$here/negatives.py" "$translator"
# The optional-pointer conversions exported by every version: the retained translation is the
# fresh 0.17.1 export's; the 0.16.0, 0.15.2 and 0.14.1 exports translate to the same text except
# the profile header (0.17.1's `int_from_ptr`, `ptr_from_int` and `ptr_cast` are 0.16.0's
# `bitcast`s after `Air2Lean/Air/Canon.lean`).
"$translator" "$here/air-opt/0.17.1" -o "$work/AggregateCasts/OptPointers.lean" \
  --namespace AggregateCasts.OptPointers --prefix opt_pointers.
cmp "$work/AggregateCasts/OptPointers.lean" "$here/AggregateCasts/OptPointers.lean"
for version in 0.16.0 0.15.2 0.14.1; do
  "$translator" "$here/air-opt/$version" -o "$work/OptPointers-$version.lean" \
    --namespace AggregateCasts.OptPointers --prefix opt_pointers.
  cmp <(tail -n +2 "$work/OptPointers-$version.lean") <(tail -n +2 "$here/AggregateCasts/OptPointers.lean")
done
"${lean_cmd[@]}" -R "$work" -o "$work/AggregateCasts/OptPointers.olean" "$work/AggregateCasts/OptPointers.lean"
"${lean_cmd[@]}" -R "$here" "$here/AggregateCasts/OptProofs.lean"
"${lean_cmd[@]}" --run "$here/OptModel.lean" > "$work/opt-model.txt"
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  cmp "$work/opt-model.txt" "$here/opt-native/$version.txt" ||
    { diff "$work/opt-model.txt" "$here/opt-native/$version.txt" >&2; exit 1; }
done
# A wrong model (`opt-native/wrong.txt`: `<case> <value>`, `#` comments) in place of the model's
# line of that case must differ from the native output (the same for every version, above).
killed=()
while IFS= read -r wrong; do
  wrong=${wrong%%#*}
  wrong=${wrong%"${wrong##*[![:space:]]}"}
  [ -n "$wrong" ] || continue
  name=${wrong%% *}
  grep -q "^$name " "$work/opt-model.txt" || { echo "opt-native/wrong.txt: no model line $name" >&2; exit 1; }
  awk -v n="$name " -v w="$wrong" 'index($0, n) == 1 { print w; next } { print }' \
    "$work/opt-model.txt" > "$work/opt-wrong.txt"
  if cmp -s "$work/opt-wrong.txt" "$here/opt-native/0.17.1.txt"; then
    echo "the wrong model '$wrong' matches the native output" >&2; exit 1
  fi
  killed+=("$name")
done < "$here/opt-native/wrong.txt"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/opt-native/wrong.txt" "${killed[@]}"
echo "optional-pointer conversions: 4 exports, kernel proofs, model = native on 0.14.1-0.17.1, ${#killed[@]} wrong models rejected"
if [ "${1:-}" = --native ]; then
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig 0.14.1-0.16.0}
  "$zig" run -OReleaseSafe "$here/probe.zig" 2> "$work/observed.txt"
  "${lean_cmd[@]}" --run "$here/Model.lean" "$work/observed.txt"
fi
