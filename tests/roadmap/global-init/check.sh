#!/usr/bin/env bash
# L12: explicit external initial state and absent-initializer rejection; start values with an
# `undefined` part, thread-locals and pointers into globals that hold errors (parts.zig, tls.zig,
# escape.zig: the model's rows, expected-*.txt) and a global `std.Io.Threaded` (threaded.zig), from
# the committed compiler exports of every supported version (exports.lock.json). Needs a built
# translator and `lake build ZigLean.Sep.Fsym.Auto ZigLean.Sep.Core.Init ZigLean.Sep.Core.Strength`;
# runs no compiler. `check.sh --native` builds and runs only native.zig with a stock Zig
# (AIR2LEAN_ZIG_NATIVE) for x86_64-linux-musl in Docker and compares its output with the defined
# lines of expected-*.txt (the model gives no value for the others).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/global-init
if [ "${1:-}" = --native ]; then
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig}
  # shellcheck source=scripts/rosetta.sh
  source scripts/rosetta.sh
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-global-init.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  for stem in parts tls escape; do
    for mode in Debug ReleaseSafe; do
      "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -target x86_64-linux-musl \
        -femit-bin="$work/$stem-$mode" --dep roots "-Mroot=$here/native.zig" "-Mroots=$here/$stem.zig"
      docker run --rm --platform linux/amd64 -v "$work:/w:ro" alpine:3 "/w/$stem-$mode" 2> "$work/rows.txt"
      # Every root that the model evaluates and native.zig runs.
      diff <(grep -v -e ' error ' -e '^u' "$here/expected-$stem.txt") \
        <(awk 'NR == FNR { if (/ error /) open[$1]; next } !($1 in open)' "$here/expected-$stem.txt" "$work/rows.txt")
    done
  done
  echo "global-init native: Zig $("$zig" version) ok"
  exit 0
fi
python3 -B scripts/lean-deps.py --build tests/roadmap/global-init
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-global-init.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/GlobalInit"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
# The committed exports are the recorded compiler outputs (no compiler runs here).
python3 -B scripts/fixture-exports.py check global-init
# The retained translation is the fresh one, byte for byte.
"$translator" tests/roadmap/global-init/air/0.16.0 -o "$work/GlobalInit/Gen.lean" \
  --namespace GlobalInit --prefix global_init.
cmp "$work/GlobalInit/Gen.lean" tests/roadmap/global-init/GlobalInit/Gen.lean
"${lean_cmd[@]}" -R "$work" -o "$work/GlobalInit/Gen.olean" "$work/GlobalInit/Gen.lean"
"${lean_cmd[@]}" -R tests/roadmap/global-init -o "$work/GlobalInit/Proofs.olean" \
  tests/roadmap/global-init/GlobalInit/Proofs.lean
# The strength log of the migrated triple (tests/roadmap/strength-log).
"${lean_cmd[@]}" tests/roadmap/strength-log/GlobalInit.lean
PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/global-init/test_cli.py "$translator"
# Undefined parts, thread-locals and pointers into globals that hold errors, in the model.
# generate DIR STEM AIR: the translation of the export AIR of STEM.zig and the program of its rows
generate() {
  local profile=abi64-le-v1
  case $3 in */s390x-linux) profile=abi64-be-v1 ;; esac
  mkdir -p "$1/Global"
  "$translator" "$3" -o "$1/Global/Gen.lean" --namespace Global --prefix "$2." --profile "$profile"
  local roots tls=[]
  roots=$(sed -n 's/^pub export fn \([A-Za-z]*\)() u32 {$/  .of "\1" Global.\1,/p' "$here/$2.zig" | sed '$s/,$//')
  {
    cat "$here/Rows.lean"
    printf 'def main : IO Unit := printRows [\n%s\n  ] (Global.mem0 .fresh)\n' "$roots"
  } > "$1/Run.lean"
  if [ "$2" = tls ]; then tls=Global.tlsInit; fi
  {
    grep '^import' "$here/Interp.lean"
    grep -hv '^import' "$here/Rows.lean" "$here/Interp.lean"
    printf 'def main : IO UInt32 := compareStart "%s" "%s" [\n%s\n  ] (Global.mem0 .fresh) %s\n' \
      "$repo_root/$3" "$2" "$roots" "$tls"
  } > "$1/Interp.lean"
}
rows() { # rows DIR: evaluate the rows into DIR/rows.txt
  "${lean_cmd[@]}" -R "$1" -o "$1/Global/Gen.olean" "$1/Global/Gen.lean"
  LEAN_PATH="$1:$LEAN_PATH" "${lean_cmd[@]}" --run "$1/Run.lean" > "$1/rows.txt"
}
interpreted() { # interpreted DIR LABEL: the AIR interpreter's start memory and roots (Interp.lean)
  local line
  line=$(LEAN_PATH="$1:$LEAN_PATH" "${lean_cmd[@]}" --run "$1/Interp.lean") || { echo "$2: $line" >&2; return 1; }
  echo "$2: $line" >> "$work/interp.txt"
}
expected() { # expected STEM VERSION
  case $2 in
    # Zig 0.16 keeps a packed constant as its backing integer, with 0 for an `undefined` field.
    0.16.* | 0.17.*) sed -E 's/^(uBitsB|uNestedHigh|uNestedY|uRawBits) error .*/\1 0/' "$here/expected-$1.txt" ;;
    *) cat "$here/expected-$1.txt" ;;
  esac
}
count=0
for stem in parts tls escape; do
  for air in "$here/air-$stem"/*/*; do
    version=$(basename "$(dirname "$air")")
    dir="$work/$stem-$version-$(basename "$air")"
    generate "$dir" "$stem" "$air"
    rows "$dir"
    diff <(expected "$stem" "$version") "$dir/rows.txt"
    interpreted "$dir" "$stem $version $(basename "$air")"
    count=$((count + 1))
  done
done
diff "$here/interp.txt" "$work/interp.txt"
python3 -B "$here/mutants.py" "$work"
# A global `std.Io.Threaded` and `const io = threaded.io()` translate and elaborate; with the
# hand-written Io model the constant `std.Io` has no value.
for air in "$here"/air-threaded/*; do
  "$translator" "$air" -o "$work/Threaded.lean" --namespace Threaded --prefix threaded. \
    --profile abi64-le-v1 --io-model translated
  "${lean_cmd[@]}" "$work/Threaded.lean"
  # Only the program's own functions: std's read the fields of `std.Io`, which that model rejects first.
  mkdir -p "$work/own-$(basename "$air")"
  cp "$air"/threaded.* "$work/own-$(basename "$air")"
  if "$translator" "$work/own-$(basename "$air")" -o "$work/Std.lean" --namespace Threaded --profile abi64-le-v1 \
      > "$work/std.log" 2>&1; then
    echo "global-init: accepted a constant std.Io without its translation ($air)" >&2; exit 1
  fi
  grep -qF 'a constant `std.Io` has no value in the hand-written Io model' "$work/std.log" ||
    { cat "$work/std.log" >&2; exit 1; }
done
echo "global-init: ok ($count row tables)"
