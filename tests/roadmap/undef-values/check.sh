#!/usr/bin/env bash
# Values with undefined parts, returned, passed, stored and copied by value (values.zig): the translation of
# every Zig version gives the native results, a read of an undefined part is `.unspecified`, the copy of a
# value from memory defines no byte that the value does not (Copy.lean), and mutants of the translation are
# detected. rejected.zig: undefined constants that stay outside the subset. Needs a built translator and
# `lake build ZigLean`; runs no compiler. `check.sh --native` builds and runs only native.zig with a stock Zig
# (AIR2LEAN_ZIG_NATIVE) for x86_64-linux-musl in Docker and compares the defined lines of expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/undef-values
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-undef-values.XXXXXX")
trap 'rm -rf "$work"' EXIT
if [ "${1:-}" = --native ]; then
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig}
  # shellcheck source=scripts/rosetta.sh
  source scripts/rosetta.sh
  for mode in Debug ReleaseSafe; do
    # shellcheck disable=SC2086
    "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -target x86_64-linux-musl \
      -femit-bin="$work/$mode" "$dir/native.zig"
    docker run --rm --platform linux/amd64 -v "$work:/w:ro" alpine:3 "/w/$mode" 2> "$work/$mode.txt"
    diff <(grep -v ' unspecified$' "$dir/expected.txt") \
      <(grep -vFf <(sed -n 's/unspecified$//p' "$dir/expected.txt") "$work/$mode.txt")
  done
  echo "undef-values native: ok"
  exit 0
fi
python3 -B scripts/lean-deps.py --build "$dir"
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
export LEAN_PATH="$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
python3 -B scripts/fixture-exports.py check undef-values
# rows DIR: the roots over the translation in DIR, in DIR/rows.txt (Lean's errors go there too).
rows() {
  "${lean_cmd[@]}" -R "$1" -o "$1/UndefValues/Gen.olean" "$1/UndefValues/Gen.lean"
  LEAN_PATH="$1:$LEAN_PATH" "${lean_cmd[@]}" --run "$dir/Eval.lean" > "$1/rows.txt" ||
    { cat "$1/rows.txt" >&2; return 1; }
}
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  mkdir -p "$work/$version/UndefValues"
  "$translator" "$dir/air/$version" -o "$work/$version/UndefValues/Gen.lean" --namespace UndefValues --prefix values.
  rows "$work/$version"
  diff "$dir/expected.txt" "$work/$version/rows.txt"
done
"${lean_cmd[@]}" "$dir/Copy.lean"
PYTHONDONTWRITEBYTECODE=1 python3 "$dir/test_rejected.py" "$translator"
# mutant NAME ROW EDIT DEFINITION: the 0.17.1 translation with the sed script EDIT, which must change it, and
# DEFINITION after its import gives ROW, which expected.txt does not have.
mutant() {
  local name=$1 row=$2 mutated="$work/$1"
  mkdir -p "$mutated/UndefValues"
  sed -E "$3" "$work/0.17.1/UndefValues/Gen.lean" > "$mutated/edited.lean"
  if cmp -s "$work/0.17.1/UndefValues/Gen.lean" "$mutated/edited.lean"; then
    echo "undef-values: mutant $name changes nothing" >&2; exit 1
  fi
  text=$4 awk '{ print } /^import ZigLean$/ { print ENVIRON["text"] }' "$mutated/edited.lean" > "$mutated/UndefValues/Gen.lean"
  rows "$mutated"
  if grep -qx "$row" "$dir/expected.txt" || ! grep -qx "$row" "$mutated/rows.txt"; then
    echo "undef-values: mutant $name not detected" >&2; exit 1
  fi
  python3 -B scripts/mutation_kill_log.py --check "$dir/check.sh" "$dir/check.sh" "$name"
}
# An undefined constant is its filler; an undefined part becomes defined in a copy from memory; an operand
# carried as bytes is lost in the value made of it; the flag of an optional and the code of an error union are
# ignored.
mutant 'undef-constant-as-filler' 'badWhole 0' 's/Array\.replicate 16 \.undef/Array.replicate 16 (.int 0)/' ''
mutant 'undef-part-defined-by-copy' 'badStruct 0' 's/Zig\.Bytes\.Copy\.leaf/definedLeaf/g' \
  'def definedLeaf (α : Type) [Zig.Enc α] : Zig.Bytes.Copy := fun blocks bs =>
  (·.map fun | .undef => .int 0 | b => b) <$> Zig.Bytes.Copy.leaf α blocks bs'
mutant 'undef-operand-bytes-dropped' 'badOptionalOf true 7 0' 's/Zig\.Bytes\.copy \(β := State\)/dropOperand/g' \
  'def dropOperand {α β : Type} (bs : Zig.Bytes α) (_ : Nat) (_ : Zig.Bytes β) : Zig.Bytes α := bs'
mutant 'undef-optional-flag-ignored' 'okOptional false unspecified' 's/Zig\.Bytes\.option/alwaysSome/g' \
  'def alwaysSome {α : Type} (n : Nat) (bs : Zig.Bytes (Option α)) : Zig.Result (Option (Zig.Bytes α)) :=
  pure (some (bs.part α 0 n))'
mutant 'undef-error-code-ignored' 'okResult true unspecified' 's/Zig\.Bytes\.errUnion/alwaysOk/g' \
  'def alwaysOk {α : Type} (bits : Nat) (_ : Option Zig.ErrorDomain) (n align : Nat)
    (bs : Zig.Bytes (Except Zig.ErrName α)) : Zig.Result (Except Zig.ErrName (Zig.Bytes α)) :=
  pure (.ok (bs.part α (Zig.errUnionOffsetsW bits n align).2 n))'
echo "undef-values: ok"
