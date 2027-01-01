#!/usr/bin/env bash
# The addresses of two constants (SEM-07, docs/architecture-audit/2027-01-01-constant-addresses.md): the pairs of
# constants.zig in the generated model and in the AIR interpreter under three placements (Placements.lean), from the
# committed compiler exports of every supported version, against the native results (native.txt): the model
# must give every native result under some placement, so that no theorem for every placement excludes one. Needs a built
# translator and the modules that the Lean files import; runs no compiler. `check.sh --native` builds and runs the roots
# with a stock Zig (AIR2LEAN_ZIG_NATIVE) for x86_64-linux-musl in Docker and compares native.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/constant-addresses
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-constant-addresses.XXXXXX")
trap 'rm -rf "$work"' EXIT
native() { # native VERSION: its lines of native.txt (`NAME@VERSION` replaces `NAME`), in order
  awk -v v="$1" 'NR == FNR { n = split($1, a, "@"); if (n == 2 && a[2] == v) { $1 = a[1]; own[a[1]] = $0 }; next }
    $1 !~ /@/ { print ($1 in own) ? own[$1] : $0 }' "$here/native.txt" "$here/native.txt"
}
if [ "${1:-}" = --native ]; then
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig}
  # shellcheck source=scripts/rosetta.sh
  source scripts/rosetta.sh
  version=$("$zig" version)
  column=2
  for mode in "-ODebug -fno-llvm -fno-lld" "-ODebug -fllvm" "-OReleaseSafe -fllvm"; do
    # shellcheck disable=SC2086  # the flags of a mode are words
    "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} $mode -target x86_64-linux-musl \
      -femit-bin="$work/native-$column" --dep roots "-Mroot=$here/native.zig" "-Mroots=$here/constants.zig"
    docker run --rm --platform linux/amd64 -v "$work:/w:ro" alpine:3 "/w/native-$column" 2> "$work/rows.txt"
    diff <(native "$version" | awk -v c=$column '{ print $1, $c }') "$work/rows.txt"
    column=$((column + 1))
  done
  echo "constant-addresses native: Zig $version ok"
  exit 0
fi
python3 -B scripts/lean-deps.py --build "$here" tests/roadmap/global-init
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
python3 -B scripts/fixture-exports.py check constant-addresses
"${lean_cmd[@]}" "$here/Rule.lean"
start=tests/roadmap/global-init  # the rows' runner and the comparison with the interpreter
roots=$(sed -n 's/^pub export fn \([A-Za-z]*\)() u32 {$/  .of "\1" Global.\1,/p' "$here/constants.zig" | sed '$s/,$//')
for air in "$here"/air/*; do
  version=$(basename "$air")
  dir="$work/$version"
  mkdir -p "$dir/Global"
  "$translator" "$air" -o "$dir/Global/Gen.lean" --namespace Global --prefix constants. --profile abi64-le-v1
  "${lean_cmd[@]}" -R "$dir" -o "$dir/Global/Gen.olean" "$dir/Global/Gen.lean"
  {
    grep -h '^import' "$start/Interp.lean"
    grep -hv '^import' "$start/Rows.lean" "$start/Interp.lean" "$here/Placements.lean"
    cat <<LEAN
def rows : List Row := [
$roots
  ]
def main : IO UInt32 := do
  let σs := placements (Global.mem0 .fresh)
  for r in rows do
    let values := σs.map fun σ => match r.run (Global.mem0 σ) with
      | some (.ok (v, _)) => toString v.toNat
      | _ => "stuck"
    IO.println (" ".intercalate (r.name :: values))
  let mut code := 0
  for σ in σs do
    code := max code (← compareStart "$repo_root/$air" "constants" rows (Global.mem0 σ) [] σ)
  return code
LEAN
  } > "$dir/Run.lean"
  LEAN_PATH="$dir:$LEAN_PATH" "${lean_cmd[@]}" --run "$dir/Run.lean" > "$dir/rows.txt" || { cat "$dir/rows.txt" >&2; exit 1; }
  diff "$here/model.txt" "$dir/rows.txt"
  native "$version" > "$dir/native.txt"
  # Every native result is the model's under some placement (`unions` is native only, native.zig).
  awk 'NR == FNR { model[$1] = " " $2 " " $3 " " $4 " "; next }
    $1 == "unions" { next }
    { for (i = 2; i <= 4; i++) if (index(model[$1], " " $i " ") == 0) { print "excluded: " $0; bad = 1 }; n++ }
    END { if (bad || n < 16) exit 1 }' "$dir/rows.txt" "$dir/native.txt" >&2
  "${lean_cmd[@]}" --run "$here/Key.lean" "$repo_root/$air" > "$dir/keys.txt"
  diff "$here/keys.txt" "$dir/keys.txt"
done
python3 -B "$here/mutants.py" "$work"
echo "constant-addresses: ok"
