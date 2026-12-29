#!/usr/bin/env bash
# `undefined` operands: explicit undefined bytes in a store, `Zig.undefArg` for a call argument
# that no reached function reads (args.zig, every Zig version), or rejection. Needs a built
# translator and `lake build ZigLean`; runs no compiler. `check.sh --native` builds and runs only
# args_native.zig and observe_native.zig with a stock Zig (AIR2LEAN_ZIG_NATIVE) for
# x86_64-linux-musl in Docker and compares their output with expected-args.txt and with the defined
# lines of expected-observe.txt (its other lines are `.unspecified` in the model: the native program
# prints some value there and goes on).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
if [ "${1:-}" = --native ]; then
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig}
  # shellcheck source=scripts/rosetta.sh
  source scripts/rosetta.sh
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-undef-args.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  for mode in Debug ReleaseSafe; do
    "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -target x86_64-linux-musl \
      -femit-bin="$work/$mode" tests/roadmap/undef-operands/args_native.zig
    docker run --rm --platform linux/amd64 -v "$work:/w:ro" alpine:3 "/w/$mode" 2> "$work/$mode.txt"
    diff tests/roadmap/undef-operands/expected-args.txt "$work/$mode.txt"
    "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -target x86_64-linux-musl \
      -femit-bin="$work/observe-$mode" tests/roadmap/undef-operands/observe_native.zig
    docker run --rm --platform linux/amd64 -v "$work:/w:ro" alpine:3 "/w/observe-$mode" 2> "$work/observe-$mode.txt"
    diff <(sed 's/ error .*//' tests/roadmap/undef-operands/expected-observe.txt) \
      <(awk 'NR == FNR { if (/ error /) open[$1]; next } $1 in open { print $1; next } { print }' \
        tests/roadmap/undef-operands/expected-observe.txt "$work/observe-$mode.txt")
  done
  echo "undef-operands native: ok"
  exit 0
fi
python3 -B scripts/lean-deps.py --build tests/roadmap/undef-operands
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-undef-operands.XXXXXX")
trap 'rm -rf "$work"' EXIT
# rows PROGRAM DIR: PROGRAM's output over the translation in DIR, in DIR/rows.txt (Lean's errors go there too).
rows() {
  LEAN_PATH="$2:$LEAN_PATH" "${lean_cmd[@]}" --run "tests/roadmap/undef-operands/$1.lean" > "$2/rows.txt" ||
    { cat "$2/rows.txt" >&2; return 1; }
}
mkdir -p "$work/UndefOperands"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
# The committed exports are the recorded compiler outputs (no compiler runs here).
python3 -B scripts/fixture-exports.py check undef-operands
# The retained translation is the fresh one, byte for byte.
"$translator" tests/roadmap/undef-operands/air/0.16.0 -o "$work/UndefOperands/Gen.lean" \
  --namespace UndefOperands --prefix undef_operands.
cmp "$work/UndefOperands/Gen.lean" tests/roadmap/undef-operands/UndefOperands/Gen.lean
"${lean_cmd[@]}" -R "$work" -o "$work/UndefOperands/Gen.olean" "$work/UndefOperands/Gen.lean"
"${lean_cmd[@]}" -R tests/roadmap/undef-operands tests/roadmap/undef-operands/UndefOperands/Proofs.lean
PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/undef-operands/test_cli.py "$translator"
# `undefined` call arguments: the same results as the native programs, for every Zig version.
PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/undef-operands/test_args.py "$translator" --emit "$work"
for args in "$work"/args/*; do
  "${lean_cmd[@]}" -R "$args" -o "$args/UndefArgs/Gen.olean" "$args/UndefArgs/Gen.lean"
  rows EvalArgs "$args"
  diff tests/roadmap/undef-operands/expected-args.txt "$args/rows.txt"
done
# A callee that may read the argument gets undefined bytes: what reads them is `.unspecified`.
for reads in "$work"/reads/*; do
  "${lean_cmd[@]}" -R "$reads" -o "$reads/UndefArgs/Gen.olean" "$reads/UndefArgs/Gen.lean"
  rows EvalReads "$reads"
  diff tests/roadmap/undef-operands/expected-reads.txt "$reads/rows.txt"
done
# Observing an `undefined` pointer is `.unspecified`, carrying it is not (observe.zig), and no
# protocol of a concurrent proof drops such a run (Observe.lean).
"${lean_cmd[@]}" -R tests/roadmap/undef-operands tests/roadmap/undef-operands/Observe.lean
for observe in "$work"/observe/*; do
  "${lean_cmd[@]}" -R "$observe" -o "$observe/UndefObserve/Gen.olean" "$observe/UndefObserve/Gen.lean"
  rows EvalObserve "$observe"
  diff tests/roadmap/undef-operands/expected-observe.txt "$observe/rows.txt"
done
# Each `undefined` pointer of an operand reads one oracle word, in operand order (words.zig), at both pointer widths.
for words in "$work"/words/*; do
  "${lean_cmd[@]}" -R "$words" -o "$words/UndefWords/Gen.olean" "$words/UndefWords/Gen.lean"
  rows EvalWords "$words"
  diff tests/roadmap/undef-operands/expected-words.txt "$words/rows.txt"
done
# The former answers: each mutant gives its root a definite result, which expected-observe.txt rejects.
# mutant NAME ROOT SED DEFINITION: the 0.17.1 translation with the edit SED and DEFINITION after its import.
mutant() {
  local name=$1 root=$2 edit=$3 dir="$work/$1"
  mkdir -p "$dir/UndefObserve"
  sed "$edit" "$work/observe/0.17.1/UndefObserve/Gen.lean" | awk -v text="$4" \
    '!done && !/^import / && seen { print text; done = 1 } /^import / { seen = 1 } { print }' > "$dir/UndefObserve/Gen.lean"
  "${lean_cmd[@]}" -R "$dir" -o "$dir/UndefObserve/Gen.olean" "$dir/UndefObserve/Gen.lean"
  rows EvalObserve "$dir"
  grep -qx "$root true" "$dir/rows.txt" || { echo "undef-operands: mutant $name not detected" >&2; exit 1; }
  python3 -B scripts/mutation_kill_log.py --check tests/roadmap/undef-operands/check.sh \
    tests/roadmap/undef-operands/check.sh "$name"
}
mutant 'undef-null-test-by-constructor' undefIsSet 's/Zig\.optPtrIsSome/constructorIsSome/g' \
  'def constructorIsSome (o : Option Zig.Ptr) : Zig.Result Bool := pure o.isSome'
mutant 'undef-exchange-by-identity' undefExchange '' \
  'instance (priority := high) : Zig.AtomicPtrVal Zig.Ptr := { (inferInstance : Zig.AtomicPtrVal Zig.Ptr) with isUndef := fun _ => false }'
echo "undef-operands: ok"
