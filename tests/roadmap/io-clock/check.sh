#!/usr/bin/env bash
# E03: std's clock slot `Io.Threaded.now` over the OS (premise OSK-01; README.md).
#   check.sh   ioclock.zig translates under `--io-model translated` for 0.17.1 and 0.16.0 on
#              x86_64-linux (the retained Gen.lean), aarch64-linux and aarch64-macos. One proof text
#              holds over all of them: the slot meets the clock contract with order, clients of every
#              such `Io` are proved from the contract, and one runs over the vtable of
#              `Io.Threaded.io` (Clock.lean). So does one whose threads read the clock with no lock
#              (Threads.lean). The kernel computes the runs (Runs.lean), and they refute
#              the contract for the wrong clocks (Limits.lean).
#              Four claims beyond the contract fail (Neg.lean), and so does each mutant (mutations.py).
#              Standard axioms only. Needs a built translator; builds what the Lean files import: run
#              it under scripts/build-guard.py. No compiler (`scripts/fixture-exports.py export
#              io-clock` makes the exports).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/io-clock
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-io-clock.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check io-clock
python3 -B "$here/mutations.py" --self-test
python3 -B scripts/lean-deps.py --build tests/roadmap/io-clock
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
lean_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# use AIR: the modules over the exports of the target AIR.
use() { root=$work/$1; mkdir -p "$root"; export LEAN_PATH="$root:$lean_path"; }
# gen AIR VERSION: the translation elaborates. The one of x86_64-linux is the retained one.
gen() {
  local dir=IoClock/V${2//./_}
  mkdir -p "$root/$dir"
  "$translator" "$here/$1/$2" -o "$root/$dir/Gen.lean" --namespace "${dir/\//.}" --prefix ioclock. \
    --profile abi64-le-v1 --model-registry tests/roadmap/io-open/registry.json --io-model translated
  [ "$1" != air ] || cmp "$root/$dir/Gen.lean" "$here/$dir/Gen.lean"
  "${lean_cmd[@]}" -R "$root" -o "$root/$dir/Gen.olean" "$root/$dir/Gen.lean"
}
# proofs AIR VERSION MODULE: the module elaborates, with only the standard axioms in every theorem.
proofs() {
  local dir=IoClock/V${2//./_} name names out
  local source="$here/$dir/$3.lean"
  out="$work/$1-$2-$3.txt"
  names=$(sed -nE 's/^theorem ([^ :({[]+).*/\1/p' "$source")
  { cat "$source"; echo
    for name in $names; do echo "#print axioms ${dir/\//.}.$3.$name"; done
  } > "$root/$dir/$3.lean"
  "${lean_cmd[@]}" -R "$root" -o "$root/$dir/$3.olean" "$root/$dir/$3.lean" \
    > "$out" 2>&1 || { cat "$out" >&2; exit 1; }
  python3 - "$out" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
  echo "io-clock: $1/$2: $3 holds"
}

# The proofs are written for 0.17.1; the 0.16.0 ones are them with that version's names and addresses.
for module in Clock Runs Threads Limits; do
  python3 -B scripts/fixtures.py instance "$here/IoClock/V0_17_1/$module.lean" --subst V0_17_1=V0_16_0
done
for air in air-a64 air-macos air; do
  use "$air"
  for version in 0.17.1 0.16.0; do
    gen "$air" "$version"
    for module in Expected Clock Runs Threads Limits; do proofs "$air" "$version" "$module"; done
  done
done
# From here on $root is the one of x86_64-linux.

# The default mode has no model of the `Io` value that the clients read.
if "$translator" "$here/air/0.17.1" -o "$work/std.lean" --namespace IoClock --prefix ioclock. \
    > "$work/std.log" 2>&1; then
  echo 'the default mode was expected to reject the clients' >&2; exit 1
fi
grep -qF '(`std.Io`), which has no fields in the model' "$work/std.log" || {
  cat "$work/std.log" >&2; echo 'the default mode rejects the clients for another reason' >&2; exit 1; }

# Each claim beyond the contract fails with its own open goal (the file's doc).
status=0
"${lean_cmd[@]}" -R "$root" "$here/IoClock/V0_17_1/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$work/neg.txt" "$status" <<'PY'
import re, sys
text, status = open(sys.argv[1]).read(), sys.argv[2]
errors = re.findall(r"^\S*Neg\.lean:\d+:\d+: error.*", text, re.M)
goals = [" ".join(re.sub("✝[¹²³⁴⁵⁶⁷⁸⁹⁰]*", "", g).split()) for g in re.findall(r"^⊢ (.*)$", text, re.M)]
assert status != "0" and len(errors) == 4 and all("unsolved goals" in e for e in errors), text
assert goals == [
    "0 ≤ (i8.nanoseconds - i8.nanoseconds).toInt", "nanos v = ↑(HasEnv.env.clock k n)",
    "HasEnv.env.clock k i = HasEnv.env.clock k n",
    "v.nanoseconds.toInt ≤ v.nanoseconds.toInt"], text  # of the two threads
print("io-clock: Neg: no claim beyond the contract is provable")
PY
python3 -B "$here/mutations.py" run "$root"
echo 'io-clock: ok'
