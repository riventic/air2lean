#!/usr/bin/env bash
# C14: a mutex and a condition that start after a join (README.md).
#   check.sh   0.17.1: cond_late.zig translates under `--io-model translated` to the retained
#              CondLate/Gen.lean, the client is proved from the contracts for every `Io` (Spec.lean,
#              Cond.lean, Client.lean), and runs are kernel-computed, one of them a data race of a wrong
#              client (Runs.lean). A claim beyond the contract fails (Neg.lean), and so does each mutant
#              (mutations.py).
#              0.16.0: the same Lean files hold over its translation, with Cond016.lean for the condition,
#              whose code differs.
#              Standard axioms only. Needs a built translator; builds what the Lean files import: run
#              it under scripts/build-guard.py. No compiler (`scripts/fixture-exports.py export
#              cond-late` makes the exports).
#   check.sh --native VERSION   on an aarch64-macos host: native.zig, built by the stock Zig VERSION
#              (AIR2LEAN_ZIG_NATIVE), prints native.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/cond-late
if [ "${1:-}" = --native ] && [ "$#" -eq 2 ]; then
  [ "$(uname -sm)" = "Darwin arm64" ] || { echo 'cond-late: --native needs an aarch64-macos host' >&2; exit 2; }
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig $2}
  [ "$("$zig" version)" = "$2" ] || { echo "cond-late: $zig is not Zig $2" >&2; exit 2; }
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-late.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  for mode in ReleaseSafe Debug; do
    "$zig" build-exe "-O$mode" -target aarch64-macos.15.0 --cache-dir "$work/cache" \
      -femit-bin="$work/native" "$here/native.zig"
    "$work/native" 2> "$work/native.txt"
    cmp "$here/native.txt" "$work/native.txt"
    echo "cond-late: native aarch64-macos ($2, $mode) matches native.txt"
  done
  exit
fi
[ "$#" -eq 0 ] || { echo 'usage: check.sh [--native VERSION]' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-late.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check cond-late
python3 -B scripts/lean-deps.py --build tests/roadmap/cond-late
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
base_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# use VERSION: the modules that follow are over this version's translation.
use() {
  version=$1 root=$work/$1
  mkdir -p "$root/CondLate"
  export LEAN_PATH="$root:$base_path"
}
# build MODULE: elaborate the module of the current version.
build() {
  "${lean_cmd[@]}" -R "$root" -o "$root/CondLate/$1.olean" "$root/CondLate/$1.lean"
}
# proofs MODULE...: each module elaborates, with only the standard axioms in every theorem and
# definition of its namespace (an instance of a contract is a definition).
proofs() {
  local module names space
  for module in "$@"; do
    space=$(sed -n '/^namespace /{s///p;q;}' "$here/CondLate/$module.lean")
    names=$(grep -oE '^(@\[reducible\] |noncomputable )?(theorem|def) [^ :({[]+' \
      "$here/CondLate/$module.lean" | sed 's/.* //')
    { cat "$here/CondLate/$module.lean"; echo
      for name in $names; do echo "#print axioms $space.$name"; done
    } >"$root/CondLate/$module.lean"
    build "$module" > "$work/$module.txt" 2>&1 || { cat "$work/$module.txt" >&2; exit 1; }
    python3 - "$work/$module.txt" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
    echo "cond-late: $version: $module holds"
  done
}

for v in 0.17.1 0.16.0; do
  use "$v"
  "$translator" "$here/air/$v" -o "$root/CondLate/Gen.lean" --namespace CondLate \
    --prefix cond_late. --profile abi64-le-v1 \
    --model-registry tests/roadmap/io-open/registry-futex.json --io-model translated
  build Gen
  proofs Spec
  if [ "$v" = 0.17.1 ]; then
    proofs Cond
  else
    # Cond016 names its Spec by the version, because the fixture's library is over 0.17.1.
    echo 'import CondLate.Spec' > "$root/CondLate/Spec016.lean"
    echo 'import CondLate.Cond016' > "$root/CondLate/Cond.lean"
    build Spec016; proofs Cond016; build Cond
    # The audit (axioms, sorry, kernel replay) of the module that no library builds.
    python3 -B scripts/theorem_universe.py gate "$here/CondLate/Cond016.lean" \
      --root "$here/CondLate" --lean-path "$root" \
      --output-dir "$work/universe" --replay-cache "$work/replay.json"
  fi
  proofs Client Runs
done
use 0.17.1
cmp "$root/CondLate/Gen.lean" "$here/CondLate/Gen.lean"

# The claim beyond the contract fails with its own open goal (the file's doc).
status=0
"${lean_cmd[@]}" -R "$root" "$here/CondLate/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$work/neg.txt" "$status" "(G' 3).snd.ph.hasR = true" <<'PY'
import re, sys
text, status, goals = open(sys.argv[1]).read(), sys.argv[2], sys.argv[3:]
errors = re.findall(r"^\S*Neg\.lean:\d+:\d+: error.*", text, re.M)
found = [" ".join(g.split()) for g in re.findall(r"^⊢ (.*)$", text, re.M)]
assert status != "0" and len(errors) == len(goals) and all("unsolved goals" in e for e in errors), text
assert found == goals, text
print(f"cond-late: Neg: no claim beyond the contract is provable ({len(goals)})")
PY
python3 -B "$here/mutations.py" run "$root"
echo 'cond-late: ok'
