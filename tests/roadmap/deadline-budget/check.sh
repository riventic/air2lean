#!/usr/bin/env bash
# C04: a solver under a time budget on a monotone clock, over the translated `std.Io` (contract
# `clockOrdPre`, ZigLean/Sep/Iface/ClockIface.lean).
#   check.sh   deadline_budget.zig translates under `--io-model translated` for 0.17.1 (the retained
#              Gen.lean) and 0.16.0. Over both, `solveUntil` and `solveWithin` meet their specification for
#              every `Io` with a monotone clock and every solver (Client.lean), and a clock and a solver of
#              the program meet the contracts (Toy.lean). Standard axioms only.
#              A claim beyond the contracts fails (Neg.lean), and so does each mutant (mutations.py).
#              Needs a built translator; builds what the Lean files import: run it under
#              scripts/build-guard.py. No compiler (`scripts/fixture-exports.py export deadline-budget`
#              makes the exports).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/deadline-budget
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-deadline-budget.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check deadline-budget
python3 -B "$here/mutations.py" --self-test
python3 -B scripts/lean-deps.py --build tests/roadmap/deadline-budget
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
lean_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# proofs VERSION MODULE: the module elaborates, with only the standard axioms in every theorem.
proofs() {
  local source="$here/DeadlineBudget/$2.lean" out="$work/$1-$2.txt" name names
  names=$(sed -nE 's/^(@\[[^]]*\] )?theorem ([^ :({[]+).*/\2/p' "$source")
  { cat "$source"; echo
    for name in $names; do echo "#print axioms DeadlineBudget.$2.$name"; done
  } > "$root/DeadlineBudget/$2.lean"
  "${lean_cmd[@]}" -R "$root" -o "$root/DeadlineBudget/$2.olean" "$root/DeadlineBudget/$2.lean" \
    > "$out" 2>&1 || { cat "$out" >&2; exit 1; }
  python3 - "$out" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n > 0, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
  echo "deadline-budget: $1: $2 holds"
}

for version in 0.16.0 0.17.1; do
  root=$work/$version
  mkdir -p "$root/DeadlineBudget"
  export LEAN_PATH="$root:$lean_path"
  "$translator" "$here/air/$version" -o "$root/DeadlineBudget/Gen.lean" --namespace DeadlineBudget \
    --prefix deadline_budget. --model-registry "$here/registry.json" --io-model translated
  "${lean_cmd[@]}" -R "$root" -o "$root/DeadlineBudget/Gen.olean" "$root/DeadlineBudget/Gen.lean" > /dev/null
  for module in Client Toy; do proofs "$version" "$module"; done
done
# From here on $root is the one of 0.17.1.
cmp "$root/DeadlineBudget/Gen.lean" "$here/DeadlineBudget/Gen.lean"

# The claim beyond the contracts fails with its own open goal (the file's doc).
status=0
"${lean_cmd[@]}" -R "$root" "$here/DeadlineBudget/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$work/neg.txt" "$status" <<'PY'
import re, sys
text, status = open(sys.argv[1]).read(), sys.argv[2]
errors = re.findall(r"^\S*Neg\.lean:\d+:\d+: error.*", text, re.M)
goals = re.findall(r"^⊢ (.*)$", text, re.M)
assert status != "0" and len(errors) == 1 and "unsolved goals" in errors[0], text
assert goals == ["Verdict.expired ≠ Verdict.expired"], text
print("deadline-budget: Neg: 'the budget is never used up' is not provable")
PY
python3 -B "$here/mutations.py" run "$root"
echo 'deadline-budget: ok'
