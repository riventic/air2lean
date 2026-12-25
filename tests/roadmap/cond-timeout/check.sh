#!/usr/bin/env bash
# C14: std's `Io.Condition.waitTimeout` of 0.17.1 (README.md).
#   check.sh   cond_timeout.zig translates under `--io-model translated` to the retained Gen.lean, std's
#              condition is a `CondTimedImpl` for every `Io` (Spec.lean), the client is proved from the
#              contract (Client.lean) and the runs are kernel-computed (Runs.lean). Two claims beyond the
#              contract fail (Neg.lean). Each mutant of the wait breaks the proof, and a run then has
#              another outcome (mutations.py). The default mode rejects the wait.
#              Standard axioms only. Needs a built translator; builds what the Lean files import: run
#              it under scripts/build-guard.py. No compiler (`scripts/fixture-exports.py export
#              cond-timeout` makes the exports).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/cond-timeout
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-timeout.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check cond-timeout
python3 -B scripts/lean-deps.py --build tests/roadmap/cond-timeout
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
root=$work/root
mkdir -p "$root/CondTimeout"
export LEAN_PATH="$root:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

# gen MODULE AIR FLAG...: the translation is the retained one, and elaborates.
gen() {
  local module=$1 air=$2; shift 2
  "$translator" "$here/$air" -o "$root/CondTimeout/$module.lean" "$@"
  cmp "$root/CondTimeout/$module.lean" "$here/CondTimeout/$module.lean"
  "${lean_cmd[@]}" -R "$root" -o "$root/CondTimeout/$module.olean" "$root/CondTimeout/$module.lean"
}
# proofs MODULE: the module elaborates, with only the standard axioms in every theorem and
# definition (an instance of a contract is a definition).
proofs() {
  local source="$here/CondTimeout/$1.lean" out="$work/$1.txt" names
  names=$(grep -oE '^(@\[reducible\] )?(theorem|def) [^ :({[]+' "$source" | sed 's/.* //')
  { cat "$source"; echo
    for name in $names; do echo "#print axioms CondTimeout.$1.$name"; done
  } > "$root/CondTimeout/$1.lean"
  "${lean_cmd[@]}" -R "$root" -o "$root/CondTimeout/$1.olean" "$root/CondTimeout/$1.lean" \
    > "$out" 2>&1 || { cat "$out" >&2; exit 1; }
  python3 - "$out" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
  echo "cond-timeout: $1 holds"
}

flags=(--namespace CondTimeout --prefix cond_timeout.)
gen Gen air/0.17.1 "${flags[@]}" --profile abi64-le-v1 \
  --model-registry tests/roadmap/io-open/registry-futex.json --io-model translated
for module in Spec Client Runs; do proofs "$module"; done

# The default mode has no model of the clock that `waitTimeout` reads.
if "$translator" "$here/air/0.17.1" -o "$work/std.lean" "${flags[@]}" > "$work/std.log" 2>&1; then
  echo 'the default mode was expected to reject the wait with a timeout' >&2; exit 1
fi
grep -qF '(`std.Io`), which has no fields in the model' "$work/std.log" || {
  cat "$work/std.log" >&2; echo 'the default mode rejects the wait for another reason' >&2; exit 1; }

# Each claim beyond the contract fails with its own open goal (the file's doc).
status=0
"${lean_cmd[@]}" -R "$root" "$here/CondTimeout/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$work/neg.txt" "$status" <<'PY'
import re, sys
text, status = open(sys.argv[1]).read(), sys.argv[2]
errors = re.findall(r"^\S*Neg\.lean:\d+:\d+: error.*", text, re.M)
goals = [" ".join(g.split()) for g in re.findall(r"^⊢ (.*)$", text, re.M)]
assert status != "0" and len(errors) == 2 and all("unsolved goals" in e for e in errors), text
assert goals == ["(G' 1).snd.ph = Ph.lk", 'Except.error "Timeout" = Except.error "Canceled"'], text
print("cond-timeout: Neg: neither claim beyond the contract is provable")
PY
python3 -B "$here/mutations.py" run "$root"
echo 'cond-timeout: ok'
