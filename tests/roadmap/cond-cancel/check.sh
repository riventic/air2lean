#!/usr/bin/env bash
# C14: a waiter that leaves std's cancelable `Io.Condition.wait` (README.md).
#   check.sh   0.17.1: receive.zig translates under `--io-model translated`, std's condition is a
#              `CondCancelImpl` and the client is proved from the contract (CondCancel/Receive*.lean),
#              the claims beyond the contract fail (ReceiveNeg.lean), and so does each mutant of
#              `deregister`, in the proof and in a run (mutations.py). The default mode rejects the
#              wait.
#              0.16.0: the deadlocking runs of its translation (CondCancel/Gen.lean, retained;
#              CondCancel/Runs.lean, kernel-computed).
#              Standard axioms only. Needs a built translator; builds what the Lean files import: run
#              it under scripts/build-guard.py. No compiler (`scripts/fixture-exports.py export
#              cond-cancel` makes the exports).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/cond-cancel
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-cancel.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check cond-cancel
python3 -B scripts/lean-deps.py --build "$here"
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
root=$work/root
mkdir -p "$root/CondCancel"
export LEAN_PATH="$root:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

# gen MODULE AIR FLAG...: the translation is the retained one, and elaborates.
gen() {
  local module=$1 air=$2; shift 2
  "$translator" "$here/$air" -o "$root/CondCancel/$module.lean" "$@"
  cmp "$root/CondCancel/$module.lean" "$here/CondCancel/$module.lean"
  "${lean_cmd[@]}" -R "$root" -o "$root/CondCancel/$module.olean" "$root/CondCancel/$module.lean"
}
# proofs MODULE: the module elaborates, with only the standard axioms in every theorem and
# definition (an instance of a contract is a definition).
proofs() {
  local source="$here/CondCancel/$1.lean" out="$work/$1.txt" names
  names=$(grep -oE '^(@\[reducible\] )?(theorem|def) [^ :({[]+' "$source" | sed 's/.* //')
  { cat "$source"; echo
    for name in $names; do echo "#print axioms CondCancel.$1.$name"; done
  } > "$root/CondCancel/$1.lean"
  "${lean_cmd[@]}" -R "$root" -o "$root/CondCancel/$1.olean" "$root/CondCancel/$1.lean" \
    > "$out" 2>&1 || { cat "$out" >&2; exit 1; }
  python3 - "$out" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
  echo "cond-cancel: $1 holds"
}

gen Gen air/0.16.0 --namespace CondCancel --prefix cond_cancel.
proofs Runs

# The default mode has no model of the clock that `waitTimeout` can read.
if "$translator" "$here/air/0.17.1" -o "$work/std.lean" --namespace CondCancel \
    --prefix cond_cancel. > "$work/std.log" 2>&1; then
  echo '0.17.1: the default mode was expected to reject the cancelable wait' >&2; exit 1
fi
grep -qF '(`std.Io`), which has no fields in the model' "$work/std.log" || {
  cat "$work/std.log" >&2; echo '0.17.1: rejected for another reason' >&2; exit 1; }

gen Receive air-receive/0.17.1 --namespace CondCancel.Receive --prefix receive. \
  --profile abi64-le-v1 --model-registry tests/roadmap/io-open/registry-futex.json \
  --io-model translated
for module in ReceiveSpec ReceiveClient ReceiveRuns; do proofs "$module"; done

# Every theorem of ReceiveNeg.lean fails, at its obstruction (the file's doc).
status=0
"${lean_cmd[@]}" -R "$root" "$here/CondCancel/ReceiveNeg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$here/CondCancel/ReceiveNeg.lean" "$work/neg.txt" "$status" <<'PY'
import re, sys
source, text, status = open(sys.argv[1]).read().splitlines(), open(sys.argv[2]).read(), sys.argv[3]
def theorem_at(n):
    return next(m.group(1) for line in reversed(source[:n]) if (m := re.match(r"theorem (\S+)", line)))
errors = {theorem_at(int(m.group(1))) for m in re.finditer(r"ReceiveNeg\.lean:(\d+):\d+: error", text)}
want = {m.group(1) for line in source if (m := re.match(r"theorem (\S+)", line))}
assert status != "0" and errors == want, f"ReceiveNeg.lean: failing {sorted(errors)}, want {sorted(want)}\n{text}"
print(f"cond-cancel: ReceiveNeg: {len(want)} claims beyond the contract fail")
PY
python3 -B "$here/mutations.py" run "$root"
echo 'cond-cancel: ok'
