#!/usr/bin/env bash
# C14: a waiter that leaves std's cancelable `Io.Condition.wait` (README.md).
#   check.sh   the deadlocking runs of 0.16.0's translation (CondCancel/Gen.lean, retained; the
#              runs in CondCancel/Runs.lean, kernel-computed, standard axioms only), and the rejection
#              of 0.17.1's `wait` in both `--io-model` modes. Needs a built translator; builds
#              what Runs.lean imports: run it under scripts/build-guard.py. No compiler
#              (`scripts/fixture-exports.py export cond-cancel` makes the exports).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/cond-cancel
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-cancel.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check cond-cancel
python3 -B scripts/lean-deps.py --build "$here"

# 0.17.1's `wait` is `waitTimeout(.none)`, whose code reads the clock: no hand model (the default
# mode) and no slot contract (`--io-model translated`). A mode that admits it must first have the
# contract, so this rejection is the gate.
rejected() { # NAME WANT FLAG...
  local name=$1 want=$2; shift 2
  if "$translator" "$here/air/0.17.1" -o "$work/$name.lean" --namespace CondCancel \
      --prefix cond_cancel. "$@" > "$work/$name.log" 2>&1; then
    echo "0.17.1 ($name): the cancelable wait was expected to be rejected" >&2; exit 1
  fi
  grep -qF "$want" "$work/$name.log" || {
    cat "$work/$name.log" >&2; echo "0.17.1 ($name): rejected for another reason" >&2; exit 1; }
}
rejected std '(`std.Io`), which has no fields in the model'
rejected translated 'no contract for std.Io.now' --io-model translated --profile abi64-le-v1 \
  --model-registry tests/roadmap/io-open/registry.json
echo 'cond-cancel 0.17.1: rejected in both modes (the clock of Io.Condition.waitTimeout)'

mkdir "$work/CondCancel"
"$translator" "$here/air/0.16.0" -o "$work/CondCancel/Gen.lean" --namespace CondCancel \
  --prefix cond_cancel.
cmp "$work/CondCancel/Gen.lean" "$here/CondCancel/Gen.lean"
theorems=(cancelThenWait_lost cancelWhileSignaled_lost cancelThenWait_undelivered)
{ cat "$here/CondCancel/Runs.lean"; echo
  printf '#print axioms CondCancel.Runs.%s\n' "${theorems[@]}"; } > "$work/CondCancel/Runs.lean"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
"${lean_cmd[@]}" -R "$work" -o "$work/CondCancel/Gen.olean" "$work/CondCancel/Gen.lean"
"${lean_cmd[@]}" -R "$work" "$work/CondCancel/Runs.lean" | tee "$work/runs.log"
[ "$(grep -c 'depends on axioms' "$work/runs.log")" -eq "${#theorems[@]}" ] ||
  { echo 'Runs.lean: an axiom report is missing' >&2; exit 1; }
if grep -E 'sorryAx|ofReduceBool|trustCompiler' "$work/runs.log"; then
  echo 'Runs.lean: an axiom outside the standard three' >&2; exit 1
fi
echo 'cond-cancel: 0.16.0 loses a wake-up and a cancelation; 0.17.1 is rejected'
