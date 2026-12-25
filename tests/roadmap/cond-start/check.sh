#!/usr/bin/env bash
# C14: a condition and a reader/writer lock start after a join and beside a thread that waits at
# another futex (CondStart.lean), what the starts still refuse, the reader/writer lock's clause on
# a reader away from both mutexes (RwLockAway.lean), and the mutants of both (mutations.py).
# Runs no compiler; builds what the Lean files import: run it under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/cond-start
python3 -B "$dir/mutations.py" --self-test
python3 -B scripts/lean-deps.py --build tests/roadmap/cond-start
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-start.XXXXXX")
trap 'rm -rf "$work"' EXIT
for file in CondStart RwLockAway; do
  "${lean_cmd[@]}" "$dir/$file.lean" | tee "$work/$file.log"
  if grep -E 'sorryAx|ofReduceBool|trustCompiler' "$work/$file.log"; then
    echo "$file.lean: an axiom outside the expected three" >&2; exit 1
  fi
done
python3 -B "$dir/mutations.py" run "$work"
echo 'cond-start: the starts hold after a join and beside a foreign waiter; the refusals and mutants hold'
