#!/usr/bin/env bash
# C14: `Thread.ResetEvent.timedWait` and `std.time.Timer` of the older std (README.md).
#   check.sh   0.15.2, 0.14.1: std's event with `timedWait` in the translation of event_timed.zig meets
#              its contract under the hypothesis on the clock (Spec.lean), and the runs hold (Runs.lean).
#              0.15.2: the retained EventTimed/Gen.lean is that translation, the claims beyond the
#              contract fail (Neg.lean), and so does each mutant, in the proof and in a run
#              (mutations.py). Standard axioms only. Needs a built translator; builds what the Lean
#              files import: run it under scripts/build-guard.py. No compiler
#              (`scripts/fixture-exports.py export event-timed` makes the exports).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/event-timed
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-event-timed.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check event-timed
python3 -B scripts/lean-deps.py --build "$here"
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
base_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# use VERSION: the modules that follow are over this version's translation.
use() {
  version=$1 root=$work/$1
  mkdir -p "$root/EventTimed"
  export LEAN_PATH="$root:$base_path"
}
# build MODULE: elaborate the module of the current version.
build() {
  "${lean_cmd[@]}" -R "$root" -o "$root/EventTimed/$1.olean" "$root/EventTimed/$1.lean"
}
# proofs MODULE...: each module elaborates, with only the standard axioms in every theorem and
# definition (an instance of a contract is a definition).
proofs() {
  local module names
  for module in "$@"; do
    names=$(grep -oE '^(theorem|def) [^ :({[]+' "$here/EventTimed/$module.lean" | sed 's/.* //')
    { cat "$here/EventTimed/$module.lean"; echo
      for name in $names; do echo "#print axioms EventTimed.$module.$name"; done
    } >"$root/EventTimed/$module.lean"
    build "$module" > "$work/$module.txt" 2>&1 || { cat "$work/$module.txt" >&2; exit 1; }
    python3 - "$work/$module.txt" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
    echo "event-timed: $version: $module holds"
  done
}

# The futex, timer, deadline and event instances of Proofs/Threadsync, over this translation.
instances() { sed -n '/^-- BEGIN case instances/,/^-- END case instances/p' "Proofs/Threadsync/$1.lean"; }
for v in 0.14.1 0.15.2; do
  use "$v"
  "$translator" "$here/air/$v" -o "$root/EventTimed/Gen.lean" \
    --namespace EventTimed --prefix event_timed.
  { cat <<'LEAN'
import EventTimed.Gen
import Proofs.Threadsync.Deadline
import Proofs.Threadsync.EventCode
import ZigLean.Sep.Mem.TryBlock
import ZigLean.Sep.Std.ThreadDeadline
import ZigLean.Sep.Std.ThreadFutexTimed
import ZigLean.Sep.Std.ThreadTimer

namespace EventTimed.Spec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Os Threadsync EventTimed

namespace Futex
LEAN
    instances Futex; echo 'end Futex'
    echo 'namespace Timer'; instances Timer; echo 'end Timer'
    instances DeadlineInit; instances Event; instances DeadlineTimed
    echo 'end EventTimed.Spec'
  } > "$root/EventTimed/Base.lean"
  build Gen; build Base
  proofs Spec Runs
  # Base is made here, so Spec is no module of the fixture's library: the audit (axioms, sorry, kernel
  # replay) of Spec and Runs runs here, under a root that gives them another package than the modules of
  # $root that they import.
  for module in Spec Runs; do
    python3 -B scripts/theorem_universe.py gate "$here/EventTimed/$module.lean" \
      --root "$here/EventTimed" \
      --lean-path "$root" --output-dir "$work/universe/$v/$module" --replay-cache "$work/replay.json"
  done
done
cmp "$root/EventTimed/Gen.lean" "$here/EventTimed/Gen.lean"

# The claims beyond the contract fail (the file's doc).
status=0
"${lean_cmd[@]}" -R "$root" "$here/EventTimed/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$work/neg.txt" "$status" "$here/EventTimed/Neg.lean" <<'PY'
import sys
sys.path.insert(0, "scripts")
from lean_mutant import error_decls
text, status, source = open(sys.argv[1]).read(), sys.argv[2], sys.argv[3]
decls, stray = error_decls(text, source)
assert status != "0" and not stray and text.count(": error") == 2, text
assert decls == {"timeout_not_set", "never_times_out"}, text
goals = [line.strip() for line in text.splitlines() if line.startswith("⊢")]
assert goals == ["⊢ ¬E.IsSet m'", "⊢ False"], text
print("event-timed: Neg: neither 'nobody set the event' nor 'never a timeout' is provable")
PY
python3 -B "$here/mutations.py" run "$root"
echo 'event-timed: ok'
