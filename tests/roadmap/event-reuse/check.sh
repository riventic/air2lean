#!/usr/bin/env bash
# C14: an `Io.Event` and a `Thread.WaitGroup` used twice (README.md).
#   check.sh   0.17.1: event_reuse.zig translates under `--io-model translated` to the retained
#              EventReuse/Gen.lean, the client is proved from the contracts for every `Io`
#              (Spec.lean, Client.lean), two runs complete (Runs.lean), a claim beyond the contract
#              fails (Neg.lean), and so does each mutant, in the proof and in a run (mutations.py).
#              The same for the wait with a timeout (Timed.lean, TimedClient.lean, TimedRuns.lean,
#              TimedNeg.lean), and for a solver with a budget that waits between its steps (Paused.lean,
#              PausedClient.lean, PausedRuns.lean, PausedNeg.lean).
#              0.16.0: the same Lean files hold over its translation, with Timed016.lean and
#              TimedRuns016.lean for the wait with a timeout, whose code differs.
#              0.15.2, 0.14.1: std's `Thread.WaitGroup` in the translation of group.zig, with `reset`
#              and `isDone`, meets the contract (GroupSpec.lean). The client is proved from the
#              contracts (GroupClient.lean), a run completes (GroupRuns.lean), and each mutant of the
#              client fails, in the proof and in the run (group_mutations.py).
#              Standard axioms only. Needs a built translator; builds what the Lean files import: run
#              it under scripts/build-guard.py. No compiler (`scripts/fixture-exports.py export
#              event-reuse` makes the exports).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/event-reuse
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-event-reuse.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check event-reuse
python3 -B scripts/lean-deps.py --build tests/roadmap/event-reuse
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
base_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# use VERSION: the modules that follow are over this version's translation.
use() {
  version=$1 root=$work/$1
  mkdir -p "$root/EventReuse"
  export LEAN_PATH="$root:$base_path"
}
# build MODULE: elaborate the module of the current version.
build() {
  "${lean_cmd[@]}" -R "$root" -o "$root/EventReuse/$1.olean" "$root/EventReuse/$1.lean"
}
# proofs MODULE...: each module elaborates, with only the standard axioms in every theorem and
# definition of its namespace (an instance of a contract is a definition).
proofs() {
  local module names space
  for module in "$@"; do
    space=$(sed -n '/^namespace /{s///p;q;}' "$here/EventReuse/$module.lean")
    names=$(grep -oE '^(@\[reducible\] |noncomputable )?(theorem|def) [^ :({[]+' \
      "$here/EventReuse/$module.lean" | sed 's/.* //')
    { cat "$here/EventReuse/$module.lean"; echo
      for name in $names; do echo "#print axioms $space.$name"; done
    } >"$root/EventReuse/$module.lean"
    build "$module" > "$work/$module.txt" 2>&1 || { cat "$work/$module.txt" >&2; exit 1; }
    python3 - "$work/$module.txt" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
    echo "event-reuse: $version: $module holds"
  done
}

# audit MODULE...: the audit (axioms, sorry, kernel replay) of modules that import one that this
# script makes, so they are no modules of the fixture's library. The root gives them another package
# than the modules of $root that they import.
audit() {
  local module
  for module in "$@"; do
    python3 -B scripts/theorem_universe.py gate "$here/EventReuse/$module.lean" \
      --root "$here/EventReuse" --lean-path "$root" \
      --output-dir "$work/universe/$version/$module" --replay-cache "$work/replay.json"
  done
}

for v in 0.17.1 0.16.0; do
  use "$v"
  "$translator" "$here/air/$v" -o "$root/EventReuse/Gen.lean" --namespace EventReuse \
    --prefix event_reuse. --profile abi64-le-v1 \
    --model-registry "$here/registry.json" --io-model translated
  build Gen
  proofs Spec Client
  if [ "$v" = 0.17.1 ]; then
    proofs Timed TimedClient Runs TimedRuns
  else
    # Timed016 names its Spec by the version, because the fixture's library is over 0.17.1.
    echo 'import EventReuse.Spec' > "$root/EventReuse/Spec016.lean"
    echo 'import EventReuse.Timed016' > "$root/EventReuse/Timed.lean"
    build Spec016; proofs Timed016; build Timed
    proofs TimedClient Runs TimedRuns016
    audit Timed016 TimedRuns016
  fi
  proofs Paused PausedClient PausedRuns
done
use 0.17.1
cmp "$root/EventReuse/Gen.lean" "$here/EventReuse/Gen.lean"

# neg MODULE GOAL...: each claim beyond the contract fails with its own open goal (the file's doc).
neg() {
  local module=$1 status=0; shift
  "${lean_cmd[@]}" -R "$root" "$here/EventReuse/$module.lean" > "$work/neg.txt" 2>&1 || status=$?
  python3 - "$work/neg.txt" "$status" "$module" "$@" <<'PY'
import re, sys
text, status, module, goals = open(sys.argv[1]).read(), sys.argv[2], sys.argv[3], sys.argv[4:]
errors = re.findall(rf"^\S*{module}\.lean:\d+:\d+: error.*", text, re.M)
found = [" ".join(g.split()) for g in re.findall(r"^⊢ (.*)$", text, re.M)]
assert status != "0" and len(errors) == len(goals) and all("unsolved goals" in e for e in errors), text
assert found == goals, text
print(f"event-reuse: {module}: no claim beyond the contract is provable ({len(goals)})")
PY
}
neg Neg False
neg TimedNeg "¬(G' 1).snd.Pst" 'Except.error "Timeout" = Except.error "Canceled"' 'FEvent.SleepLive L✝ E✝ P✝ t g'
neg PausedNeg 'Verdict.capped ≠ Verdict.capped' "(G' 0).snd.ph = Ph.s1"
python3 -B "$here/mutations.py" run "$root"

# The futex, event and mutex instances of Proofs/Threadsync, over this translation.
instances() { sed -n '/^-- BEGIN case instances/,/^-- END case instances/p' "Proofs/Threadsync/$1.lean"; }
for v in 0.15.2 0.14.1; do
  use "$v"
  "$translator" "$here/air-group/$v" -o "$root/EventReuse/Group.lean" \
    --namespace EventReuse.Group --prefix group.
  { cat <<'LEAN'
import EventReuse.Group
import Proofs.Threadsync.Deadline
import Proofs.Threadsync.EventCode
import ZigLean.Sep.Std.ThreadFutexTimed
import ZigLean.Sep.Std.ThreadMutex

namespace EventReuse.GroupSpec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Threadsync EventReuse.Group

namespace Futex
LEAN
    instances Futex; echo 'end Futex'
    instances DeadlineInit; instances Event; instances ThreadMutex
    echo 'end EventReuse.GroupSpec'
  } > "$root/EventReuse/GroupBase.lean"
  # GroupBase is made here, so the build of the fixture's own files above does not see its imports.
  python3 -B scripts/lean-deps.py --build "$root/EventReuse/GroupBase.lean"
  build Group; build GroupBase
  proofs GroupSpec GroupClient GroupRuns
  audit GroupSpec GroupClient GroupRuns
  python3 -B "$here/group_mutations.py" run "$root"
done
echo 'event-reuse: ok'
