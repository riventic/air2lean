#!/usr/bin/env bash
# C14: an `Io.Event` and a `Thread.WaitGroup` used twice (README.md).
#   check.sh   0.17.1: event_reuse.zig translates under `--io-model translated` to the retained
#              EventReuse/Gen.lean, the client is proved from the contracts for every `Io`
#              (Spec.lean, Client.lean), two runs complete (Runs.lean), a claim beyond the contract
#              fails (Neg.lean), and so does each mutant, in the proof and in a run (mutations.py).
#              0.16.0: the same Lean files hold over its translation.
#              0.15.2, 0.14.1: std's `Thread.WaitGroup` in the translation of group.zig, with `reset`
#              and `isDone`, meets the contract (GroupSpec.lean), and a run completes (GroupRuns.lean).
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
python3 -B scripts/lean-deps.py --build "$here"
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
# definition (an instance of a contract is a definition).
proofs() {
  local module names
  for module in "$@"; do
    names=$(grep -oE '^(@\[reducible\] |noncomputable )?(theorem|def) [^ :({[]+' \
      "$here/EventReuse/$module.lean" | sed 's/.* //')
    { cat "$here/EventReuse/$module.lean"; echo
      for name in $names; do echo "#print axioms EventReuse.$module.$name"; done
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

for v in 0.17.1 0.16.0; do
  use "$v"
  "$translator" "$here/air/$v" -o "$root/EventReuse/Gen.lean" --namespace EventReuse \
    --prefix event_reuse. --profile abi64-le-v1 \
    --model-registry tests/roadmap/io-open/registry-futex.json --io-model translated
  cp "$here"/EventReuse/{Protocol,Steps,Ops}.lean "$root/EventReuse/"
  for module in Gen Protocol Steps Ops; do build "$module"; done
  proofs Spec Client Runs
done
use 0.17.1
cmp "$root/EventReuse/Gen.lean" "$here/EventReuse/Gen.lean"

# The claim beyond the contract fails (the file's doc).
status=0
"${lean_cmd[@]}" -R "$root" "$here/EventReuse/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$work/neg.txt" "$status" <<'PY'
import re, sys
text, status = open(sys.argv[1]).read(), sys.argv[2]
errors = re.findall(r"^\S*Neg\.lean:\d+:\d+: error.*", text, re.M)
assert status != "0" and len(errors) == 1 and "unsolved goals" in errors[0], text
assert text.count("⊢") == 1 and "⊢ False" in text, text
print("event-reuse: Neg: a first wait that sees the second round is not provable")
PY
python3 -B "$here/mutations.py" run "$root"

# The futex and event instances of Proofs/Threadsync, over this translation.
instances() { sed -n '/^-- BEGIN case instances/,/^-- END case instances/p' "Proofs/Threadsync/$1.lean"; }
for v in 0.15.2 0.14.1; do
  use "$v"
  "$translator" "$here/air-group/$v" -o "$root/EventReuse/Group.lean" \
    --namespace EventReuse.Group --prefix group.
  { cat <<'LEAN'
import EventReuse.Group
import Proofs.Threadsync.Deadline
import Proofs.Threadsync.EventCode
import ZigLean.Sep.Std.ThreadFutex

namespace EventReuse.GroupSpec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Threadsync EventReuse.Group

namespace Futex
LEAN
    instances Futex; echo 'end Futex'; instances DeadlineInit; instances Event
    echo 'end EventReuse.GroupSpec'
  } > "$root/EventReuse/GroupBase.lean"
  # GroupBase is made here, so the build of the fixture's own files above does not see its imports.
  python3 -B scripts/lean-deps.py --build "$root/EventReuse/GroupBase.lean"
  build Group; build GroupBase
  proofs GroupSpec GroupRuns
  # GroupBase is made here, so these two are no modules of the fixture's library: their audit
  # (axioms, sorry, kernel replay) runs here, under a root that gives them another package than
  # the modules of $root that they import.
  for module in GroupSpec GroupRuns; do
    python3 -B scripts/theorem_universe.py gate "$here/EventReuse/$module.lean" \
      --root "$here/EventReuse" \
      --lean-path "$root" --output-dir "$work/universe/$v/$module" --replay-cache "$work/replay.json"
  done
done
echo 'event-reuse: ok'
