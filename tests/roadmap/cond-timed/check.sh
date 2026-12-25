#!/usr/bin/env bash
# C14: `Thread.Condition.timedWait` of the older std (README.md).
#   check.sh   0.15.2, 0.14.1: std's condition with `timedWait` in the translation of cond_timed.zig
#              meets its contract under the hypothesis on the clock (Spec.lean), the client is proved
#              from the contract (Client.lean) and the runs hold (Runs.lean).
#              0.15.2: the retained CondTimed/Gen.lean is that translation, the claims beyond the
#              contract fail (Neg.lean), and so does each mutant, in the proof and in a run
#              (mutations.py). Standard axioms only. Needs a built translator; builds what the Lean
#              files import: run it under scripts/build-guard.py. No compiler
#              (`scripts/fixture-exports.py export cond-timed` makes the exports).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/cond-timed
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-timed.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check cond-timed
python3 -B scripts/lean-deps.py --build "$here"
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
base_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# use VERSION: the modules that follow are over this version's translation.
use() {
  version=$1 root=$work/$1
  mkdir -p "$root/CondTimed"
  export LEAN_PATH="$root:$base_path"
}
# build MODULE: elaborate the module of the current version.
build() {
  "${lean_cmd[@]}" -R "$root" -o "$root/CondTimed/$1.olean" "$root/CondTimed/$1.lean"
}
# proofs MODULE...: each module elaborates, with only the standard axioms in every theorem and
# definition (an instance of a contract is a definition).
proofs() {
  local module names
  for module in "$@"; do
    names=$(grep -oE '^(theorem|def) [^ :({[]+' "$here/CondTimed/$module.lean" | sed 's/.* //')
    { cat "$here/CondTimed/$module.lean"; echo
      for name in $names; do echo "#print axioms CondTimed.$module.$name"; done
    } >"$root/CondTimed/$module.lean"
    build "$module" > "$work/$module.txt" 2>&1 || { cat "$work/$module.txt" >&2; exit 1; }
    python3 - "$work/$module.txt" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
    echo "cond-timed: $version: $module holds"
  done
}

# The case instances of Proofs/Threadsync, over this translation: a public module's, or a case module's of
# this version on x86_64-linux.
instances() {
  local from='1,$'
  [ $# -eq 1 ] || from="/^namespace Threadsync.CaseContracts.V${2//./_}.H_6c696e7578\$/,/^end /"
  sed -n "$from p" "Proofs/Threadsync/$1.lean" |
    sed -n '/^-- BEGIN case instances/,/^-- END case instances/p'
}
for v in 0.14.1 0.15.2; do
  use "$v"
  "$translator" "$here/air/$v" -o "$root/CondTimed/Gen.lean" \
    --namespace CondTimed --prefix cond_timed.
  { cat <<'LEAN'
import CondTimed.Gen
import Proofs.Threadsync.CondCode
import Proofs.Threadsync.Deadline
import Proofs.Threadsync.EventCode
import ZigLean.Sep.Mem.TryBlock
import ZigLean.Sep.Std.ThreadDeadline
import ZigLean.Sep.Std.ThreadFutexTimed
import ZigLean.Sep.Std.ThreadTimer

namespace CondTimed.Spec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Os Threadsync CondTimed

namespace Futex
LEAN
    instances Futex; echo 'end Futex'
    echo 'namespace Timer'; instances Timer; echo 'end Timer'
    instances DeadlineInit; instances ThreadMutex
    instances CondCases "$v"; instances EventCases "$v"; instances DeadlineTimed
    echo 'end CondTimed.Spec'
  } > "$root/CondTimed/Base.lean"
  # Base is made here, so the build of the fixture's own files above does not see its imports.
  python3 -B scripts/lean-deps.py --build "$root/CondTimed/Base.lean"
  build Gen; build Base
  proofs Spec Client Runs
  # Base is made here, so Spec and Client are no modules of the fixture's library: their audit (axioms,
  # sorry, kernel replay) runs here, under a root that gives them another package than the modules of
  # $root that they import.
  for module in Spec Client; do
    python3 -B scripts/theorem_universe.py gate "$here/CondTimed/$module.lean" --root "$here/CondTimed" \
      --lean-path "$root" --output-dir "$work/universe/$v/$module" --replay-cache "$work/replay.json"
  done
done
cmp "$root/CondTimed/Gen.lean" "$here/CondTimed/Gen.lean"

# The claims beyond the contract fail (the file's doc).
status=0
"${lean_cmd[@]}" -R "$root" "$here/CondTimed/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$work/neg.txt" "$status" "$here/CondTimed/Neg.lean" <<'PY'
import sys
sys.path.insert(0, "scripts")
from lean_mutant import error_decls
text, status, source = open(sys.argv[1]).read(), sys.argv[2], sys.argv[3]
decls, stray = error_decls(text, source)
assert status != "0" and not stray and text.count(": error") == 2, text
assert decls == {"timeout_unsignaled", "never_times_out"}, text
goals = [line.strip() for line in text.splitlines() if line.startswith("⊢")]
assert goals == ["⊢ (G' 1).snd.ph = Ph.lk", "⊢ Except.error \"Timeout\" = Except.ok 7"], text
print("cond-timed: Neg: neither 'nobody signaled' nor 'never a timeout' is provable")
PY
python3 -B "$here/mutations.py" run "$root"
echo 'cond-timed: ok'
