#!/usr/bin/env bash
# C14: `Thread.Condition.timedWait` of the older std (README.md).
#   check.sh   0.15.2, 0.14.1, x86_64-linux and aarch64-macos: std's condition with `timedWait` in the
#              translation of cond_timed.zig meets its contract under the hypothesis on the clock
#              (Spec.lean), the client is proved from the contract (Client.lean) and the runs hold
#              (Runs.lean).
#              0.15.2: the claims beyond the contract fail (Neg.lean), and so does each mutant, in the
#              proof and in a run (mutations.py); the retained CondTimed/Gen.lean is the x86_64-linux
#              translation. Standard axioms only. Needs a built translator; builds what the Lean
#              files import: run it under scripts/build-guard.py. No compiler
#              (`scripts/fixture-exports.py export cond-timed` makes the exports).
#   check.sh --native VERSION   on an aarch64-macos host: native.zig, built by the stock Zig VERSION
#              (AIR2LEAN_ZIG_NATIVE), prints native.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/cond-timed
if [ "${1:-}" = --native ] && [ "$#" -eq 2 ]; then
  [ "$(uname -sm)" = "Darwin arm64" ] || { echo 'cond-timed: --native needs an aarch64-macos host' >&2; exit 2; }
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig $2}
  [ "$("$zig" version)" = "$2" ] || { echo "cond-timed: $zig is not Zig $2" >&2; exit 2; }
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-timed.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  # At macOS 15.0: 0.14.1 and 0.15.2 link no newer SDK.
  "$zig" build-exe -OReleaseSafe -target aarch64-macos.15.0 --cache-dir "$work/cache" \
    -femit-bin="$work/native" "$here/native.zig"
  "$work/native" 2> "$work/native.txt"
  cmp "$here/native.txt" "$work/native.txt"
  echo "cond-timed: native aarch64-macos ($2) matches native.txt"
  exit
fi
[ "$#" -eq 0 ] || { echo 'usage: check.sh [--native VERSION]' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-timed.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check cond-timed
python3 -B scripts/lean-deps.py --build tests/roadmap/cond-timed
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
base_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# use AIR VERSION: the modules that follow are over this translation (AIR: `air`, `air-macos`).
use() {
  air=$1 version=$2 root=$work/$1/$2
  mkdir -p "$root/CondTimed"
  export LEAN_PATH="$root:$base_path"
}
# build MODULE: elaborate the module over the current translation.
build() {
  "${lean_cmd[@]}" -R "$root" -o "$root/CondTimed/$1.olean" "$root/CondTimed/$1.lean"
}
# proofs MODULE...: each module elaborates, with only the standard axioms in every theorem and
# definition (an instance of a contract is a definition).
proofs() {
  local module names out
  for module in "$@"; do
    names=$(grep -oE '^(theorem|def) [^ :({[]+' "$here/CondTimed/$module.lean" | sed 's/.* //')
    { cat "$here/CondTimed/$module.lean"; echo
      for name in $names; do echo "#print axioms CondTimed.$module.$name"; done
    } >"$root/CondTimed/$module.lean"
    out=$work/$air-$version-$module.txt
    build "$module" > "$out" 2>&1 || { cat "$out" >&2; exit 1; }
    python3 - "$out" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
    echo "cond-timed: $air/$version: $module holds"
  done
}

# The futex, timer, deadline, mutex, condition and event instances of Proofs/Threadsync, over this
# translation. A source (instances MODULE SOURCE) is the text of one target or, `common`, of each.
instances() {
  sed -n "/^-- BEGIN case instances${2:+ source $2\$}/,/^-- END case instances/p" "Proofs/Threadsync/$1.lean"
}
# case_instances MODULE: a case module's text of this version, which is the same for each target.
case_instances() {
  local ns="Threadsync.CaseContracts.V${version//./_}.H_6c696e7578"
  sed -n "/^namespace $ns\$/,/^end $ns\$/p" "Proofs/Threadsync/$1.lean" |
    sed -n '/^-- BEGIN case instances/,/^-- END case instances/p'
}
target() {
  case $air in
    air) echo 'namespace Futex'; instances Futex linux; echo 'end Futex'
         instances ThreadMutex futexMutex
         echo 'namespace Timer'; instances Timer linux ;;
    air-macos) instances FutexCases darwin; instances MutexCases unfairLock
         echo 'namespace Timer'; instances TimerCases darwin ;;
  esac
}
# base: the module of these instances, to stdout.
base() {
  cat <<'LEAN'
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

LEAN
  target; instances Timer common; echo 'end Timer'
  instances DeadlineInit; case_instances CondCases; case_instances EventCases; instances DeadlineTimed
  echo 'end CondTimed.Spec'
}
translation() {
  use "$1" "$2"
  "$translator" "$here/$air/$version" -o "$root/CondTimed/Gen.lean" \
    --namespace CondTimed --prefix cond_timed.
  base > "$root/CondTimed/Base.lean"
  # Base is made here, so the build of the fixture's own files above does not see its imports.
  python3 -B scripts/lean-deps.py --build "$root/CondTimed/Base.lean"
  build Gen; build Base
  proofs Spec Client Runs
  # Base is made here, so Spec and Client are no modules of the fixture's library: their audit (axioms,
  # sorry, kernel replay) runs here, under a root that gives them another package than the modules of
  # $root that they import.
  for module in Spec Client; do
    python3 -B scripts/theorem_universe.py gate "$here/CondTimed/$module.lean" --root "$here/CondTimed" \
      --lean-path "$root" --output-dir "$work/universe/$air-$version/$module" --replay-cache "$work/replay.json"
  done
}

# Over each target's translation of 0.15.2: the claims beyond the contract fail (the file's doc), and
# so do the mutants.
rejected() {
  local status=0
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
  python3 -B "$here/mutations.py" run "$root" "$air"
}

for air in air-macos air; do
  for v in 0.14.1 0.15.2; do translation "$air" "$v"; done
  rejected
done
# $root is the x86_64-linux translation of 0.15.2.
cmp "$root/CondTimed/Gen.lean" "$here/CondTimed/Gen.lean"
echo 'cond-timed: ok'
