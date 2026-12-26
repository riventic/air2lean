#!/usr/bin/env bash
# C14: `Thread.ResetEvent.timedWait` and `std.time.Timer` of the older std (README.md).
#   check.sh   0.15.2, 0.14.1, x86_64-linux and aarch64-macos: std's event with `timedWait` in the
#              translation of event_timed.zig meets its contract under the hypothesis on the clock
#              (Spec.lean), the runs hold (Runs.lean), and `once` gives 0, 2 or 3 under every schedule
#              (Client.lean).
#              0.15.2: the claims beyond the contract or the client's theorem fail (Neg.lean), and so does
#              each mutant, in the proof and in a run (mutations.py); the retained EventTimed/Gen.lean is
#              the x86_64-linux translation. Standard axioms only. Needs a built translator; builds what the Lean
#              files import: run it under scripts/build-guard.py. No compiler
#              (`scripts/fixture-exports.py export event-timed` makes the exports).
#   check.sh --native VERSION   on an aarch64-macos host: native.zig, built by the stock Zig VERSION
#              (AIR2LEAN_ZIG_NATIVE), prints native.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/event-timed
if [ "${1:-}" = --native ] && [ "$#" -eq 2 ]; then
  [ "$(uname -sm)" = "Darwin arm64" ] || { echo 'event-timed: --native needs an aarch64-macos host' >&2; exit 2; }
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig $2}
  [ "$("$zig" version)" = "$2" ] || { echo "event-timed: $zig is not Zig $2" >&2; exit 2; }
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-event-timed.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  # At macOS 15.0: 0.14.1 and 0.15.2 link no newer SDK.
  "$zig" build-exe -OReleaseSafe -target aarch64-macos.15.0 --cache-dir "$work/cache" \
    -femit-bin="$work/native" "$here/native.zig"
  "$work/native" 2> "$work/native.txt"
  cmp "$here/native.txt" "$work/native.txt"
  echo "event-timed: native aarch64-macos ($2) matches native.txt"
  exit
fi
[ "$#" -eq 0 ] || { echo 'usage: check.sh [--native VERSION]' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-event-timed.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check event-timed
python3 -B scripts/lean-deps.py --build tests/roadmap/event-timed
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
base_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# use AIR VERSION: the modules that follow are over this translation (AIR: `air`, `air-macos`).
use() {
  air=$1 version=$2 root=$work/$1/$2
  mkdir -p "$root/EventTimed"
  export LEAN_PATH="$root:$base_path"
}
# build MODULE: elaborate the module over the current translation.
build() {
  "${lean_cmd[@]}" -R "$root" -o "$root/EventTimed/$1.olean" "$root/EventTimed/$1.lean"
}
# proofs MODULE...: each module elaborates, with only the standard axioms in every theorem and
# definition (an instance of a contract is a definition).
proofs() {
  local module names out
  for module in "$@"; do
    names=$(grep -oE '^(theorem|def) [^ :({[]+' "$here/EventTimed/$module.lean" | sed 's/.* //')
    { cat "$here/EventTimed/$module.lean"; echo
      for name in $names; do echo "#print axioms EventTimed.$module.$name"; done
    } >"$root/EventTimed/$module.lean"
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
    echo "event-timed: $air/$version: $module holds"
  done
}

# The futex, timer, deadline and event instances of Proofs/Threadsync, over this translation. A source
# (instances MODULE SOURCE) is the text of one target or, `common`, of each.
instances() {
  sed -n "/^-- BEGIN case instances${2:+ source $2\$}/,/^-- END case instances/p" "Proofs/Threadsync/$1.lean"
}
target() {
  case $air in
    air) echo 'namespace Futex'; instances Futex linux; echo 'end Futex'
         echo 'namespace Timer'; instances Timer linux ;;
    air-macos) instances FutexCases darwin; echo 'namespace Timer'; instances TimerCases darwin ;;
  esac
}
translation() {
  use "$1" "$2"
  "$translator" "$here/$air/$version" -o "$root/EventTimed/Gen.lean" \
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

LEAN
    target; instances Timer common; echo 'end Timer'
    instances DeadlineInit; instances Event; instances DeadlineTimed
    echo 'end EventTimed.Spec'
  } > "$root/EventTimed/Base.lean"
  python3 -B scripts/lean-deps.py --build "$root/EventTimed/Base.lean"
  build Gen; build Base
  proofs Spec Runs Client
  # Base is made here, so Spec and Client are no modules of the fixture's library: their audit (axioms,
  # sorry, kernel replay) runs here, under a root that gives them another package than the modules of
  # $root that they import.
  local module
  for module in Spec Client; do
    python3 -B scripts/theorem_universe.py gate "$here/EventTimed/$module.lean" \
      --root "$here/EventTimed" --lean-path "$root" \
      --output-dir "$work/universe/$air-$version-$module" --replay-cache "$work/replay.json"
  done
}

# Over each target's translation of 0.15.2: the claims beyond the contract fail (the file's doc), and
# so do the mutants.
rejected() {
  local status=0
  "${lean_cmd[@]}" -R "$root" "$here/EventTimed/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
  python3 - "$work/neg.txt" "$status" "$here/EventTimed/Neg.lean" <<'PY'
import sys
sys.path.insert(0, "scripts")
from lean_mutant import error_decls
text, status, source = open(sys.argv[1]).read(), sys.argv[2], sys.argv[3]
decls, stray = error_decls(text, source)
assert status != "0" and not stray and text.count(": error") == 3, text
assert decls == {"timeout_not_set", "never_times_out", "once_never_late"}, text
goals = [line.strip() for line in text.splitlines() if line.startswith("⊢")]
assert goals == ["⊢ ¬E.IsSet m'", "⊢ False", "⊢ False"], text
print("event-timed: Neg: no proof that nobody set the event, of no timeout, or that once never gives 2")
PY
  python3 -B "$here/mutations.py" run "$root" "$air"
}

for air in air-macos air; do
  for v in 0.14.1 0.15.2; do translation "$air" "$v"; done
  rejected
done
# $root is the x86_64-linux translation of 0.15.2.
cmp "$root/EventTimed/Gen.lean" "$here/EventTimed/Gen.lean"
echo 'event-timed: ok'
