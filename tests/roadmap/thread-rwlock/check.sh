#!/usr/bin/env bash
# C14: `Thread.RwLock` and `Thread.Semaphore` of the older std (README.md).
#   check.sh   0.15.2, 0.14.1, x86_64-linux and aarch64-linux: std's lock and semaphore in the translation
#              of thread_rwlock.zig are instances of the contracts (Spec.lean), the clients are proved from
#              the contracts (Client.lean) and the runs hold (Runs.lean).
#              0.15.2 for x86_64-linux: the clients that break the protocol have no proof (Neg.lean), and no
#              mutant of std's code has one (mutations.py); the translation is the retained
#              ThreadRwLock/Gen.lean. Standard axioms only. Needs a built translator; builds what the
#              Lean files import: run it under scripts/build-guard.py. No compiler
#              (`scripts/fixture-exports.py export thread-rwlock` makes the exports).
#   check.sh --native VERSION   on an x86_64 or aarch64 Linux host: native.zig, built by the stock Zig
#              VERSION (AIR2LEAN_ZIG_NATIVE), prints native.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/thread-rwlock
if [ "${1:-}" = --native ] && [ "$#" -eq 2 ]; then
  [ "$(uname -s)" = Linux ] || { echo 'thread-rwlock: --native needs a Linux host' >&2; exit 2; }
  zig=${AIR2LEAN_ZIG_NATIVE:?set AIR2LEAN_ZIG_NATIVE to a stock Zig $2}
  [ "$("$zig" version)" = "$2" ] || { echo "thread-rwlock: $zig is not Zig $2" >&2; exit 2; }
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-thread-rwlock.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  . scripts/rosetta.sh
  # Static, with no libc: std takes `DefaultRwLock`, not `PthreadRwLock`.
  # shellcheck disable=SC2086
  "$zig" build-exe -OReleaseSafe -target "$(uname -m)-linux" ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} \
    --cache-dir "$work/cache" --global-cache-dir "$work/global" -femit-bin="$work/native" "$here/native.zig"
  "$work/native" 2> "$work/native.txt"
  cmp "$here/native.txt" "$work/native.txt"
  echo "thread-rwlock: native $(uname -m)-linux ($2) matches native.txt"
  exit
fi
[ "$#" -eq 0 ] || { echo 'usage: check.sh [--native VERSION]' >&2; exit 2; }
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-thread-rwlock.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check thread-rwlock
python3 -B scripts/lean-deps.py --build tests/roadmap/thread-rwlock
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
base_path=$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}

# build MODULE: elaborate the module over the current translation.
build() {
  "${lean_cmd[@]}" -R "$root" -o "$root/ThreadRwLock/$1.olean" "$root/ThreadRwLock/$1.lean"
}
# proofs MODULE...: each module elaborates, with only the standard axioms in every theorem and
# definition (an instance of a contract is a definition).
proofs() {
  local module names out
  for module in "$@"; do
    names=$(grep -oE '^(theorem|def) [^ :({[]+' "$here/ThreadRwLock/$module.lean" | sed 's/.* //')
    { cat "$here/ThreadRwLock/$module.lean"; echo
      for name in $names; do echo "#print axioms ThreadRwLock.$module.$name"; done
    } >"$root/ThreadRwLock/$module.lean"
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
    echo "thread-rwlock: $air/$version: $module holds"
  done
}

# The futex, mutex, deadline and condition instances of Proofs/Threadsync, over this translation. A
# source (instances MODULE SOURCE) is the text of one target.
instances() {
  sed -n "/^-- BEGIN case instances${2:+ source $2\$}/,/^-- END case instances/p" "Proofs/Threadsync/$1.lean"
}
# case_instances MODULE: a case module's text of this version, which is the same for each target.
case_instances() {
  local ns="Threadsync.CaseContracts.V${version//./_}.H_6c696e7578"
  sed -n "/^namespace $ns\$/,/^end $ns\$/p" "Proofs/Threadsync/$1.lean" |
    sed -n '/^-- BEGIN case instances/,/^-- END case instances/p'
}
# base: the module of these instances, to stdout.
base() {
  cat <<'LEAN'
import ThreadRwLock.Gen
import Proofs.Threadsync.CondCode
import Proofs.Threadsync.Deadline
import ZigLean.Sep.Std.ThreadFutexTimed
import ZigLean.Sep.Std.ThreadMutex
import ZigLean.Sep.Sync.LockSteps

namespace ThreadRwLock.Spec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Threadsync ThreadRwLock

LEAN
  echo 'namespace Futex'; instances Futex linux; echo 'end Futex'
  instances ThreadMutex futexMutex; instances DeadlineInit; case_instances CondCases
  echo 'end ThreadRwLock.Spec'
}
translation() {
  air=$1 version=$2 root=$work/$1/$2
  mkdir -p "$root/ThreadRwLock"
  export LEAN_PATH="$root:$base_path"
  "$translator" "$here/$air/$version" -o "$root/ThreadRwLock/Gen.lean" \
    --namespace ThreadRwLock --prefix thread_rwlock.
  base > "$root/ThreadRwLock/Base.lean"
  # Base is made here, so the build of the fixture's own files above does not see its imports.
  python3 -B scripts/lean-deps.py --build "$root/ThreadRwLock/Base.lean"
  build Gen; build Base
  proofs Spec Client Runs
  # Base is made here, so Spec and Client are no modules of the fixture's library: their audit (axioms,
  # sorry, kernel replay) runs here, under a root that gives them another package than the modules of
  # $root that they import.
  for module in Spec Client; do
    python3 -B scripts/theorem_universe.py gate "$here/ThreadRwLock/$module.lean" --root "$here/ThreadRwLock" \
      --lean-path "$root" --output-dir "$work/universe/$air-$version/$module" --replay-cache "$work/replay.json"
  done
}

# Over the current translation: the clients that break the protocol have no proof (the file's doc), and
# neither has a mutant.
rejected() {
  local status=0
  "${lean_cmd[@]}" -R "$root" "$here/ThreadRwLock/Neg.lean" > "$work/neg.txt" 2>&1 || status=$?
  python3 - "$work/neg.txt" "$status" "$here/ThreadRwLock/Neg.lean" <<'PY'
import sys
sys.path.insert(0, "scripts")
from lean_mutant import error_decls
text, status, source = open(sys.argv[1]).read(), sys.argv[2], sys.argv[3]
decls, stray = error_decls(text, source)
assert status != "0" and not stray and text.count(": error") == 2, text
assert decls == {"readBare_wp", "readLeaky_wp"}, text
goals = [line.strip() for line in text.splitlines() if line.startswith("⊢")]
load = "⊢ (proto K.wOf).WP m.current (ConcM.liftMem (load (BitVec 32) 4 (cPtr.add ↑(Site.so + 40))))"
assert goals == [load, "⊢ (proto K.wOf).inv (upd G' t (gO rp y)) m'"], text
print("thread-rwlock: Neg: neither the read without the lock nor the kept shared lock has a proof")
PY
  python3 -B "$here/mutations.py" run "$root"
}

for a in air-aarch64 air; do
  for v in 0.14.1 0.15.2; do translation "$a" "$v"; done
done
# $root is the x86_64-linux translation of 0.15.2.
rejected
cmp "$root/ThreadRwLock/Gen.lean" "$here/ThreadRwLock/Gen.lean"
echo 'thread-rwlock: ok'
