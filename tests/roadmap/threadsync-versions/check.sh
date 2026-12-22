#!/usr/bin/env bash
# C14 `Thread.*` contracts over every enrolled Zig version and target of `examples/threadsync`:
# the mutants of the 0.14.1 Linux and 0.15.2 macOS translations (mutations.py: a wrong futex wake
# op, a wrong clamp, a wrong futex wait op, a lock loop that drops its recheck after the wait, an
# unlock that drops its wake, a condition wait that keeps the signal it takes, a
# macOS wake with the wrong ulock op, a macOS unlock that never releases, a wait group that records
# no start, a group wait that returns early) are each built in a check tree and rejected in the
# proof module of their code. The proofs over the unmutated translations are the case modules
# `Proofs.Threadsync.{Futex,Mutex,Cond,Event,Handoff,WaitGroup}Cases`. With no MUTANT named it also
# checks what the wait-group contract excludes (tests/roadmap/sync-contracts/WaitGroupEarly.lean).
#   check.sh [MUTANT ...]   needs Lake (no compiler); it builds one check tree per mutant (all
#                           when none is named): run it under scripts/build-guard.py
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/threadsync-versions
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-threadsync-versions.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B "$here/mutations.py" --self-test
if [ $# -eq 0 ]; then
  lake build Proofs.Threadsync.WaitGroup
  lake env lean tests/roadmap/sync-contracts/WaitGroupEarly.lean
fi
# Lake's own search path only (as the check trees).
env -u LEAN_PATH python3 -B "$here/mutations.py" run "$work" "$@"
echo 'threadsync mutant gate passed: a wrong wake op, a wrong clamp, a wrong wait op, a dropped lock recheck, a dropped wake, a kept signal, a wrong macOS wake op, a dropped macOS unlock, a start that adds nothing and an early group wait are rejected'
