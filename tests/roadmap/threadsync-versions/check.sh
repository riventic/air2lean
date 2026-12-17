#!/usr/bin/env bash
# C14 `Thread.*` contracts over every enrolled Zig version of `examples/threadsync`: the mutants of
# the 0.14.1 translation (mutations.py: a wrong futex op, a wrong clamp, an unlock that drops its
# wake, a condition wait that keeps the signal it takes) are each built in a check tree and
# rejected in the proof module of their code. The proofs over the unmutated 0.14.1 translations
# are CI's "Build threadsync proofs (0.14.1 translations)" and the case modules
# `Proofs.Threadsync.{Mutex,Cond,Event,Handoff,WaitGroup}Cases`.
#   check.sh [MUTANT ...]   needs Lake (no compiler); it builds one check tree per mutant (all
#                           when none is named): run it under scripts/build-guard.py
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/threadsync-versions
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-threadsync-versions.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B "$here/mutations.py" --self-test
# Lake's own search path only (as the check trees).
env -u LEAN_PATH python3 -B "$here/mutations.py" run "$work" "$@"
echo 'threadsync 0.14.1 mutant gate passed: a wrong op, a wrong clamp, a dropped wake and a kept signal are rejected'
