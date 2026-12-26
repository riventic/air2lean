#!/usr/bin/env bash
# C14: why `gatePair` (examples/sync) has no completion theorem under every fair schedule yet, and
# what a theorem needs. The program is the translation of Proofs/Sync/Gen.lean; no Zig compiler.
# * ZigLean/Conc/Alone.lean (the library part): a run in which one thread goes on alone and never
#   returns is weakly fair (SCH-01), and so is a run that ends.
# * Broadcast.lean: `Io.Condition.broadcast` whose weak CAS always fails is one, for every translation.
# * Gate.lean: so the clause is false for `gatePair` with SCH-01 as its only premise.
# * Controls.lean: a mutex whose `lock` never returns meets `MutexImpl`, so the contracts give no
#   completion; the gate with one `signal` for two waiters deadlocks under a weakly fair oracle.
# * Spin.lean: a second client, a waiter that nobody wakes; the lemmas do not apply once it is woken.
# * Counter.lean: `mutexCounter`, which does complete (C13), without its unlock and without the wake:
#   each deadlocks under a weakly fair oracle, so no protocol proves it.
# * mutations.py: each result fails when the choice or the call it rests on is changed.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/fair-gate
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-fair-gate.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixtures.py build FairGate
python3 -B scripts/fixtures.py audit --library FairGate \
  --declaration Zig.FairGate.loop_noRet \
  --declaration Zig.FairGate.gate_alone --declaration Zig.FairGate.gatePair_not_returns \
  --declaration Zig.FairGate.noLock --declaration Zig.FairGate.stuck_not_returns \
  --declaration Zig.FairGate.one_ends --declaration Zig.FairGate.one_not_returns \
  --declaration Zig.FairGate.Spin.quiet_not_returns --declaration Zig.FairGate.Spin.woken_returns \
  --declaration Zig.FairGate.Spin.woken_not_alone \
  --declaration Zig.FairGate.counterWith_unlock \
  --declaration Zig.FairGate.noUnlock_unprovable --declaration Zig.FairGate.noWake_unprovable
python3 -B "$dir/mutations.py" "$work"
echo 'fair-gate: the counterexamples and their mutants passed'
