#!/usr/bin/env bash
# C13 (docs/research/C13.md): why the progress theorem `Sched.progress` (ZigLean/Conc/Fair.lean) has
# each of its conditions, and what weak fairness (SCH-01) does not give. No translation and no Zig
# compiler: the programs are written in the model.
# * Spin.lean: `Sched.progress` without fairness, without ready due threads, and without each clause
#   of `Sched.Falls` is false.
# * Futex.lean: a futex wait that returns without a wake (THR-05) starves the waker under an unfair
#   oracle, and is no progress under a weakly fair one.
# * FutexClient.lean: the client of Futex.lean returns under every weakly fair oracle, whatever waits
#   return without a wake (`Proto.returnsFair`, ZigLean/Conc/Returns.lean).
# * Unprovable.lean: no protocol proves a program that waits forever: a waiter that nobody wakes, two
#   threads that wait for each other.
# * Stale.lean: a loop that polls with acquire loads never returns under a weakly fair oracle that
#   gives each load the older message.
# * Turns.lean: nobody makes a turn (ZigLean/Sep/Core/Turns.lean), anybody may take a duty, and each
#   condition of these facts is needed.
# * mutations.py: each counterexample fails when the condition it drops is put back, and the client's
#   proof when its duty or its cost is too small.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/fair-progress
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-fair-progress.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixtures.py build FairProgress
python3 -B scripts/fixtures.py audit --library FairProgress \
  --declaration Zig.Sched.SpinCx.full --declaration Zig.Sched.SpinCx.fairness_needed \
  --declaration Zig.Sched.SpinCx.readiness_needed --declaration Zig.Sched.SpinCx.payment_needed \
  --declaration Zig.Sched.SpinCx.persistence_needed --declaration Zig.Sched.SpinCx.someone_needed \
  --declaration Zig.FutexCx.futex_starves --declaration Zig.FutexCx.lone_never \
  --declaration Zig.FutexCx.lone_weakFair --declaration Zig.FutexCx.futex_returns \
  --declaration Zig.FutexCx.lone_unprovable --declaration Zig.FutexCx.spin_unprovable \
  --declaration Zig.StaleCx.stale_never \
  --declaration Zig.StaleCx.stale_weakFair --declaration Zig.StaleCx.fresh_returns \
  --declaration Zig.TurnsCx.no_turn_from_nothing --declaration Zig.TurnsCx.no_turn_from_a_run \
  --declaration Zig.TurnsCx.no_turn_in_plain_mode --declaration Zig.TurnsCx.free_iff \
  --declaration Zig.TurnsCx.authority_mints --declaration Zig.TurnsCx.atMost_full \
  --declaration Zig.TurnsCx.atMost_needs_no_authority --declaration Zig.TurnsCx.atMost_needs_hasAuth \
  --declaration Zig.TurnsCx.atMost_needs_unread \
  --declaration Zig.TurnsCx.turn_authority_survives_a_step \
  --declaration Zig.TurnsCx.credit_authority_does_not \
  --declaration Zig.TurnsCx.auth_iff_needs_unread --declaration Zig.TurnsCx.addTurn_full \
  --declaration Zig.TurnsCx.room_needed --declaration Zig.TurnsCx.onlyAuth_needed
python3 -B "$dir/mutations.py" "$work"
echo 'fair-progress: the counterexamples and their mutants passed'
