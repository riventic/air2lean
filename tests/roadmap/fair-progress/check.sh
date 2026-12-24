#!/usr/bin/env bash
# C13 (docs/research/C13.md): why the progress theorem `Sched.progress` (ZigLean/Conc/Fair.lean) has
# each of its conditions, and what weak fairness (SCH-01) does not give. No translation and no Zig
# compiler: the programs are written in the model.
# * Spin.lean: `Sched.progress` without fairness, without ready due threads, and without each clause
#   of `Sched.Falls` is false.
# * Futex.lean: a futex wait that returns without a wake (THR-05) starves the waker under an unfair
#   oracle, and is no progress under a weakly fair one.
# * Stale.lean: a loop that polls with acquire loads never returns under a weakly fair oracle that
#   gives each load the older message.
# * mutations.py: each counterexample fails when the condition it drops is put back.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/fair-progress
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-fair-progress.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixtures.py build FairProgress
python3 -B scripts/fixtures.py audit FairProgress.Spin FairProgress.Futex FairProgress.Stale \
  --declaration Zig.Sched.SpinCx.full --declaration Zig.Sched.SpinCx.fairness_needed \
  --declaration Zig.Sched.SpinCx.readiness_needed --declaration Zig.Sched.SpinCx.payment_needed \
  --declaration Zig.Sched.SpinCx.persistence_needed --declaration Zig.Sched.SpinCx.someone_needed \
  --declaration Zig.FutexCx.futex_starves --declaration Zig.FutexCx.lone_never \
  --declaration Zig.FutexCx.lone_weakFair --declaration Zig.StaleCx.stale_never \
  --declaration Zig.StaleCx.stale_weakFair --declaration Zig.StaleCx.fresh_returns
python3 -B "$dir/mutations.py" "$work"
echo 'fair-progress: the counterexamples and their mutants passed'
