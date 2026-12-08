#!/usr/bin/env bash
# Designated mutant of the recursive-group bound (docs/generated-code.md §Split bodies, Q02):
# `recursive-group-bound-ignored` translates clique.zig's AIR with group bounds beyond any group
# (--split-group-weight and --split-group-members 2^32), the emitter without
# `DeclGroup.overLimit`: each ring member is split per definition only, and its `mutual` block
# must then exceed Lean's default heartbeats. Killed only by that timeout; any other failure, or
# success, fails the check.
#   mutants.sh TRANSLATOR AIR_DIR WORK LEAN_CMD...   (run by check.sh)
set -euo pipefail
translator=$1 air=$2 work=$3
shift 3
mutant='recursive-group-bound-ignored'
mkdir "$work/CliqueMutant"
"$translator" "$air" -o "$work/CliqueMutant/Gen.lean" --namespace CliqueMutant --prefix clique. \
  --split-group-weight 4294967296 --split-group-members 4294967296
status=0
"$@" -R "$work" "$work/CliqueMutant/Gen.lean" >"$work/CliqueMutant/lean.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || ! grep -q '(deterministic) timeout at `«LCNF simp»`' "$work/CliqueMutant/lean.log"; then
  cat "$work/CliqueMutant/lean.log" >&2
  echo "emit-large: mutant $mutant was not killed by Lean's heartbeat limit (status $status)" >&2
  exit 1
fi
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/emit-large/check.sh \
  tests/roadmap/emit-large/mutants.sh "$mutant"
