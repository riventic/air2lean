#!/usr/bin/env bash
# m04-finish gate on p0 (run from the worktree root): build, then every check; each check's status
# is printed as a `CHECK <name> exit <n>` line and its output goes to out-<name>.log.
set -u
lake build air2lean ZigLean ZigLean.EndianLemmas ZigLean.VecStride ZigLean.Sep.Full.Wrappers \
  ZigLean.Sep.Full.Dispatch ZigLean.Sep.Full.Auto ZigLean.Sep.Full.Block ZigLean.Sep.Full.AutoPrim \
  ZigLean.Sep.Full.Typed ZigLean.Sep.Full.Try ZigLean.Sep.Full.Region ZigLean.Sep.Full.SentinelBuf \
  ZigLean.External.Callback ZigLean.Mem.Run Proofs.Asm.Effects > out-build.log 2>&1
echo "CHECK build exit $?"
: > kills.log
export AIR2LEAN_MUTATION_KILL_LOG=$PWD/kills.log
for s in ${GATE_CHECKS:-callbacks asm-effects interfaces lists-fba big-endian enc-exactness nan-bits}; do
  bash "tests/roadmap/$s/check.sh" > "out-$s.log" 2>&1
  echo "CHECK $s exit $?"
done
if [ -z "${GATE_CHECKS:-}" ]; then
  bash tests/roadmap/vector-layouts/strided.sh > out-strided.log 2>&1
  echo "CHECK strided exit $?"
  python3 -B scripts/gen-integrity.py check > out-integrity.log 2>&1
  echo "CHECK gen-integrity exit $?"
fi
grep -h -E 'error|FAIL|not proved' out-*.log | grep -v -i warning | head -60
echo GATE-DONE
