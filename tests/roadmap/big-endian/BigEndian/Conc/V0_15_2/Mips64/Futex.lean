import BigEndian.Conc.V0_15_2.Mips64.Run

/-! The futex cases of `concurrency.zig` (`std.Thread.Futex`: Zig 0.14.1 and 0.15.2), after the
lines of `Diff.lean` (`Run.lean`), down to the OS futex WAIT row (OSF-01) at the target's ABI
(`Zig.Os.Linux.Abi`). `futexNoSleep`'s expected value is the word's bytes in the other order, so
the wait returns at once; under a byte-order mistake the model would sleep forever
(`.deadlock`). `futexTimedOut` waits with a 1 ns timeout at a word that holds the expected value
until std reports `error.Timeout`; under a byte-order mistake in the word or the `timespec`, or a
wrong `ETIMEDOUT`, it would never see the timeout. Both return the word, `0x01020304`
(`16909060`) on every target, as the native programs do (`observed/`); the `#guard`s fail the
module otherwise (the byte-order mutants of `mutations.py`). Written for 0.15.2 on x86_64-linux;
the other versions' and targets' modules are this one with the version and target renamed. -/

open Zig BigEndian.Conc.V0_15_2.Mips64 BigEndian.Conc.V0_15_2.Mips64.Run

namespace BigEndian.Conc.V0_15_2.Mips64.Futex

#guard runAll bv futexNoSleep == "16909060"
#guard runAll bv futexTimedOut == "16909060"

def main : IO Unit := do
  IO.println s!"futexNoSleep: {runAll bv futexNoSleep}"
  IO.println s!"futexTimedOut: {runAll bv futexTimedOut}"

end BigEndian.Conc.V0_15_2.Mips64.Futex
