import BigEndian.Conc.V0_14_1.Mips64.Gen
import BigEndian.ConcLines

/-! T03: the model of `concurrency.zig` (atomics, futexes, threads) on
`concurrency_native.zig`'s inputs, one line per case in its format, from the translation of one
export (`BigEndian.Conc.V0_14_1.Mips64.Gen`; one per Zig version, 0.17.1 and 0.15.2, and target,
s390x-linux and mips64-linux, big endian, and x86_64-linux, little endian; `Futex.lean` adds the
futex case of 0.15.2). It is written for 0.17.1 on x86_64-linux; the other modules are that one
with the version and target renamed (`concurrency.sh`, `scripts/fixtures.py instance`). Each
concurrent case runs under 24 scheduler oracles from the translation's initial memory and must
give the same result under every one; the line is that result. -/

open Zig BigEndian.Conc.V0_14_1.Mips64

namespace BigEndian.Conc.V0_14_1.Mips64.Run

export ConcLines (bv ebv)

/-- The line of `x` from the translation's initial memory (`BigEndian.ConcLines.runAll`). -/
def runAll {α : Type} (f : α → String) (x : ConcM Tgt α) : String :=
  ConcLines.runAll dispatch (mem0 .fresh) f x

end BigEndian.Conc.V0_14_1.Mips64.Run
