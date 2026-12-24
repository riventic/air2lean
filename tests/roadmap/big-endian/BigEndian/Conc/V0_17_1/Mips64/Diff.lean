import BigEndian.Conc.V0_17_1.Mips64.Run

/-! The lines of `concurrency_native.zig` but the futex case (`Run.lean`). -/

open Zig BigEndian.Conc.V0_17_1.Mips64 BigEndian.Conc.V0_17_1.Mips64.Run

namespace BigEndian.Conc.V0_17_1.Mips64.Diff

def main : IO Unit := do
  let line (name s : String) : IO Unit := IO.println s!"{name}: {s}"
  line "storeThenBytes" (runAll bv (storeThenBytes 0x01020304))
  line "bytesThenLoad" (runAll bv (bytesThenLoad 1 2 3 4))
  line "rmwCarryByte0" (runAll bv (rmwCarryByte0 0x00FF 0x0001))
  line "casSwap" (runAll bv (casSwap 0x0102030405060708 0x1112131415161718))
  line "rmwMax" (runAll (fun v => toString v.toInt) (rmwMax (BitVec.ofInt 32 (-5)) 3))
  line "threadsAdd" (runAll ebv (threadsAdd 3))
  line "heapWord" (runAll ebv (heapWord default 0x0A0B0C0D))
  line "unorderedWidths" (runAll bv (unorderedWidths 0x0102030405060708))
  line "paddedCells" (runAll bv (paddedCells 0x11223FAB))
  line "unorderedSigned" (runAll (fun v => toString v.toInt) (unorderedSigned 0xFE 2 3 0xFD))
  line "unorderedBool" (runAll toString (unorderedBool true))
  line "unorderedEnum" (runAll bv (unorderedEnum .on))
  line "unorderedPacked" (runAll bv (unorderedPacked 0x123 0x45678))
  line "unorderedPointers" (runAll bv (unorderedPointers 41 false))
  line "unorderedNull" (runAll bv (unorderedPointers 41 true))
  line "unorderedJoin" (runAll ebv (unorderedJoin 7))

end BigEndian.Conc.V0_17_1.Mips64.Diff
