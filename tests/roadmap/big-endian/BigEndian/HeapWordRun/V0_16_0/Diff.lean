import BigEndian.HeapWordRun.V0_16_0.S390x.Gen
import BigEndian.HeapWordRun.V0_16_0.Mips64.Gen
import BigEndian.HeapWordRun.V0_16_0.X64.Gen
import BigEndian.ConcLines

/-! The lines of `heap_word_run_native.zig` from the translations of `heap_word_run.zig` by Zig
0.17.1 (`heapWord` over the translated `FixedBufferAllocator`), one `main` per target (named after
its architecture). The guards hold for the two byte orders: the word's first byte is its high byte
on s390x and mips64 and its low byte on x86_64. Written for 0.17.1; the module of every other
version is this one with the version renamed (`check.sh`, `scripts/fixtures.py instance`). -/

open Zig BigEndian.ConcLines

namespace BigEndian.HeapWordRun.V0_16_0.Diff

/-- The cases of `heap_word_run_native.zig`, in its order, from one target's `run`. -/
def lines (run : BitVec 32 → BitVec 8 → String) : List String :=
  [0x0A0B0C0D, 0, 0xFFFFFFFF, 0xFE000001].flatMap fun x => [8, 3].map fun room =>
    s!"heapWordRun {bv x} {bv room} -> {run x room}"

def runS390x (x : BitVec 32) (room : BitVec 8) : String :=
  runAll S390x.dispatch (S390x.mem0 .fresh #[]) ebv (S390x.heapWordRun x room)
def runMips64 (x : BitVec 32) (room : BitVec 8) : String :=
  runAll Mips64.dispatch (Mips64.mem0 .fresh #[]) ebv (Mips64.heapWordRun x room)
def runX64 (x : BitVec 32) (room : BitVec 8) : String :=
  runAll X64.dispatch (X64.mem0 .fresh #[]) ebv (X64.heapWordRun x room)

#guard runS390x 0x0A0B0C0D 8 = bv (0x0A00000D : BitVec 32)
#guard runMips64 0x0A0B0C0D 8 = bv (0x0A00000D : BitVec 32)
#guard runX64 0x0A0B0C0D 8 = bv (0x0D00000A : BitVec 32)

def s390x : IO Unit := (lines runS390x).forM IO.println
def mips64 : IO Unit := (lines runMips64).forM IO.println
def x86_64 : IO Unit := (lines runX64).forM IO.println

end BigEndian.HeapWordRun.V0_16_0.Diff
