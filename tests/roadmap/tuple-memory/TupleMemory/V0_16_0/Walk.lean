import TupleMemory.V0_16_0.Gen
import ZigLean.Sep.Full.AutoAll
/-! `fsym` walks the translated accesses of `tuple_memory.zig` through field pointers of a tuple in
memory (`TupleMemory.V0_16_0.Gen`), for every value the tuple held before and every operand: the
tuple is one typed value at the dictionary the translation binds, and each field access is an
`EncField` of it (`docs/proof-automation.md` §Fields). It is written for Zig 0.17.1; the modules
of 0.14.1, 0.15.2 and 0.16.0 are this one with the version renamed (`check.sh`). -/
open Zig Zig.Full Zig.Full.FAssn TupleMemory.V0_16_0
namespace TupleMemory.V0_16_0.Walk

/-- `struct { u16, u64 }`. -/
abbrev pair : Enc (BitVec 16 × BitVec 64) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 16))
    (Enc.tupleLast 16 8 8 (inferInstance : Enc (BitVec 64)))

/-- Both fields loaded through a pointer parameter; the tuple is unchanged. -/
theorem sumPtr_sep (p : Ptr) (v : BitVec 16 × BitVec 64) (h : v.1.toNat + v.2.toNat < 2 ^ 64) :
    FTotalTriple (up (@pts _ pair p 8 v)) (sumPtr p)
      (fun r => ⟪r = v.1.setWidth 64 + v.2⟫ ⋆ up (@pts _ pair p 8 v)) := by
  fsym

/-- `struct { u8, u32, u8 }`, the global `g3`. -/
abbrev t3 : Enc (BitVec 8 × BitVec 32 × BitVec 8) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 8)) (Enc.tupleCons 4 (inferInstance : Enc (BitVec 32))
    (Enc.tupleLast 12 4 8 (inferInstance : Enc (BitVec 8))))

/-- Each field stored, the inner one read, changed and read again. -/
theorem fieldPtr_sep (v : BitVec 8 × BitVec 32 × BitVec 8) (x : BitVec 32) :
    FTotalTriple (up (@pts _ t3 ⟨some 0, 0⟩ 4 v)) (fieldPtr x)
      (fun r => ⟪r = x + 5⟫ ⋆ up (@pts _ t3 ⟨some 0, 0⟩ 4 (1, x + 5, 2))) := by
  fsym

/-- `struct { u8, struct { u16, u64 } }`, the global `gn`: the fields of the inner tuple. -/
theorem nested_sep (v : BitVec 8 × (BitVec 16 × BitVec 64)) (a : BitVec 8) (b : BitVec 16)
    (c : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 16) (h' : a.toNat + b.toNat + c.toNat < 2 ^ 64) :
    letI := Enc.tupleCons 0 (inferInstance : Enc (BitVec 8)) (Enc.tupleLast 24 8 8 pair)
    FTotalTriple (up (pts ⟨some 4, 0⟩ 8 v)) (nested a b c)
      (fun r => ⟪r.toNat = a.toNat + b.toNat + c.toNat⟫ ⋆ up (pts ⟨some 4, 0⟩ 8 (a, (b, c)))) := by
  fsym

/-- The struct `Holder`, the global `gh`: the fields of its tuple field. -/
theorem inStruct_sep (v : Holder) (a : BitVec 16) (b : BitVec 32) :
    FTotalTriple (up (pts ⟨some 3, 0⟩ 4 v)) (inStruct a b)
      (fun r => ⟪r = b - a.setWidth 32 + 7⟫ ⋆
        up (pts ⟨some 3, 0⟩ 4 ({ tag := 7, pair := (a, b) } : Holder))) := by
  fsym

end TupleMemory.V0_16_0.Walk
