import TupleMemory.V0_16_0.Fields
import ZigLean.Sep.Fsym.AutoAll
/-! `fsym` walks `tuple_fields.zig` (`TupleMemory.V0_16_0.Fields`): accesses of tuples and structs
with a comptime field, which the value and its dictionary do not have, and in-memory coercions into
larger error sets, by value (Zig up to 0.16.0; an error union of one payload type at 0.17.1) or
through a stack slot (0.17.1). It is written for Zig 0.17.1; the modules of 0.14.1, 0.15.2 and
0.16.0 are this one with the version renamed (`check.sh`). -/
open Zig Zig.FAssn TupleMemory.V0_16_0.Fields
namespace TupleMemory.V0_16_0.FieldsWalk

/-- `struct { u8, comptime u32 = 5, u16 }`, the global `gc`: its runtime fields. -/
abbrev c : Enc (BitVec 8 × BitVec 16) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 8)) (Enc.tupleLast 4 2 2 (inferInstance : Enc (BitVec 16)))

/-- The comptime field's value 5 is in the code only. -/
theorem comptimeTuple_sep (v : BitVec 8 × BitVec 16) (a : BitVec 8) (b : BitVec 16) :
    FTotalTriple (up (@pts _ c ⟨some 4, 0⟩ 2 v)) (comptimeTuple a b)
      (fun r => ⟪r.toNat = a.toNat + 5 + b.toNat⟫ ⋆ up (@pts _ c ⟨some 4, 0⟩ 2 (a, b))) := by
  fsym

theorem comptimeFieldPtr_sep (v : BitVec 8 × BitVec 16) (b : BitVec 16) :
    FTotalTriple (up (@pts _ c ⟨some 4, 0⟩ 2 v)) (comptimeFieldPtr b)
      (fun r => ⟪r = b + 5⟫ ⋆ up (@pts _ c ⟨some 4, 0⟩ 2 (1, b + 5))) := by
  fsym

theorem comptimeStruct_sep (v : Cfg) (a : BitVec 8) (b : BitVec 16) :
    FTotalTriple (up (pts ⟨some 7, 0⟩ 2 v)) (comptimeStruct a b)
      (fun r => ⟪r.toNat = a.toNat + 7 + (b + 1).toNat⟫ ⋆ up (pts ⟨some 7, 0⟩ 2 ({ a, b := b + 1 } : Cfg))) := by
  fsym

theorem coerceUnion_sep (v x : BitVec 32) :
    FTotalTriple (up (pts ⟨some 2, 0⟩ 4 v)) (coerceUnion x)
      (fun r => ⟪r = if x &&& 1 = 1 then 1000 else if 100 < x.toNat then 2000 else x + 1⟫ ⋆
        up (pts ⟨some 2, 0⟩ 4 x)) := by
  fsym

/-- `?error{ Big, Odd }`, the global `ge`. -/
abbrev small : Enc (Option ErrName) := optionalErrorEnc ⟨#["Big", "Odd"], by decide, by decide⟩

theorem coerceOptional_sep (v : Option ErrName) (x : BitVec 32) :
    FTotalTriple (up (@pts _ small ⟨some 0, 0⟩ 2 v)) (coerceOptional x)
      (fun r => ⟪r = if x &&& 1 = 1 then 1 else 0⟫ ⋆
        up (@pts _ small ⟨some 0, 0⟩ 2 (if x &&& 1 = 1 then some "Odd" else none))) := by
  fsym

/-- `struct { ?error{ Big, Odd }, usize }`, the global `gt`. -/
abbrev counted : Enc (Option ErrName × BitVec 64) := Enc.tupleCons 0 small (Enc.tupleLast 16 8 8 inferInstance)

theorem coerceTuple_sep (v : Option ErrName × BitVec 64) (x : BitVec 32) :
    FTotalTriple (up (@pts _ counted ⟨some 1, 0⟩ 8 v)) (coerceTuple x)
      (fun r => ⟪r.toNat = if x &&& 1 = 1 then 100 + x.toNat else x.toNat⟫ ⋆
        up (@pts _ counted ⟨some 1, 0⟩ 8 (if x &&& 1 = 1 then some "Odd" else none, x.setWidth 64))) := by
  fsym

theorem coercePayload_sep (n : BitVec 64) :
    FTotalTriple emp (coercePayload n) (fun r => ⟪r = if 4 < n.toNat then 99 else n⟫) := by
  fsym

end TupleMemory.V0_16_0.FieldsWalk
