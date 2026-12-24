import TupleMemory.V0_15_2.Fields
import ZigLean.Sep.Fsym.AutoAll
/-! `fsym` walks `tuple_fields.zig` (`TupleMemory.V0_15_2.Fields`): accesses of tuples and structs
with a comptime field, which the value and its dictionary do not have, and in-memory coercions into
larger error sets, by value (Zig up to 0.16.0; an error union of one payload type at 0.17.1) or
through a stack slot (0.17.1: `room κ k`, so in every logic that pushes stack blocks). The last
theorem: an error that the larger set lacks is not read back. It is written for Zig 0.17.1; the
modules of 0.14.1, 0.15.2 and 0.16.0 are this one with the version renamed (`check.sh`). -/
open Zig Zig.FAssn TupleMemory.V0_15_2.Fields
namespace TupleMemory.V0_15_2.FieldsWalk

/-- `struct { u8, comptime u32 = 5, u16 }`, the global `gc`: its runtime fields. -/
abbrev c : Enc (BitVec 8 × BitVec 16) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 8)) (Enc.tupleLast 4 2 2 (inferInstance : Enc (BitVec 16)))

/-- The comptime field's value 5 is in the code only. -/
theorem comptimeTuple_sep (v : BitVec 8 × BitVec 16) (a : BitVec 8) (b : BitVec 16) :
    FTotalTriple (up (@pts _ c ⟨some 5, 0⟩ 2 v)) (comptimeTuple a b)
      (fun r => ⟪r.toNat = a.toNat + 5 + b.toNat⟫ ⋆ up (@pts _ c ⟨some 5, 0⟩ 2 (a, b))) := by
  fsym

theorem comptimeFieldPtr_sep (v : BitVec 8 × BitVec 16) (b : BitVec 16) :
    FTotalTriple (up (@pts _ c ⟨some 5, 0⟩ 2 v)) (comptimeFieldPtr b)
      (fun r => ⟪r = b + 5⟫ ⋆ up (@pts _ c ⟨some 5, 0⟩ 2 (1, b + 5))) := by
  fsym

theorem comptimeStruct_sep (v : Cfg) (a : BitVec 8) (b : BitVec 16) :
    FTotalTriple (up (pts ⟨some 8, 0⟩ 2 v)) (comptimeStruct a b)
      (fun r => ⟪r.toNat = a.toNat + 7 + (b + 1).toNat⟫ ⋆ up (pts ⟨some 8, 0⟩ 2 ({ a, b := b + 1 } : Cfg))) := by
  fsym

theorem coerceUnion_sep (v x : BitVec 32) :
    FTotalTriple (up (pts ⟨some 3, 0⟩ 4 v)) (coerceUnion x)
      (fun r => ⟪r = if x &&& 1 = 1 then 1000 else if 100 < x.toNat then 2000 else x + 1⟫ ⋆
        up (pts ⟨some 3, 0⟩ 4 x)) := by
  fsym

/-- `?error{ Big, Odd }`, the global `ge`. -/
abbrev small : Enc (Option ErrName) := optionalErrorEnc ⟨#["Big", "Odd"], by decide, by decide⟩

theorem coerceOptional_sep (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) (_hk : 64 ≤ k)
    (v : Option ErrName) (x : BitVec 32) :
    L.T (up (@pts _ small ⟨some 0, 0⟩ 2 v) ⋆ room κ k) (coerceOptional x)
      (fun r => FAssn.ex fun e : Option ErrName =>
        ⟪(r = if x &&& 1 = 1 then 1 else 0) ∧ e = if x &&& 1 = 1 then some "Odd" else none⟫ ⋆
        up (@pts _ small ⟨some 0, 0⟩ 2 e) ⋆ room κ k) := by
  fsym

/-- `struct { ?error{ Big, Odd }, usize }`, the global `gt`. -/
abbrev counted : Enc (Option ErrName × BitVec 64) := Enc.tupleCons 0 small (Enc.tupleLast 16 8 8 inferInstance)

theorem coerceTuple_sep (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) (_hk : 64 ≤ k)
    (v : Option ErrName × BitVec 64) (x : BitVec 32) :
    L.T (up (@pts _ counted ⟨some 2, 0⟩ 8 v) ⋆ room κ k) (coerceTuple x)
      (fun r => FAssn.ex fun e : Option ErrName => FAssn.ex fun n : BitVec 64 =>
        ⟪(r.toNat = if x &&& 1 = 1 then 100 + x.toNat else x.toNat) ∧
          (e = if x &&& 1 = 1 then some "Odd" else none) ∧ n.toNat = x.toNat⟫ ⋆
        up (@pts _ counted ⟨some 2, 0⟩ 8 (e, n)) ⋆ room κ k) := by
  fsym

/-- The error set and the payload's constness both change, so the union goes through a stack slot at
0.17.1. -/
theorem coercePayload_sep (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) (_hk : 64 ≤ k)
    (v : Buf) (hv : v.len.toNat ≤ 4) (n : BitVec 64) :
    L.T (up (pts ⟨some 1, 0⟩ 8 v) ⋆ room κ k) (coercePayload n)
      (fun r => ⟪r = if v.len.toNat < n.toNat then 99 else n⟫ ⋆ up (pts ⟨some 1, 0⟩ 8 v) ⋆ room κ k) := by
  fsym

/-- The condition of `Enc.ReadsBack.optionalError` is needed: a dictionary whose set lacks the stored
error does not read it back. -/
theorem lacking_not_readsBack :
    ¬ Enc.ReadsBack small.encode (optionalErrorEnc ⟨#["Big"], by decide, by decide⟩) (some "Odd") := by
  intro h
  exact absurd (congrArg (fun r : Result (Option ErrName) => r.run.map Except.toBool) h.decode_encode)
    (by decide +kernel)

end TupleMemory.V0_15_2.FieldsWalk
