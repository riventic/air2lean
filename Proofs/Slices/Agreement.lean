import Proofs.Slices.Sep
import Proofs.Slices.SepCases
import ZigLean.Sep.Full.ArrRead

/-!
# Comparing generated slice implementations by their observable contents

The two runs can have unrelated placements, frames and access histories. Each load starts
in the corresponding final memory. Empty slices still require both operations to return.
These are statements about generated Lean programs, independent of native code generation.
-/

namespace Slices

open Zig Zig.Full FAssn

/-- Overlap is allowed in both directions. The expected contents use the original source
items even when a destination write would overwrite a later source item. -/
theorem copyWithin_agree (a b : Slice) (xs : List (BitVec 32)) (d s n : BitVec 64)
    (la : a.len.toNat = xs.length) (lb : b.len.toNat = xs.length)
    (hd : d.toNat + n.toNat ≤ xs.length) (hs : s.toNat + n.toNat ≤ xs.length)
    {ma mb : Mem} {ra rb fa fb : Res}
    (ha : Holds ma ra fa) (pa : up (arr a.ptr xs) ra) (sa : ma.FSeq)
    (hb : Holds mb rb fb) (pb : up (arr b.ptr xs) rb) (sb : mb.FSeq) :
    ∃ ma' mb',
      (Gen.V0_17_1.H_6c696e7578.copyWithin a d s n).run ma = pure ((), ma') ∧
      (Gen.V0_15_2.H_6c696e7578.copyWithin b d s n).run mb = pure ((), mb') ∧
      ∀ (i : BitVec 64) (hi : i.toNat < xs.length), ∃ u v,
        let x := (copyItems xs d.toNat s.toNat n.toNat)[i.toNat]'(by simpa [copyItems] using hi)
        (Zig.load (BitVec 32) 4 (a.ptr.elemOf 4 i)).run ma' = pure (x, u) ∧
        (Zig.load (BitVec 32) 4 (b.ptr.elemOf 4 i)).run mb' = pure (x, v) := by
  have latest : FTotalTriple (up (arr a.ptr xs)) (Gen.V0_17_1.H_6c696e7578.copyWithin a d s n)
      (fun _ => up (arr a.ptr (copyItems xs d.toNat s.toNat n.toNat))) := by
    fsym
  obtain ⟨_, _, ma', mb', runA, runB, reads⟩ := latest.agree_arr
    (CaseContracts.V0_15_2.H_6c696e7578.copyWithin_spec b xs d s n lb hd hs)
    (fun _ _ h => sep_emp.mpr h) (fun _ _ h => sep_emp.mpr h)
    (by decide) (by decide) ha pa sa hb pb sb
  exact ⟨ma', mb', runA, runB, fun i hi => reads i (by simpa [copyItems] using hi)⟩

/-- The public and 0.15.2 Linux reversal loops agree element by element, including the
middle element of an odd-length slice. Their contracts retain the plain-memory resource. -/
theorem reverse_agree (a b : Slice) (xs : List (BitVec 32))
    (la : a.len.toNat = xs.length) (lb : b.len.toNat = xs.length)
    {ma mb : Mem} {ra rb fa fb : Res}
    (ha : Holds ma ra fa) (pa : (up (arr a.ptr xs) ⋆ plain) ra) (sa : ma.FSeq)
    (hb : Holds mb rb fb) (pb : (up (arr b.ptr xs) ⋆ plain) rb) (sb : mb.FSeq) :
    ∃ ma' mb',
      (reverse a).run ma = pure ((), ma') ∧
      (Gen.V0_15_2.H_6c696e7578.reverse b).run mb = pure ((), mb') ∧
      ∀ (i : BitVec 64) (hi : i.toNat < xs.length), ∃ u v,
        let x := xs.reverse[i.toNat]'(by simpa using hi)
        (Zig.load (BitVec 32) 4 (a.ptr.elemOf 4 i)).run ma' = pure (x, u) ∧
        (Zig.load (BitVec 32) 4 (b.ptr.elemOf 4 i)).run mb' = pure (x, v) := by
  obtain ⟨_, _, ma', mb', runA, runB, reads⟩ := (reverse_spec a xs la).agree_arr
    (CaseContracts.V0_15_2.H_6c696e7578.reverse_spec b xs lb)
    (fun _ _ h => h) (fun _ _ h => h) (by decide) (by decide) ha pa sa hb pb sb
  exact ⟨ma', mb', runA, runB, fun i hi => reads i (by simpa using hi)⟩

end Slices
