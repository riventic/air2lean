import Proofs.Variants.Gen.V0_14_1.H_6c696e7578.Gen
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Witness
import ZigLean.Witness

/-!
# The Variants theorems for each golden case with its own translation

The theorems of `Proofs/Variants/Proofs.lean`, with the same statements, over the committed
module of each golden case whose translation is not the public one (0.14.1 on Linux: `scale`
writes the payload fields of `rect` before the retag). Each statement names only library values
and the case's own generated declarations; `fsym` walks that case's own `scale`.
-/

-- Only these names: `Zig.Full` has a `Shape` of its own.
open scoped Zig.Full
open Zig (MemM)
open Zig.Full (FAssn FTotalTriple)

namespace Variants.CaseContracts.V0_14_1.H_6c696e7578

open Variants.Gen.V0_14_1.H_6c696e7578

theorem lightOf_toBits (l : Light) : lightOf l.toBits = pure l := by
  cases l <;> rfl

theorem prioValue_spec (p : Prio) : prioValue p = pure p.toBits := by
  cases p <;> rfl

theorem isUrgent_spec (p : Prio) : isUrgent p = pure (p == .high) := by
  cases p <;> rfl

theorem area_undef (r : BitVec 32) (w : List String) :
    area (.undef_circle r w) = throw .unspecified := rfl

theorem radius_spec (s : Shape) :
    radius s = match s with
      | .circle r => pure r
      | .undef_circle _ _ => throw .unspecified
      | _ => throw .panic := by
  cases s <;> rfl

theorem isRound_spec (s : Shape) : isRound s = pure (s.tag == .circle) := by
  cases s <;> rfl

theorem scale_circle (P : FAssn) (r k : BitVec 32) (h : r.toNat * k.toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (scale (.circle r) k) : MemM Shape)
      (fun s => ⟪s = .circle (r * k)⟫ ⋆ P) := by
  fsym

theorem scale_rect (P : FAssn) (w h k : BitVec 32) (hw : w.toNat * k.toNat < 2 ^ 32)
    (hh : h.toNat * k.toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (scale (.rect ⟨w, h⟩) k) : MemM Shape)
      (fun s => ⟪s = .rect ⟨w * k, h * k⟩⟫ ⋆ P) := by
  fsym

theorem scale_square (P : FAssn) (a k : BitVec 32) (h : a.toNat * k.toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (scale (.square a) k) : MemM Shape)
      (fun s => ⟪s = .square (a * k)⟫ ⋆ P) := by
  fsym

theorem scale_empty (P : FAssn) (k : BitVec 32) :
    FTotalTriple P (StateT.lift (scale .empty k) : MemM Shape) (fun s => ⟪s = .empty⟫ ⋆ P) := by
  fsym

nonvacuity_witness scale_circle := ⟨Zig.Full.FAssn.emp, 3, 2, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness scale_rect :=
  ⟨Zig.Full.FAssn.emp, 3, 4, 2, by decide, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness scale_square := ⟨Zig.Full.FAssn.emp, 3, 2, by decide, Zig.Witness.FAdmit.of_emp⟩

end Variants.CaseContracts.V0_14_1.H_6c696e7578
