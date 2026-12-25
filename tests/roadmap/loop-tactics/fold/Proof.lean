import Fold.Inv
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Core.Witness
import ZigLean.Sep.Inv.TSum
import ZigLean.Sep.Inv.Fold

/-!
# Translated folds with generated invariants, in the full-state logic

`Fold/Gen.lean` is the committed translation of `fold.zig` (retained AIR in `air/`, checked byte for
byte by `check.sh`). Each function moves a local by a term over the local itself, the counter and the
items at it. `air2lean-invgen` states the local as the fold of that term (`Folded`,
`ZigLean/Sep/Inv/Fold.lean`) and a checked sum of a term as the library sum `tsum`
(`Fold/Inv.lean`); each function here is a bare `fsym` walk. Only the specifications are written by
hand.
-/

namespace Fold.Proof
open Zig Zig.FAssn Zig.Auto

/-- `fnv` is the FNV-1a hash: the steps in the order of the bytes. -/
theorem fnv_total (P : FAssn) (xs : Array (BitVec 8)) (hs : xs.size < 2 ^ 64) :
    FTotalTriple P (StateT.lift (fnv xs) : MemM (BitVec 32))
      (fun r => ⟪r = foldUp (fun u y => (y ^^^ xs[u]!.setWidth 32) * 16777619#32) 0 xs.size 2166136261#32⟫ ⋆ P) := by
  fsym

/-- `fnv` as the fold of the array. -/
theorem fnv_spec (xs : Array (BitVec 8)) (hs : xs.size < 2 ^ 64) :
    fnv xs = pure (xs.foldl (fun h x => (h ^^^ x.setWidth 32) * 16777619#32) 2166136261#32) := by
  obtain ⟨r, hr, rfl⟩ := FTotalTriple.result_spec (post := fun r => r = _)
    (by simpa only [Zig.Auto.sep_emp_eq'] using fnv_total .emp xs hs)
  rw [hr, foldUp_items (fun (h : BitVec 32) (x : BitVec 8) => (h ^^^ x.setWidth 32) * 16777619#32)]

/-- `horner` rounds each product and each sum in the order of the coefficients. -/
theorem horner_total (P : FAssn) (cs : Array F32) (x : F32) (hs : cs.size < 2 ^ 64) :
    FTotalTriple P (StateT.lift (horner cs x) : MemM F32)
      (fun r => ⟪r = foldUp (fun u y => Zig.Float.add (Zig.Float.mul y x) cs[u]!) 0 cs.size
        (Zig.Float.ofBits 0#32)⟫ ⋆ P) := by
  fsym

/-- `mix` folds the counter's values. -/
theorem mix_total (P : FAssn) (n seed : BitVec 64) :
    FTotalTriple P (StateT.lift (mix n seed) : MemM (BitVec 64))
      (fun r => ⟪r = foldUp (fun u y => (y ^^^ BitVec.ofNat 64 u) * 0x9e3779b97f4a7c15#64) 0 n.toNat seed⟫ ⋆ P) := by
  fsym

/-- `both` folds two locals, each over the items of both slices. -/
theorem both_total (P : FAssn) (xs ys : Array (BitVec 16)) (hs : xs.size < 2 ^ 64) (hlen : xs.size = ys.size) :
    FTotalTriple P (StateT.lift (both xs ys) : MemM (BitVec 16))
      (fun r => ⟪r = foldUp (fun u y => y ^^^ (xs[u]! &&& ys[u]!)) 0 xs.size 0#16 ^^^
        foldUp (fun u y => y * xs[u]! - ys[u]!) 0 xs.size 1#16⟫ ⋆ P) := by
  fsym

/-- `least` folds the minimum, with a widened term as its other operand. -/
theorem least_total (P : FAssn) (xs : Array (BitVec 8)) (m : BitVec 8) (hs : xs.size < 2 ^ 64) :
    FTotalTriple P (StateT.lift (least xs m) : MemM (BitVec 32))
      (fun r => ⟪r = foldUp (fun u y => Zig.min false y ((xs[u]! ^^^ m).setWidth 32)) 0 xs.size
        0xffffffff#32⟫ ⋆ P) := by
  fsym

/-- `masked` is the exact sum of the masked items, where it fits. -/
theorem masked_total (P : FAssn) (xs : Array (BitVec 32)) (m : BitVec 32) (hs : xs.size < 2 ^ 64)
    (hfit : tsum xs.size (fun u => (xs[u]! &&& m).toNat) < 2 ^ 64) :
    FTotalTriple P (StateT.lift (masked xs m) : MemM (BitVec 64))
      (fun r => ⟪r.toNat = tsum xs.size (fun u => (xs[u]! &&& m).toNat)⟫ ⋆ P) := by
  fsym

nonvacuity_witness fnv_total :=
  ⟨Zig.FAssn.emp, #[1#8, 2#8], by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness both_total :=
  ⟨Zig.FAssn.emp, #[1#16], #[2#16], by decide, rfl, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness masked_total :=
  ⟨Zig.FAssn.emp, #[1#32, 6#32], 3#32, by decide, by decide, Zig.Witness.FAdmit.of_emp⟩

end Fold.Proof
