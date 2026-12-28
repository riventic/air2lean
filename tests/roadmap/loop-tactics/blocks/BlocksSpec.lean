import Blocks.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What blocks.zig's loops call (P09, values folded by a call)

`air2lean-invgen` reads the loops' invariants from these contracts (`--contract`): each call takes the value before and a
part of the array `xs`, at a pointer `q` into it. The loops are not named here.
-/

namespace Blocks

open Zig Zig.FAssn

/-- The word of the first four bytes, little-endian, into `h`. -/
def absorbStep (h : BitVec 32) (bs : List (BitVec 8)) : BitVec 32 :=
  mulWrap (h ^^^ (bs[0]!.setWidth 32 ||| bs[1]!.setWidth 32 <<< 8 ||| bs[2]!.setWidth 32 <<< 16 |||
    bs[3]!.setWidth 32 <<< 24)) 16777619

/-- One item into `h`. -/
def mixStep (h : BitVec 32) (x : BitVec 16) : BitVec 32 := mulWrap (h ^^^ x.setWidth 32) 31

/-- `absorb` on a block that is an array of its own. -/
theorem absorb_block (s q : Ptr) (h : BitVec 32) (bs : List (BitVec 8)) (hl : bs.length = 4) :
    FTotalTriple (up (pts s 4 h) ⋆ up (arr q bs)) (absorb s q)
      (fun _ => up (pts s 4 (absorbStep h bs)) ⋆ up (arr q bs)) := by
  match bs, hl with
  | [a, b, c, d], _ => fsym [absorb, absorbStep]

/-- `absorb` on the four bytes at `q` of the array `xs` at `p`. -/
theorem absorb_spec (s p q : Ptr) (h : BitVec 32) (xs : List (BitVec 8)) (hq : q.block = p.block) (h0 : p.off ≤ q.off)
    (hl : (q.off - p.off).toNat + 4 ≤ xs.length) :
    FTotalTriple (up (pts s 4 h) ⋆ up (arr p xs)) (absorb s q)
      (fun _ => up (pts s 4 (absorbStep h ((xs.drop (q.off - p.off).toNat).take 4))) ⋆ up (arr p xs)) := by
  have e := Ptr.eq_add_items (n := 1) hq h0 (Nat.mod_one _)
  rw [Nat.div_one] at e
  generalize (q.off - p.off).toNat = j at hl e ⊢
  subst e
  exact FTotalTriple.arr_slice (T := BitVec 8) (by decide) (by decide) hl
    (absorb_block _ _ _ _ (by rw [List.length_take, List.length_drop]; omega))

/-- `mix` on an item that is an array of its own. -/
theorem mix_item (h : BitVec 32) (q : Ptr) (xs : List (BitVec 16)) (hl : xs.length = 1) :
    FTotalTriple (up (arr q xs)) (mix h q) (fun r => ⟪r = mixStep h xs[0]!⟫ ⋆ up (arr q xs)) := by
  match xs, hl with
  | [x], _ =>
    fsym [mix]
    rename_i hx _ _ _ _
    exact congrArg (fun y => mulWrap (h ^^^ y) 31) (BitVec.eq_of_toNat_eq
      (hx.trans (BitVec.toNat_setWidth_of_le (w := 16) (w' := 32) (by decide)).symm))

/-- `mix` on the item at `q` of the array `xs` at `p`. -/
theorem mix_spec (h : BitVec 32) (p q : Ptr) (xs : List (BitVec 16)) (hq : q.block = p.block) (h0 : p.off ≤ q.off)
    (hm : (q.off - p.off).toNat % 2 = 0) (hl : (q.off - p.off).toNat / 2 < xs.length) :
    FTotalTriple (up (arr p xs)) (mix h q)
      (fun r => ⟪r = mixStep h xs[(q.off - p.off).toNat / 2]!⟫ ⋆ up (arr p xs)) := by
  have e := Ptr.eq_add_items (n := 2) hq h0 hm
  generalize (q.off - p.off).toNat / 2 = j at hl e ⊢
  subst e
  have item := mix_item h (p.add (2 * j)) ((xs.drop j).take 1) (by rw [List.length_take, List.length_drop]; omega)
  have hj : ((xs.drop j).take 1)[0]! = xs[j]! := by simp [List.getElem!_eq_getElem?_getD]
  rw [hj] at item
  exact ((FTotalTriple.arr_slice (T := BitVec 16) (P := FAssn.emp) (by decide) (by decide) hl
    (item.pre fun _ hr => sep_emp.mp (sep_comm hr))).pre fun _ hr => sep_comm (sep_emp.mpr hr))

end Blocks
