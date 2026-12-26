import ZigLean.Sep.Fsym.AutoAll

/-!
# `fsym` with the items of a slice, each in its cell (`ZigLean/Sep/Mem/ItemCells.lean`)

Library-only examples: an item loaded at an index, whole or as a part of what the list names; the item after
the ones a loop has passed; an array as its cells and back; and the item that is handled joining the ones
before it (`handled_next`, `ZigLean/Sep/Inv/Swept.lean`).
-/

namespace SepAuto.ItemCells

open Zig Zig.FAssn

variable (p : Ptr) (i : BitVec 64)

def loadItem : MemM (BitVec 32) := Zig.load (BitVec 32) 4 (p.elem 4 i)

/-- An item is read, and the items stay. -/
theorem load_total (xs : List (BitVec 32)) (hi : i.toNat < xs.length) :
    FTotalTriple (itemCells p 4 xs) (loadItem p i) (fun v => ⟪v = xs[i.toNat]⟫ ⋆ itemCells p 4 xs) := by
  fsym [loadItem]

/-- The item after `zs` is `x`, of which the slice holds the first part. -/
theorem next_total (zs ys : List (BitVec 32 × Nat)) (x : BitVec 32 × Nat) (hi : i.toNat = zs.length) :
    FTotalTriple (itemCells p 4 ((zs ++ x :: ys).map (·.1))) (loadItem p i)
      (fun v => ⟪v = x.1⟫ ⋆ itemCells p 4 ((zs ++ x :: ys).map (·.1))) := by
  fsym [loadItem]

/-- Nothing bounds the index: no proof. -/
example (xs : List (BitVec 32)) : True := by
  fail_if_success
    have : FTotalTriple (itemCells p 4 xs) (loadItem p i) (fun _ => itemCells p 4 xs) := by fsym [loadItem]
  trivial

/-- The item before the next one is another one: no proof. -/
example (zs ys : List (BitVec 32)) (x : BitVec 32) (hi : i.toNat + 1 = zs.length) : True := by
  fail_if_success
    have : FTotalTriple (itemCells p 4 (zs ++ x :: ys)) (loadItem p i)
        (fun v => ⟪v = x⟫ ⋆ itemCells p 4 (zs ++ x :: ys)) := by fsym [loadItem]
  trivial

section Array

variable {c : MemM Unit} (q : Ptr) (xs : List (BitVec 32))

/-- A command over the cells runs on the array, and the array is whole after it. -/
theorem array_total (h : FTotalTriple (itemCells q 4 xs) c (fun _ => itemCells q 4 xs)) :
    FTotalTriple (up (arr q xs)) (do c; c) (fun _ => up (arr q xs)) := by
  fsym [h, EUpd.arr_of_itemCells]

end Array

/-- A cell is handled: its item goes from the rest to the front. -/
theorem handled_total (zs ys : List (Ptr × BitVec 32)) (x : Ptr × BitVec 32) (v : BitVec 32) :
    FTotalTriple (eachItem (handled fun x => up (pts x.1 4 v)) zs ⋆ eachItem (fun x => up (pts x.1 4 x.2)) (x :: ys))
      (Zig.store 4 x.1 v)
      (fun _ => FAssn.ex fun zs' => FAssn.ex fun ys' => ⟪zs ++ x :: ys = zs' ++ ys' ∧ zs'.length = zs.length + 1⟫ ⋆
        eachItem (handled fun x => up (pts x.1 4 v)) zs' ⋆ eachItem (fun x => up (pts x.1 4 x.2)) ys') := by
  fsym

end SepAuto.ItemCells
