import Moves.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# Loops that move items in and out of a structure, by generated invariants

`Moves/Gen.lean` is the committed translation of `moves.zig` (the retained AIR in `air/`, Zig 0.17.1;
`variants/0.16.0` the same program by Zig 0.16.0). The invariant, the measure and the exit post of each loop are generated
by `air2lean-invgen` into `Moves/Inv.lean` from the functions of `MovesSpec.lean`, so no invariant is written here. A
theorem says that the program ends, with the function's value at the whole input and an empty structure.
-/

namespace Moves.Proof
open Zig Zig.FAssn

/-- `unwind` sums the items from the last one to the first. -/
theorem unwind_total (p q : Ptr) (len : BitVec 64) (xs ys : List (BitVec 32)) (h : len.toNat = xs.length)
    (hy : len.toNat = ys.length) :
    FTotalTriple (up (arr p xs) ⋆ up (arr q ys) ⋆ plain) (unwind p len q)
      (fun r => ⟪r = pushSum xs []⟫ ⋆ up (arr p xs) ⋆ (FAssn.ex fun zs : List (BitVec 32) => up (arr q zs)) ⋆ plain) := by
  fsym [unwind]

set_option maxHeartbeats 1000000 in
/-- `balanced` decides whether the brackets of a text of at most 32 characters are balanced. -/
theorem balanced_total (κ : StackPos) [κ.Budgeted] (p : Ptr) (len : BitVec 64) (xs : List (BitVec 8))
    (h : len.toNat = xs.length) :
    FTotalTriple (room κ (stackCharge 32 1) ⋆ up (arr p xs) ⋆ unmetered) (balanced p len)
      (fun r => ⟪r = if xs.length ≤ 32 then closes xs [] else false⟫ ⋆ room κ (stackCharge 32 1) ⋆ up (arr p xs) ⋆ unmetered) := by
  fsym [balanced]

set_option maxHeartbeats 1000000 in
/-- `heaped` makes the items a heap of the returned length. Its contents are said by what popping them all computes. -/
theorem heaped_total (p q : Ptr) (len : BitVec 64) (xs ys : List (BitVec 32)) (h : len.toNat = xs.length)
    (hy : len.toNat = ys.length) :
    FTotalTriple (up (arr p xs) ⋆ up (arr q ys) ⋆ unmetered) (heaped p len q)
      (fun r => FAssn.ex fun zs : List (BitVec 32) =>
        ⟪HeapOrder (Zig.gt false) (listAt zs) r.toNat ∧
          Contents List.Perm (rankSum 0#32) (listAt zs) r.toNat (fillRank xs [])⟫ ⋆
        up (arr p xs) ⋆ up (arr q zs) ⋆ unmetered) := by
  fsym [heaped]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- `ranked` sums the items from the greatest one down, up to the first 0. -/
theorem ranked_total (κ : StackPos) [κ.Budgeted] (p : Ptr) (len : BitVec 64) (xs : List (BitVec 32))
    (h : len.toNat = xs.length) :
    FTotalTriple (room κ (stackCharge 128 4) ⋆ up (arr p xs) ⋆ unmetered) (ranked p len)
      (fun r => ⟪r = if xs.length ≤ 32 then fillRank xs [] else 0#32⟫ ⋆ room κ (stackCharge 128 4) ⋆
        up (arr p xs) ⋆ unmetered) := by
  fsym [ranked]

/-- A pop from a heap in a slice, by the library's rules for a list. (The walk of a sift down over a list takes minutes, so
no program of the fixture runs one: `../sift` has it.) -/
example {xs ys : List (BitVec 32)} {n : Nat} {sum r : BitVec 32} (hn : n < xs.length) (hx : listAt xs 0 ≠ 0#32)
    (h : Contents List.Perm (rankSum sum) (listAt xs) (n + 1) r) (ho : HeapOrder (Zig.gt false) (listAt xs) (n + 1))
    (hu : SiftedDown (Zig.gt false) n (listAt (xs.set 0 (listAt xs n))) 0 (listAt ys)) :
    Contents List.Perm (rankSum (sum * 31#32 + listAt xs 0)) (listAt ys) n r ∧ HeapOrder (Zig.gt false) (listAt ys) n := by
  constructor <;> fsym_arith

end Moves.Proof
