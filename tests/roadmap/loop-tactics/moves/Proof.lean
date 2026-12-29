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

/-- `balanced` decides whether the brackets of a text of at most 32 characters are balanced. -/
theorem balanced_total (κ : StackPos) [κ.Budgeted] (p : Ptr) (len : BitVec 64) (xs : List (BitVec 8))
    (h : len.toNat = xs.length) :
    FTotalTriple (room κ (stackCharge 32 1) ⋆ up (arr p xs) ⋆ unmetered) (balanced p len)
      (fun r => ⟪r = if xs.length ≤ 32 then closes xs [] else false⟫ ⋆ room κ (stackCharge 32 1) ⋆ up (arr p xs) ⋆ unmetered) := by
  fsym [balanced]

set_option maxHeartbeats 8000000 in
/-- `ranked` sums the items from the greatest one down, up to the first 0. -/
theorem ranked_total (p q : Ptr) (len : BitVec 64) (xs ys : List (BitVec 32)) (h : len.toNat = xs.length)
    (hy : len.toNat = ys.length) (hs : 2 * xs.length < 2 ^ 64) :
    FTotalTriple (up (arr p xs) ⋆ up (arr q ys) ⋆ unmetered) (ranked p len q)
      (fun r => ⟪r = fillRank xs []⟫ ⋆ up (arr p xs) ⋆ (FAssn.ex fun zs : List (BitVec 32) => up (arr q zs)) ⋆ unmetered) := by
  fsym [ranked]

end Moves.Proof
