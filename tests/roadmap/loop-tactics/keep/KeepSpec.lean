import Keep.Gen
import ZigLean.Sep.Inv.Walked

/-!
# The nodes of `keep.zig`'s lists and the sums over them

The inputs of `air2lean-invgen` for the walks that keep nodes or add up their items (`Keep/Inv.lean`,
`--contract`): the assertion of one node, and the sums that the loops may compute. Which local holds which
sum, and everything else, the generator reads off the loops.
-/

namespace Keep
open Zig Zig.FAssn

/-- The node at `p`: its fields `next` and `val`. -/
abbrev node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn := up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v)

/-- The number of nodes. -/
abbrev count (xs : List (BitVec 32)) : Nat := xs.length

/-- The sum of the values. -/
abbrev values (xs : List (BitVec 32)) : Nat := (xs.map BitVec.toNat).sum

/-- The sum of the values from `p1` on, a parameter of the loop. -/
def valuesFrom (p1 : BitVec 32) : List (BitVec 32) → Nat
  | [] => 0
  | v :: vs => (if p1 ≤ v then v.toNat else 0) + valuesFrom p1 vs

attribute [fsym_arith] valuesFrom

end Keep
