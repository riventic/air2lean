import Joins.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What `reserve` promises, and a node of the lists

The input of `air2lean-invgen` for the loop of `reserve` (`Joins/Inv.lean`, `--contract`).
-/

namespace Joins
open Zig Zig.FAssn

/-- The node at `p`: its fields `next` and `val`. -/
abbrev node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn := up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v)

/-- `reserve` counts some of the `n` units, as many as fit below the limit; `false`: it counted none. -/
def ReserveStmt : Prop :=
  ∀ (p : Ptr) (n limit c : BitVec 64),
    CTriple (Tgt := Tgt) (⟪c.toNat ≤ limit.toNat⟫ ⋆ wpts p c ⋆ plain) (reserve p n limit) (fun
      | true => FAssn.ex fun c' : BitVec 64 => ⟪c.toNat < c'.toNat ∧ c'.toNat ≤ limit.toNat ∧ c'.toNat ≤ c.toNat + n.toNat⟫ ⋆
          wpts p c' ⋆ plain
      | false => wpts p c ⋆ plain)

end Joins
