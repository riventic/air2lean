import Consume.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Inv.ListSeg

/-!
# The contracts of the calls that `consume.zig`'s loops give their nodes to

The inputs of `air2lean-invgen` for the walks that give nodes away (`Consume/Inv.lean`, `--contract`): the assertion
of one node and, for each callee, one node next to what the callee uses besides it. Everything else the
generator reads off the loops.
-/

namespace Consume
open Zig Zig.FAssn

/-- The node at `p`: its fields `next` and `val`. -/
abbrev node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn := up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v)

/-- The pool at `pool`: a list of some nodes. -/
def Pool (pool : Ptr) : FAssn :=
  FAssn.ex fun hd : Option Ptr => FAssn.ex fun vs => up (pts pool 8 hd) ⋆ listSeg node hd none vs

/-- `put` takes the node into the pool. -/
theorem put_spec (pool p : Ptr) (v : BitVec 32) (q : Option Ptr) :
    FTotalTriple (node p v q ⋆ Pool pool) (put pool p) (fun _ => Pool pool) := by
  unfold Pool
  fsym [put]

/-- `clear` leaves the node without its value. -/
theorem clear_spec (p : Ptr) (v : BitVec 32) (q : Option Ptr) :
    FTotalTriple (node p v q) (clear p) (fun _ => node p 0 q) := by
  fsym [clear]

end Consume
