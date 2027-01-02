import Joins.Gen
import Joins.Inv
import ReserveSpec
import ZigLean.Sep.Fsym.AutoAll

/-!
# What `joins.zig`'s functions promise

The input of `air2lean-invgen` for the states at the joins of their bodies (`Joins/StatesInv.lean`, `--joins`), and for the
loop of `reserve` (`ReserveSpec.lean`). `Proof.lean` proves the statements, each by one walk from the generated states.
-/

namespace Joins
open Zig Zig.FAssn

/-- `clip` cuts the word at `p` to at most `limit`, which is not 0, and returns what is left to it. -/
def ClipStmt : Prop :=
  ∀ (p : Ptr) (limit v : BitVec 32), 0 < limit.toNat →
    FTotalTriple (up (pts p 4 v) ⋆ plain) (clip p limit) (fun r => FAssn.ex fun w : BitVec 32 =>
      ⟪0 < w.toNat ∧ w.toNat + r.toNat = limit.toNat⟫ ⋆ up (pts p 4 w) ⋆ plain)

/-- `mark` leaves a list with as many nodes, and answers `false` for an empty one. -/
def MarkStmt : Prop :=
  ∀ (h c : Ptr) (val m : BitVec 32) (x : Option Ptr) (xs : List (BitVec 32)), AtomicPtrVal.isUndef x = false →
    FTotalTriple (up (pts h 8 x) ⋆ listSeg node x none xs ⋆ up (pts c 4 m) ⋆ plain) (mark h c val) (fun r =>
      FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun m' : BitVec 32 =>
        ⟪ys.length = xs.length ∧ (r = true → 0 < xs.length)⟫ ⋆
          up (pts h 8 x) ⋆ listSeg node x none ys ⋆ up (pts c 4 m') ⋆ plain)

/-- `take` gives the first node of a list apart, or nothing. -/
def TakeStmt : Prop :=
  ∀ (h : Ptr) (val : BitVec 32) (x : Option Ptr) (xs : List (BitVec 32)), AtomicPtrVal.isUndef x = false →
    FTotalTriple (up (pts h 8 x) ⋆ listSeg node x none xs ⋆ plain) (take h val) (fun
      | none => up (pts h 8 x) ⋆ listSeg node x none xs ⋆ plain
      | some n => FAssn.ex fun y : Option Ptr => FAssn.ex fun ys : List (BitVec 32) =>
          ⟪xs.length = ys.length + 1⟫ ⋆ up (pts h 8 y) ⋆ node n val y ⋆ listSeg node y none ys ⋆ plain)

end Joins
