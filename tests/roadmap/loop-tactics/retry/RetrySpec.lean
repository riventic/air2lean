import Retry.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What `retry.zig`'s functions promise

The input of `air2lean-invgen` for the loops that try again (`Retry/Inv.lean`, `--contract`): the statements of
the functions that run them. `Proof.lean` proves `ClaimStmt` and `PushStmt` by the generated invariants.
-/

namespace Retry
open Zig Zig.FAssn

/-- The counter at `p` holds `c`, at most `limit`. -/
def Count (p : Ptr) (limit c : BitVec 64) : FAssn := ⟪c.toNat ≤ limit.toNat⟫ ⋆ wpts p c

/-- `claim` counts `n` more, if they fit below the limit, and writes the old count to `q`. -/
def ClaimStmt : Prop :=
  ∀ (p q : Ptr) (n limit c x : BitVec 64),
    CTriple (Tgt := Tgt) (Count p limit c ⋆ up (pts q 8 x) ⋆ plain) (claim p n limit q) (fun
      | true => ⟪c.toNat + n.toNat ≤ limit.toNat⟫ ⋆ Count p limit (c + n) ⋆ up (pts q 8 c) ⋆ plain
      | false => ⟪limit.toNat < c.toNat + n.toNat⟫ ⋆ Count p limit c ⋆ up (pts q 8 x) ⋆ plain)

/-- The node at `p`: its fields `next` and `val`. -/
abbrev node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn := up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v)

/-- The stack whose head word is at `p` holds `xs`. -/
def Stack (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  FAssn.ex fun top : Option Ptr => ⟪AtomicPtrVal.isUndef top = false⟫ ⋆ aptsE p top ⋆ listSeg node top none xs

/-- `push` puts the node at `n` on the stack, whatever its link was. -/
def PushStmt : Prop :=
  ∀ (p n : Ptr) (v : BitVec 32) (q : Option Ptr) (xs : List (BitVec 32)),
    CTriple (Tgt := Tgt) (Stack p xs ⋆ node n v q ⋆ plain) (push p n) (fun _ => Stack p (v :: xs) ⋆ plain)

/-- `drain` sets the count to `0` and returns the old one. Not proved: its loop is outside the family, and the
generator must say so for this statement. -/
def DrainStmt : Prop :=
  ∀ (p : Ptr) (c : BitVec 64), CTriple (Tgt := Tgt) (wpts p c ⋆ plain) (drain p) (fun r => ⟪r = c⟫ ⋆ wpts p 0 ⋆ plain)

end Retry
