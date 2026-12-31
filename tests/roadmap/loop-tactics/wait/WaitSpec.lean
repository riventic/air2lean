import Wait.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# The questions that `wait.zig`'s loops ask

The input of `air2lean-invgen` for the loops that wait for an answer (`Wait/Inv.lean`, `--contract`): what one call of each
function does, by its answer. The rules of `move` and `read` say what is left after an answer that asks again; the one of
`poll` does not, and the generator must say so.
-/

namespace Wait
open Zig Zig.FAssn

/-- `k` units at `p`, `d` of them moved to `q`. -/
@[fsym_atom] def Units (p q : Ptr) (k d : Nat) : FAssn :=
  FAssn.ex fun a : BitVec 32 => FAssn.ex fun b : BitVec 32 =>
    ⟪a.toNat = k ∧ b.toNat = d ∧ k + d < 2 ^ 32⟫ ⋆ up (pts p 4 a) ⋆ up (pts q 4 b)

/-- One call of `move`: a unit less at `p`, and no unit lost. -/
theorem move_spec (p q : Ptr) (k d : Nat) :
    FTotalTriple (Units p q k d) (move p q) (fun
      | true => ⟪k = 0⟫ ⋆ Units p q 0 (k + d)
      | false => FAssn.ex fun k' => FAssn.ex fun d' => ⟪k = k' + 1 ∧ k' + d' = k + d⟫ ⋆ Units p q k' d') := by
  unfold Units
  fsym [move]

/-- One call of `read`: 0 with a unit less, or the last answer. -/
theorem read_spec (p : Ptr) (c : BitVec 32) :
    FTotalTriple (up (pts p 4 c)) (read p) (fun v =>
      if v = 0 then FAssn.ex fun c' : BitVec 32 => ⟪c.toNat = c'.toNat + 1⟫ ⋆ up (pts p 4 c')
      else ⟪v = 7 ∧ c.toNat = 0⟫ ⋆ up (pts p 4 (0 : BitVec 32))) := by
  fsym [read]

/-- One call of `poll`. True, but it says of no count that it goes down. -/
theorem poll_spec (p : Ptr) (c : BitVec 32) :
    FTotalTriple (up (pts p 4 c)) (poll p) (fun
      | true => ⟪c.toNat = 0⟫ ⋆ up (pts p 4 c)
      | false => FAssn.ex fun c' : BitVec 32 => ⟪c'.toNat ≤ c.toNat⟫ ⋆ up (pts p 4 c')) := by
  fsym [poll]

end Wait
