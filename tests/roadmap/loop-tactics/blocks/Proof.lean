import BlocksSpec
import Blocks.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# Values folded by a call: the clients of `Blocks/Inv.lean` (P09)

Each theorem is one `fsym` walk, which applies the loop's generated invariant, measure and exit post; the body's call goes
by its contract (BlocksSpec.lean). The arrays have any length. No step is counted (`unmetered`).
-/

open Zig Zig.FAssn

namespace Blocks

/-- The state after the first `n` blocks of `xs`. -/
def absorbed (xs : List (BitVec 8)) (h : BitVec 32) : Nat → BitVec 32
  | 0 => h
  | n + 1 => absorbStep (absorbed xs h n) ((xs.drop (4 * n)).take 4)

/-- The fold of the generated invariant, from the first block, is `absorbed`. -/
theorem absorbed_fold {xs : List (BitVec 8)} {h w : BitVec 32} {o n k : Nat}
    (hf : Folded (fun u x => absorbStep x ((xs.drop (o + 4 * u)).take 4)) 0 h n w) (ho : o = 0) (hn : n = k) :
    w = absorbed xs h k := by
  rw [folded_iff] at hf
  subst ho hn hf
  induction n with
  | zero => rfl
  | succ n ih => rw [foldUp_succ (Nat.zero_le n), ih, Nat.zero_add]; rfl

/-- `blocks` puts the whole blocks into the state. -/
theorem blocks_total (s p : Ptr) (n : BitVec 64) (h : BitVec 32) (xs : List (BitVec 8)) (hl : xs.length = n.toNat) :
    FTotalTriple (up (pts s 4 h) ⋆ up (arr p xs) ⋆ unmetered) (blocks s p n)
      (fun _ => up (pts s 4 (absorbed xs h (xs.length / 4))) ⋆ up (arr p xs) ⋆ unmetered) := by
  unfold blocks
  fsym [absorb_spec]
  rename_i hc
  obtain rfl := absorbed_fold (k := xs.length / 4) hc (by fsym_arith) (by fsym_arith)
  exact .of_imp fun _ h => h

/-- `items` returns the items' hash. -/
theorem items_total (p : Ptr) (n : BitVec 64) (xs : List (BitVec 16)) (hl : xs.length = n.toNat) :
    FTotalTriple (up (arr p xs) ⋆ unmetered) (items_air2lean1 p n)
      (fun r => ⟪r = xs.foldl mixStep 7⟫ ⋆ up (arr p xs) ⋆ unmetered) := by
  unfold items_air2lean1
  fsym [mix_spec]
  rename_i hc
  exact hc.foldl (g := mixStep) (xs := xs) (fun u x => by simp) rfl (by fsym_arith)

/-- `lanes` puts the whole blocks into both states. -/
theorem lanes_total (s t p : Ptr) (n : BitVec 64) (h k : BitVec 32) (xs : List (BitVec 8)) (hl : xs.length = n.toNat) :
    FTotalTriple (up (pts s 4 h) ⋆ up (pts t 4 k) ⋆ up (arr p xs) ⋆ unmetered) (lanes s t p n)
      (fun _ => up (pts s 4 (absorbed xs h (xs.length / 4))) ⋆ up (pts t 4 (absorbed xs k (xs.length / 4))) ⋆
        up (arr p xs) ⋆ unmetered) := by
  unfold lanes
  fsym [absorb_spec]
  rename_i hc hd
  obtain rfl := absorbed_fold (k := xs.length / 4) hc (by fsym_arith) (by fsym_arith)
  obtain rfl := absorbed_fold (k := xs.length / 4) hd (by fsym_arith) (by fsym_arith)
  exact .of_imp fun _ h => h

end Blocks
