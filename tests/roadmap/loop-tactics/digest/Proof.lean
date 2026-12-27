import Digest.Gen
import Digest.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# Values folded over the items passed: the clients of `Digest/Inv.lean` (P09)

Each theorem is one `fsym` walk, which applies the loop's generated invariant, measure and exit post. What the fold of the
generated step is, a lemma says of the function's own specification (`foldUp_take`, `foldUp_vectorFrom`, `foldUp_congr`:
ZigLean/Sep/Inv/Fold.lean). The items have any number. No step is counted (`unmetered`), and the stack is not named.
-/

open Zig Zig.FAssn

namespace Digest

variable {a : Nat}

/-- One byte of FNV-1a. -/
def fnvStep (h : BitVec 32) (b : BitVec 8) : BitVec 32 := mulWrap (h ^^^ b.setWidth 32) 16777619

theorem fnv_fold (xs : List (BitVec 8)) (h : BitVec 32) {n : Nat} (hn : n = xs.length) :
    foldUp (fun u x => mulWrap (x ^^^ BitVec.ofNat 32 xs[u]!.toNat) 16777619) 0 n h = xs.foldl fnvStep h := by
  subst hn
  exact (foldUp_congr fun u x _ _ => by simp [fnvStep, BitVec.setWidth_eq_ofNat_toNat]).trans <|
    (foldUp_take fnvStep xs h (Nat.le_refl _)).trans (by rw [List.take_length])

/-- `fnv` hashes the bytes into the value in memory. -/
theorem fnv_total (s p : Ptr) (n : BitVec 64) (h : BitVec 32) (xs : List (BitVec 8)) (ha : 4 ∣ a) (hl : xs.length = n.toNat) :
    FTotalTriple (up (pts s a h) ⋆ up (arr p xs) ⋆ unmetered) (fnv s p n)
      (fun _ => up (pts s a (xs.foldl fnvStep h)) ⋆ up (arr p xs) ⋆ unmetered) := by
  unfold fnv
  fsym [fnv_fold]

end Digest
