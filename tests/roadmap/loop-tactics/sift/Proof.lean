import Sift.Gen
import Sift.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# The order of a binary heap: the clients of `Sift/Inv.lean` (P09)

Each theorem is one `fsym` walk: it applies the loop's generated invariant, measure and exit post, and the library's rules
(`ZigLean/Sep/Inv/Sift.lean`) make the exchanges a heap of the same items. The arrays have any length below half of the
address space, the bound that `2 * i + 2` needs. No step is counted (`unmetered`), and the stack is not named.
-/

open Zig Zig.FAssn

namespace Sift

/-- A heap of `u32` but for the item at `at`, which may be less than its parent: it goes up. -/
theorem up_total (p : Ptr) (n at_ : BitVec 64) (xs : List (BitVec 32)) (hn : xs.length = n.toNat)
    (ha : at_.toNat < n.toNat) (h : HeapUp (Zig.lt false) (listAt xs) xs.length at_.toNat) :
    FTotalTriple (Zig.FAssn.up (arr p xs) ⋆ unmetered) (Sift.up p n at_)
      (fun _ => FAssn.ex fun ys => ⟪ys.Perm xs ∧ HeapOrder (Zig.lt false) (listAt ys) xs.length⟫ ⋆
        Zig.FAssn.up (arr p ys) ⋆ unmetered) := by
  unfold Sift.up
  fsym

/-- The same with the greatest item first, over signed items. -/
theorem upMax_total (p : Ptr) (n at_ : BitVec 64) (xs : List (BitVec 16)) (hn : xs.length = n.toNat)
    (ha : at_.toNat < n.toNat) (h : HeapUp (Zig.gt true) (listAt xs) xs.length at_.toNat) :
    FTotalTriple (Zig.FAssn.up (arr p xs) ⋆ unmetered) (upMax p n at_)
      (fun _ => FAssn.ex fun ys => ⟪ys.Perm xs ∧ HeapOrder (Zig.gt true) (listAt ys) xs.length⟫ ⋆
        Zig.FAssn.up (arr p ys) ⋆ unmetered) := by
  unfold upMax
  fsym

/-- A heap but for its first item, which may be greater than its children: it goes down. -/
theorem down_total (p : Ptr) (n : BitVec 64) (xs : List (BitVec 32)) (hn : xs.length = n.toNat)
    (hl : 2 * n.toNat < 2 ^ 64) (h : HeapDown (Zig.lt false) (listAt xs) n.toNat 0) :
    FTotalTriple (Zig.FAssn.up (arr p xs) ⋆ unmetered) (down p n)
      (fun _ => FAssn.ex fun ys => ⟪ys.Perm xs ∧ HeapOrder (Zig.lt false) (listAt ys) n.toNat⟫ ⋆
        Zig.FAssn.up (arr p ys) ⋆ unmetered) := by
  unfold down
  fsym

/-- The same by a program that finds the lesser child first. -/
theorem downLeast_total (p : Ptr) (n : BitVec 64) (xs : List (BitVec 32)) (hn : xs.length = n.toNat)
    (hl : 2 * n.toNat < 2 ^ 64) (h : HeapDown (Zig.lt false) (listAt xs) n.toNat 0) :
    FTotalTriple (Zig.FAssn.up (arr p xs) ⋆ unmetered) (downLeast p n)
      (fun _ => FAssn.ex fun ys => ⟪ys.Perm xs ∧ HeapOrder (Zig.lt false) (listAt ys) n.toNat⟫ ⋆
        Zig.FAssn.up (arr p ys) ⋆ unmetered) := by
  unfold downLeast
  fsym

end Sift
