import Indexed.Gen
import Indexed.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# Arrays written by index: the clients of `Indexed/Inv.lean` (P09)

Each theorem is one `fsym` walk: it applies the loop's generated invariant, measure and exit post, and the library's rules
read the recurrence at the exit as the function that the statement names (`ZigLean/Sep/Inv/Fill.lean`). The arrays have any
length, and the ones that a loop fills may be undefined before. No step is counted (`unmetered`), and the stack is not named.
-/

open Zig Zig.FAssn

namespace Indexed

variable {A S a : Nat} {K : BlockKind} {ws : Array Byte}

theorem triples_step (u : Nat) : mulWrap (Zig.trunc 32 (BitVec.ofNat 64 u)) 3 = mulWrap (BitVec.ofNat 32 u) 3 := by
  simp [Zig.trunc]

/-- `out[i] = i * 3`, from undefined memory. -/
theorem triples_total (p : Ptr) (n : BitVec 64) (ha : 4 ∣ a) (hs : ws.size = 4 * n.toNat) :
    FTotalTriple (up (regionIn p A S K a ws) ⋆ unmetered) (triples p n)
      (fun _ => up (arr p ((List.range n.toNat).map fun u => mulWrap (BitVec.ofNat 32 u) 3)) ⋆ unmetered) := by
  unfold triples
  fsym [EUpd.region_fillUp_zero (ha := ha) (fun u => mulWrap (BitVec.ofNat 32 u) 3) fun u _ _ _ => triples_step u]

/-- The sequence that starts with `x`, `y`, each later item the sum of the two before. -/
def fibs (x y : BitVec 64) : Nat → BitVec 64
  | 0 => x
  | 1 => y
  | n + 2 => fibs x y (n + 1) + fibs x y n

theorem fibs_step {x y : BitVec 64} (u : Nat) (hu : 2 ≤ u) (f : Nat → BitVec 64) (h : ∀ k, k < u → f k = fibs x y k) :
    addWrap (f (u - 1)) (f (u - 2)) = fibs x y u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hu
  rw [h _ (by omega), h _ (by omega)]; rfl

/-- `out[i] = out[i - 1] + out[i - 2]`, after two items that the caller stored. -/
theorem fib_total (p : Ptr) (n : BitVec 64) (x y : BitVec 64) (ha : 8 ∣ a) (hs : ws.size = 8 * n.toNat)
    (h2 : 2 ≤ n.toNat) (h : FirstItems (fibs x y) ws 2) :
    FTotalTriple (up (regionIn p A S K a ws) ⋆ unmetered) (fib p n)
      (fun _ => up (arr p ((List.range n.toNat).map (fibs x y))) ⋆ unmetered) := by
  unfold fib
  have h0 : ∀ k, k < 2 → itemAt (BitVec 64) ws k = fibs x y k := fun k hk => h.itemAt_eq hk
  fsym [EUpd.region_fillUp (T := BitVec 64) (ha := ha) (fibs x y) fun u hu _ => fibs_step u hu]

/-- The sums of the first items of `xs`, from `x` on. -/
def sumsOf (x : BitVec 16) (xs : List (BitVec 16)) : Nat → BitVec 16
  | 0 => x
  | n + 1 => sumsOf x xs n + xs[n + 1]!

theorem sumsOf_step {x : BitVec 16} {xs : List (BitVec 16)} (u : Nat) (hu : 1 ≤ u) (f : Nat → BitVec 16)
    (h : ∀ k, k < u → f k = sumsOf x xs k) : addWrap (f (u - 1)) xs[u]! = sumsOf x xs u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hu
  rw [h _ (by omega)]; rfl

/-- `out[i] = out[i - 1] + xs[i]`, after one item that the caller stored. -/
theorem sums_total (p q : Ptr) (n : BitVec 64) (x : BitVec 16) (xs : List (BitVec 16)) (ha : 2 ∣ a) (hs : ws.size = 2 * n.toNat)
    (h1 : 1 ≤ n.toNat) (hl : xs.length = n.toNat) (h : FirstItems (sumsOf x xs) ws 1) :
    FTotalTriple (up (regionIn p A S K a ws) ⋆ up (arr q xs) ⋆ unmetered) (sums p q n)
      (fun _ => up (arr p ((List.range n.toNat).map (sumsOf x xs))) ⋆ up (arr q xs) ⋆ unmetered) := by
  unfold sums
  have h0 : ∀ k, k < 1 → itemAt (BitVec 16) ws k = sumsOf x xs k := fun k hk => h.itemAt_eq hk
  fsym [EUpd.region_fillUp (T := BitVec 16) (ha := ha) (sumsOf x xs) fun u hu _ => sumsOf_step u hu]

/-- `dst[i] += src[i]` over two slices. -/
theorem addInto_total (p q : Ptr) (n : BitVec 64) (xs ys : List (BitVec 16)) (hx : xs.length = n.toNat)
    (hy : ys.length = n.toNat) :
    FTotalTriple (up (arr p xs) ⋆ up (arr q ys) ⋆ unmetered) (addInto p q n)
      (fun _ => up (arr p (List.zipWith addWrap xs ys)) ⋆ up (arr q ys) ⋆ unmetered) := by
  unfold addInto
  fsym [EUpd.folded_listZipWith (g := addWrap)]

/-- `h[i] += v[i]` over two arrays of a fixed length. -/
theorem addBlock_total (p q : Ptr) (H v : Vector (BitVec 32) 8) (ha : 4 ∣ a) :
    FTotalTriple (up (pts p a H) ⋆ up (pts q a v) ⋆ unmetered) (addBlock p q)
      (fun _ => up (pts p a (Vector.zipWith addWrap H v)) ⋆ up (pts q a v) ⋆ unmetered) := by
  unfold addBlock
  fsym [EUpd.folded_zipWith (g := addWrap)]

/-- The big-endian bytes of each word, at a computed index. -/
theorem bytesOf_total (p q : Ptr) (v : Vector (BitVec 32) 8) (ha : 4 ∣ a) (hs : ws.size = 32) :
    FTotalTriple (up (regionIn p A S K a ws) ⋆ up (pts q a v) ⋆ unmetered) (bytesOf p q)
      (fun _ => up (arr p ((List.range 8).map fun u => BitCast.toLanes (n := 4) (w := 8) (byteSwap v[u]!))) ⋆
        up (pts q a v) ⋆ unmetered) := by
  have := lawfulEnc_vector (α := BitVec 8) 4
  unfold bytesOf
  fsym [EUpd.region_fillUp_zero (T := Vector (BitVec 8) 4) (ha := Nat.one_dvd a) (fun u => BitCast.toLanes (n := 4) (w := 8) (byteSwap v[u]!))
    fun _ _ _ _ => rfl]

end Indexed
