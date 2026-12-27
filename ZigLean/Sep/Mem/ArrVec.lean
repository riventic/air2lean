import ZigLean.ByteViews
import ZigLean.Sep.Mem.Arr

/-!
# A run of array items as one `[n]T` value

`load (Vector T n)` at item `k` of an array of `T`: the `n` items from `k` on, as `buf[k..][0..n].*`
reads them (`std.mem.readInt` reads the bytes of an integer this way). The array stays whole. The
bytes of `n` items are the bytes of a `Vector T n` (`arr_pts_vector`), so this holds for every item
type.
-/

namespace Zig

open Assn FAssn

variable {T : Type} [Enc T] {p : Ptr} {vs : List T}

/-- `n` items as a vector: the same bytes. -/
theorem arr_pts_vector {n : Nat} (hl : vs.length = n) {h : Heap} :
    Zig.arr p vs h ↔ pts p (Enc.align T) (⟨vs.toArray, by simpa using hl⟩ : Vector T n) h := by
  subst hl
  constructor
  · rintro ⟨A, S, K, bs, hA, hsz, hv, hb, hK⟩
    refine ⟨A, S, K, bs, hA, ?_, vector_decode_iff.mpr fun i hi => ?_, hb, hK⟩
    · rw [hsz, Nat.mul_comm]; rfl
    · simpa [Nat.mul_comm] using hv i hi
  · rintro ⟨A, S, K, bs, hA, hsz, hv, hb, hK⟩
    refine ⟨A, S, K, bs, hA, ?_, fun i hi => ?_, hb, hK⟩
    · rw [hsz, Nat.mul_comm]; rfl
    · simpa [Nat.mul_comm] using vector_decode_iff.mp hv i hi

/-- The `n` items from item `k` on. -/
def itemsAt (vs : List T) (k n : Nat) (h : k + n ≤ vs.length) : Vector T n :=
  ⟨((vs.drop k).take n).toArray, by simp; omega⟩

omit [Enc T] in
@[simp] theorem itemsAt_toList (vs : List T) (k n : Nat) (h : k + n ≤ vs.length) :
    (itemsAt vs k n h).toList = (vs.drop k).take n := rfl

omit [Enc T] in
/-- An item of the loaded vector is the array's item. -/
@[fsym_arith] theorem itemsAt_getElem (vs : List T) {k n i : Nat} (h : k + n ≤ vs.length) (hi : i < n) :
    (itemsAt vs k n h)[i] = vs[k + i] := by
  simp [itemsAt]

/-- An array split at two boundaries goes back together in an actual memory. -/
private theorem arr_rejoin {k n : Nat} {m : Mem} {h hF : Heap} (hn : 0 < Enc.size T)
    (hk : k + n ≤ vs.length)
    (hp : (Zig.arr p (vs.take k) ∗ (Zig.arr (p.add (Enc.size T * k)) ((vs.drop k).take n) ∗
      Zig.arr ((p.add (Enc.size T * k)).add (Enc.size T * n)) ((vs.drop k).drop n))) h)
    (hm : m.heap = h ∪ hF) : Zig.arr p vs h := by
  obtain ⟨hpre, htail, hd, rfl, hpre', htail'⟩ := hp
  have hln : ((vs.drop k).take n).length = n := by simp; omega
  have hlk : (vs.take k).length = k := by simp; omega
  have htailback : m.heap = htail ∪ (hpre ∪ hF) := by
    rw [hm, Heap.union_comm hd, Heap.union_assoc]
  have hj := arr_append_of_heap hn (by rw [hln]; exact htail') htailback
  rw [List.take_append_drop] at hj
  have hw := arr_append_of_heap (xs := vs.take k) (ys := vs.drop k) hn
    (by rw [hlk]; exact ⟨hpre, htail, hd, rfl, hpre', hj⟩) hm
  rwa [List.take_append_drop] at hw

/-- Load of the `n` items from item `k` on, by its byte offset; the array stays whole. -/
theorem FTotalTriple.arr_loadVec_nat {n k : Nat} (hn : 0 < Enc.size T) (h0 : 0 < n)
    (hs : Enc.align T ∣ Enc.size T) (h : k + n ≤ vs.length) :
    FTotalTriple (up (Zig.arr p vs))
      (Zig.load (Vector T n) (Enc.align T) (p.add ((Enc.size T : Int) * (k : Int))))
      (fun v => ⟪v = itemsAt vs k n h⟫ ⋆ up (Zig.arr p vs)) := by
  have hl : ((vs.drop k).take n).length = n := by simp; omega
  let mid := up (pts (p.add (Enc.size T * k)) (Enc.align T) (itemsAt vs k n h))
  let rest := up (Zig.arr p (vs.take k)) ⋆
    up (Zig.arr ((p.add (Enc.size T * k)).add (Enc.size T * n)) ((vs.drop k).drop n))
  have hsplit : EUpd (up (Zig.arr p vs)) (mid ⋆ rest) :=
    EUpd.trans (EUpd.arr_split (k := k) (by omega) hs) <| EUpd.of_imp fun _ hr =>
      sep_assoc (sep_mono_left (fun _ h => sep_comm h) (sep_assoc' (sep_mono_right (fun _ h' =>
        sep_mono_left (fun _ h'' => ⟨(arr_pts_vector hl).mp h''.1, h''.2⟩)
          (up_sep ⟨Zig.arr_split h'.1 (k := n) (by simp; omega) hs, h'.2⟩)) hr)))
  have hjoin : EUpd (mid ⋆ rest) (up (Zig.arr p vs)) :=
    EUpd.trans (EUpd.of_imp fun _ hr => sep_up (sep_mono_right (fun _ h => sep_up h)
      (sep_assoc (sep_mono_left (fun _ h => sep_comm h) (sep_assoc' (sep_mono_left
        (fun _ h' => ⟨(arr_pts_vector hl).mpr h'.1, h'.2⟩) hr))))))
      (EUpd.up_of_heap (SizeFree.sep (SizeFree.arr _ _) (SizeFree.sep (SizeFree.arr _ _)
        (SizeFree.arr _ _))) fun _ _ _ hm hp => arr_rejoin hn h hp hm)
  exact FTotalTriple.eupd hsplit <|
    FTotalTriple.eupd_post (FTotalTriple.frame (FTotalTriple.load (T := Vector T n)
      (by show 0 < n * Enc.size T; exact Nat.mul_pos h0 hn)))
      fun _ m r rF hh hq hs' => by
        obtain ⟨hv, hq⟩ := sep_lift.mp (sep_assoc hq)
        obtain ⟨r', hh', hp'⟩ := hjoin m r rF hh hq hs'
        exact ⟨r', hh', sep_lift.mpr ⟨hv, hp'⟩⟩

/-- **Load** of `n` items through a pointer `q` at an item of the array, however `q` was computed
(`arr_loadAt`). -/
@[fsym] theorem FTotalTriple.arr_loadVecAt {n : Nat} {q : Ptr} (hn : 0 < Enc.size T) (h0 : 0 < n)
    (hs : Enc.align T ∣ Enc.size T) (hqb : q.block = p.block) (hpq : p.off ≤ q.off)
    (hd : (q.off - p.off).toNat % Enc.size T = 0)
    (h : (q.off - p.off).toNat / Enc.size T + n ≤ vs.length) :
    FTotalTriple (up (Zig.arr p vs)) (Zig.load (Vector T n) (Enc.align T) q)
      (fun v => ⟪v = itemsAt vs ((q.off - p.off).toNat / Enc.size T) n h⟫ ⋆ up (Zig.arr p vs)) := by
  have e := Ptr.eq_add_items hqb hpq hd
  generalize (q.off - p.off).toNat / Enc.size T = k at h e ⊢
  subst e
  exact FTotalTriple.arr_loadVec_nat hn h0 hs h

/-- `arr_loadVecAt` through the array's own pointer (`p.*` of a `*[n]T`): the first `n` items. -/
@[fsym] theorem FTotalTriple.arr_loadVec {n : Nat} (hn : 0 < Enc.size T) (h0 : 0 < n)
    (hs : Enc.align T ∣ Enc.size T) (h : 0 + n ≤ vs.length) :
    FTotalTriple (up (Zig.arr p vs)) (Zig.load (Vector T n) (Enc.align T) p)
      (fun v => ⟪v = itemsAt vs 0 n h⟫ ⋆ up (Zig.arr p vs)) := by
  simpa [Ptr.add_zero] using FTotalTriple.arr_loadVec_nat (p := p) (vs := vs) (k := 0) hn h0 hs h

end Zig
