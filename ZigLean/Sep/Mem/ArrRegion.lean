import ZigLean.Sep.Alloc.Region
import ZigLean.Sep.Mem.Arr
import ZigLean.Sep.Mem.Items

/-!
# Arrays and regions (`docs/sep-full-state.md`)

An array `arr p vs` hides the block, the address and the bytes of its items; a region names them. The rules
here go from one to the other, for any item type: a region filled with items is an array (`EUpd.region_arr`, a
`@memset`, a `@memcpy` from an array), and an array is a region with its items (`arr_region`), which the overlap
check of `@memcpy` needs, since it compares addresses (`FTotalTriple.ptrLe_arr`). `FTotalTriple.arr_slice` lifts a
triple about a slice to the whole array.
-/

namespace Zig

open FAssn

variable {T : Type} [Enc T] {p : Ptr} {A S a : Nat} {K : BlockKind}

/-- Bytes whose items are `vs`, aligned for them, are the array `vs`. -/
theorem EUpd.region_arr {bs : Array Byte} {vs : List T} (hs : bs.size = Enc.size T * vs.length)
    (hv : ∀ i (hi : i < vs.length), Enc.decode (itemBytes T bs i) = pure vs[i]) (ha : Enc.align T ∣ a) :
    EUpd (up (regionIn p A S K a bs)) (up (arr p vs)) :=
  EUpd.of_imp fun _ hr => ⟨⟨A, S, K, bs, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero hr.1.1)),
    hs, hv, hr.1.2.2, hr.1.2.1⟩, hr.2⟩

/-- **`@memset`** of a whole region to `v`: the region is the array of `n` copies. -/
theorem FTotalTriple.memsetRegionArr [LawfulEnc T] {bs : Array Byte} {n : BitVec 64} {v : T} {al : Nat}
    (hpos : 0 < Enc.size T) (hn : n.toNat * Enc.size T = bs.size) (hal : al ∣ a) (ha : Enc.align T ∣ a) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.memset al p n (some v))
      (fun _ => up (arr p (List.replicate n.toNat v))) := by
  have hz : (memsetBytes n.toNat (some v)).size = n.toNat * Enc.size T := by simp [memsetBytes, LawfulEnc.size_encode]
  refine (memsetRegion (v := some v) hn hal).eupd_post fun _ => EUpd.region_arr ?_ (fun i hi => ?_) ha
  · rw [hz, List.length_replicate, Nat.mul_comm]
  · rw [List.length_replicate] at hi
    have hm : Enc.size T * i + Enc.size T ≤ n.toNat * Enc.size T := by
      rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi
    rw [List.getElem_replicate, itemBytes, extract_memsetBytes_item hpos (Nat.mul_mod_right ..) rfl hm]
    exact LawfulEnc.decode_encode v

/-- **A triple about a slice of an array is one about the array**: `c` keeps the items from `k` on, `n` of them. -/
theorem FTotalTriple.arr_slice {α : Type} {c : MemM α} {P : FAssn} {Q : α → FAssn} {p : Ptr} {vs : List T} {k n : Nat}
    (hpos : 0 < Enc.size T) (hal : Enc.align T ∣ Enc.size T) (h : k + n ≤ vs.length)
    (t : FTotalTriple (P ⋆ up (arr (p.add (Enc.size T * k)) ((vs.drop k).take n))) c
      (fun r => Q r ⋆ up (arr (p.add (Enc.size T * k)) ((vs.drop k).take n)))) :
    FTotalTriple (P ⋆ up (arr p vs)) c (fun r => Q r ⋆ up (arr p vs)) := by
  have hk : k ≤ vs.length := by omega
  have hn : n ≤ (vs.drop k).length := by rw [List.length_drop]; omega
  let q := p.add (Enc.size T * k)
  have s1 := EUpd.arr_split (p := p) (vs := vs) hk hal
  have s2 := EUpd.arr_split (p := q) (vs := vs.drop k) hn hal
  have j2 := EUpd.arr_join (p := q) (xs := (vs.drop k).take n) (ys := (vs.drop k).drop n) hpos
  rw [List.length_take, Nat.min_eq_left hn, List.take_append_drop] at j2
  have j1 := EUpd.arr_join (p := p) (xs := vs.take k) (ys := vs.drop k) hpos
  rw [List.length_take, Nat.min_eq_left hk, List.take_append_drop] at j1
  let X := up (arr (q.add (Enc.size T * n)) ((vs.drop k).drop n))
  let Y := up (arr p (vs.take k))
  refine ((t.frame (R := X ⋆ Y)).eupd ?_).eupd_post fun _ => ?_
  · refine (EUpd.frameL (s1.trans (EUpd.frameL s2))).trans (EUpd.of_imp fun _ h => ?_)
    exact sep_assoc' (sep_mono_right (fun _ h => sep_assoc (sep_comm h)) h)
  · refine (EUpd.of_imp fun _ h => ?_).trans (EUpd.frameL ((EUpd.frameL j2).trans j1))
    exact sep_mono_right (fun _ h => sep_comm (sep_assoc' h)) (sep_assoc h)

/-- The bytes `bs` are those of the items `vs`. A structure: `fsym` keeps the fact folded. -/
structure ItemsOf (bs : Array Byte) (vs : List T) : Prop where
  size : bs.size = Enc.size T * vs.length
  item : ∀ i (hi : i < vs.length), Enc.decode (itemBytes T bs i) = pure vs[i]

/-- An array as a region whose block, address and size are named (`arr` hides them). -/
theorem arr_region {p : Ptr} {vs : List T} {r : Res} (h : up (arr p vs) r) :
    ∃ A S K bs, ItemsOf bs vs ∧ up (regionIn p A S K (Enc.align T) bs) r := by
  obtain ⟨⟨A, S, K, bs, hA, hs, hv, hb, hK⟩, hr⟩ := h
  exact ⟨A, S, K, bs, ⟨hs, hv⟩, ⟨hA, hK, hb⟩, hr⟩

/-- The region of an array is the array again. -/
theorem EUpd.region_items {bs : Array Byte} {vs : List T}
    (h : ItemsOf bs vs) (ha : Enc.align T ∣ a) : EUpd (up (regionIn p A S K a bs)) (up (arr p vs)) :=
  .region_arr h.size h.item ha

/-- **A pointer into an array compared with one into a region** (the overlap check of `@memcpy`): the comparison
of their addresses. The array's address has a name from here on, so the array stays a region with its items. -/
@[fsym] theorem FTotalTriple.ptrLe_arr {p q d d' : Ptr} {vs : List T} {A S a : Nat} {K : BlockKind} {bd : Array Byte}
    (hpos : 0 < bd.size) (hv : 0 < vs.length) (hn : 0 < Enc.size T) (hq : q.block = p.block) (hd : d'.block = d.block) :
    FTotalTriple (up (arr p vs) ⋆ up (regionIn d A S K a bd)) (Zig.ptrLe q d')
      (fun r => FAssn.ex fun A' : Nat => FAssn.ex fun S' : Nat => FAssn.ex fun K' : BlockKind =>
        FAssn.ex fun bs : Array Byte => ⟪r = decide ((A' : Int) + q.off ≤ (A : Int) + d'.off) ∧ ItemsOf bs vs⟫ ⋆
          up (regionIn p A' S' K' (Enc.align T) bs) ⋆ up (regionIn d A S K a bd)) := by
  refine .of_cases fun r h => ?_
  obtain ⟨r₁, r₂, hdj, rfl, h1, h2⟩ := h
  obtain ⟨A', S', K', bs, hi, h1⟩ := arr_region h1
  obtain ⟨b, hb, -⟩ := h1.1.2.2
  obtain ⟨b', hb', -⟩ := h2.1.2.2
  have hbs : 0 < bs.size := by rw [hi.size]; exact Nat.mul_pos hn hv
  refine ⟨_, _, FTotalTriple.ptrLe_of (hq.trans hb) (hd.trans hb')
    ((Auto.AddrOf.region (S := S') (K := K') (a := Enc.align T) hb hbs).sepL)
    (fun m r rF hh hp => (Auto.AddrOf.region (S := S) (K := K) (a := a) hb' hpos).sepL m r rF hh (sep_comm hp)),
    ⟨r₁, r₂, hdj, rfl, h1, h2⟩, fun v r' h => ?_⟩
  obtain ⟨hv, h⟩ := sep_lift.mp h
  exact ⟨A', S', K', bs, sep_lift.mpr ⟨⟨hv, hi⟩, h⟩⟩

/-- **`@memcpy`** of `n` items from the item that `q` points to, out of a region with the items `vs` onto a separate
region of their size: the target is the array of these items. -/
@[fsym] theorem FTotalTriple.memcpyItemsRegion {d p q : Ptr} {A S a A' S' a' : Nat} {K K' : BlockKind}
    {bd bs : Array Byte} {vs : List T} {n m : BitVec 64} {sz da sa : Nat} (hi : ItemsOf bs vs)
    (hqb : q.block = p.block) (h0 : p.off ≤ q.off)
    (hd : (q.off - p.off).toNat % Enc.size T = 0) (hm : n.toNat = m.toNat) (hsz : sz = Enc.size T)
    (hnd : n.toNat * sz = bd.size) (hns : (q.off - p.off).toNat / Enc.size T + n.toNat ≤ vs.length)
    (hda : da ∣ a) (ha : Enc.align T ∣ a) (hsa : sa ∣ a') (hsz' : sa ∣ Enc.size T) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn p A' S' K' a' bs)) (Zig.memcpy sz da sa d q n m)
      (fun _ => up (arr d ((vs.drop ((q.off - p.off).toNat / Enc.size T)).take n.toNat)) ⋆
        up (regionIn p A' S' K' a' bs)) := by
  have e := Ptr.eq_add_items hqb h0 hd
  generalize (q.off - p.off).toNat / Enc.size T = k at hns e ⊢
  subst e hsz
  have hle : Enc.size T * k + n.toNat * Enc.size T ≤ bs.size := by
    rw [hi.size, Nat.mul_comm n.toNat, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hns
  have hx : (bs.extract (Enc.size T * k) bs.size).size = bs.size - Enc.size T * k := by simp
  have hy : ((bs.extract (Enc.size T * k) bs.size).extract 0 (n.toNat * Enc.size T)).size = n.toNat * Enc.size T := by
    simp; omega
  -- the source from item `k` on
  have cut : ∀ r, up (regionIn p A' S' K' a' bs) r →
      (up (regionIn p A' S' K' a' (bs.extract 0 (Enc.size T * k))) ⋆
        up (regionIn (p.add ((Enc.size T : Int) * (k : Int))) A' S' K' sa (bs.extract (Enc.size T * k) bs.size))) r :=
    fun r h => up_sep ⟨by
      have h0 := Region.bytesAt_pos_off h.1.2.2
      have := Region.regionIn_split h.1 (k := Enc.size T * k) (a' := sa) (by omega)
        (Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans hsa (Nat.dvd_of_mod_eq_zero h.1.1))
          (Nat.dvd_mul_right_of_dvd hsz' k)))
      rwa [Int.natCast_mul] at this, h.2⟩
  have paste : ∀ r, (up (regionIn p A' S' K' a' (bs.extract 0 (Enc.size T * k))) ⋆
        up (regionIn (p.add ((Enc.size T : Int) * (k : Int))) A' S' K' sa (bs.extract (Enc.size T * k) bs.size))) r →
      up (regionIn p A' S' K' a' bs) r := fun r h => by
    have h := sep_up h
    have e0 : (bs.extract 0 (Enc.size T * k)).size = Enc.size T * k := by simp; omega
    have j := Region.regionIn_join (p := p) (A := A') (S := S') (K := K') (a := a') (a' := sa)
      (bs := bs.extract 0 (Enc.size T * k)) (bs' := bs.extract (Enc.size T * k) bs.size) (h := r.heap.erase)
      (by rw [e0, Int.natCast_mul]; exact h.1)
    rw [Array.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega), Array.extract_size] at j
    exact ⟨j, h.2⟩
  refine .of_cases fun r hp => ?_
  obtain ⟨r₁, r₂, hdj, rfl, h1, h2⟩ := hp
  obtain ⟨r₃, r₄, hdj', rfl, h3, h4⟩ := cut _ h2
  have t := memcpyRegions (d := d) (A := A) (S := S) (K := K) (a := a) (bd := bd) (s := p.add ((Enc.size T : Int) * (k : Int))) (A' := A') (S' := S')
    (K' := K') (a' := sa) (bsrc := bs.extract (Enc.size T * k) bs.size) hm (Nat.le_of_eq hnd) (by rw [hx]; omega) hda
    (Nat.dvd_refl sa)
  rw [writeBytes_all (hy.trans hnd)] at t
  have u : EUpd (up (regionIn d A S K a ((bs.extract (Enc.size T * k) bs.size).extract 0 (n.toNat * Enc.size T))))
      (up (arr d ((vs.drop k).take n.toNat))) := by
    refine .region_arr ?_ (fun i h => ?_) ha
    · rw [hy, List.length_take, List.length_drop, Nat.min_eq_left (by omega), Nat.mul_comm]
    · rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at h
      have h' : Enc.size T * i + Enc.size T ≤ n.toNat * Enc.size T := by
        rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ h
      have g := hi.item (k + i) (by omega)
      rw [itemBytes, Nat.mul_add] at g
      rw [List.getElem_take, List.getElem_drop, itemBytes, Array.extract_extract, Array.extract_extract, ← g]
      congr 2 <;> omega
  refine ⟨_, _, ((t.eupd_post fun _ => EUpd.frame u).frame (R := up (regionIn p A' S' K' a' (bs.extract 0 (Enc.size T * k))))),
    ?_, fun _ r' h => ?_⟩
  · exact sep_assoc' (sep_mono_right (fun _ h => sep_comm (cut _ h)) ⟨r₁, _, hdj, rfl, h1, h2⟩)
  · exact sep_mono_right (fun _ h => paste _ (sep_comm h)) (sep_assoc h)

end Zig
