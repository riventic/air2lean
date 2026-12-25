import ZigLean.Sep.Alloc.Region
import ZigLean.Sep.Mem.Arr
import ZigLean.Sep.Mem.Items

/-!
# Arrays and partly written regions (`docs/sep-full-state.md`)

An array `arr p vs` hides its block, its address and its bytes behind its items; a region names them. The rules here
go from one to the other, for any item type: a region whose bytes are items is the array (`EUpd.region_arr`), and an
array is a region (`arr_region`). `FTotalTriple.arr_slice` lifts a triple about a slice to the whole array.

A buffer that a program fills step by step is one region whose first items are known (`Filled`): `@memcpy` and
`@memset` at the end of the written part extend it (`FTotalTriple.memcpyFill`, `FTotalTriple.memsetFill`), and so does
a store (`Filled.push`).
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

/-- **A region has its block's known address**, whatever address names it. -/
theorem EUpd.known_region {p : Ptr} {A' : Nat} {b : BlockId} {bs : Array Byte} (hp : p.block = some b) (hpos : 0 < bs.size) :
    EUpd (known b A ⋆ up (regionIn p A' S K a bs)) (known b A ⋆ up (regionIn p A S K a bs)) := by
  intro m r rF hh h _
  obtain ⟨blk, h1, e1⟩ := AddrOf.known.sepL m r rF hh h
  obtain ⟨blk', h2, e2⟩ := (Auto.AddrOf.region (S := S) (K := K) (a := a) hp hpos).sepL m r rF hh (sep_comm h)
  obtain rfl : blk = blk' := Option.some.inj (h1.symm.trans h2)
  obtain rfl : A = A' := e1.symm.trans e2
  exact ⟨r, hh, h⟩

/-- **An array in a block of known address lies apart from a region**: the facts that decide a comparison of their
addresses (the overlap check of `@memcpy`), also for an array of no items, which owns no bytes. -/
theorem EUpd.arr_apart {q : Ptr} {A' : Nat} {b : BlockId} {bd : Array Byte} {vs : List T} (hp : p.block = some b) (hpos : 0 < bd.size) :
    EUpd (known b A ⋆ up (arr p vs) ⋆ up (regionIn q A' S K a bd))
      (⟪Enc.size T * vs.length = 0 ∨ (A : Int) + p.off + (Enc.size T * vs.length : Nat) ≤ (A' : Int) + q.off ∨
          (A' : Int) + q.off + bd.size ≤ (A : Int) + p.off⟫ ⋆
        known b A ⋆ up (arr p vs) ⋆ up (regionIn q A' S K a bd)) := by
  intro m r rF hh h hs
  have apart : Enc.size T * vs.length = 0 ∨ (A : Int) + p.off + (Enc.size T * vs.length : Nat) ≤ (A' : Int) + q.off ∨
      (A' : Int) + q.off + bd.size ≤ (A : Int) + p.off := by
    by_cases h0 : Enc.size T * vs.length = 0
    · exact .inl h0
    obtain ⟨blk, h1, e1⟩ := AddrOf.known.sepL m r rF hh h
    have h' := sep_mono_right (fun _ h => sep_mono_left (fun _ h => arr_region h) h) h
    obtain ⟨r₁, r₂, hd, rfl, hk, r₃, r₄, hd', rfl, ⟨A₁, S₁, K₁, bs, hi, h3⟩, h4⟩ := h'
    have hz : 0 < bs.size := by rw [hi.size]; omega
    have h2 := sep_comm (Q := up _ ⋆ up _) ⟨r₁, _, hd, rfl, hk, r₃, r₄, hd', rfl, h3, h4⟩
    obtain ⟨blk', h5, e2⟩ := (Auto.AddrOf.region hp hz).sepL.sepL m _ rF hh h2
    obtain rfl : blk = blk' := Option.some.inj (h1.symm.trans h5)
    obtain rfl : A = A₁ := e1.symm.trans e2
    have := MemFacts.regions_apart.sepL m _ rF hh h2 hs
    rw [hi.size] at this
    omega
  exact ⟨r, hh, sep_lift.mpr ⟨apart, h⟩⟩

/-- A pointer given by its block and its offset from `d`. -/
theorem Ptr.eq_add {d q : Ptr} {n : Int} (hb : q.block = d.block) (ho : q.off = d.off + n) : q = d.add n := by
  cases q; cases d; cases hb; cases ho; rfl

/-- The first items of the bytes `bs` are `xs`; what follows may be undefined. A structure: `fsym` keeps it folded. -/
structure Filled (bs : Array Byte) (xs : List T) : Prop where
  item : ∀ i (hi : i < xs.length), Enc.decode (itemBytes T bs i) = pure xs[i]

theorem Filled.nil {bs : Array Byte} : Filled bs ([] : List T) := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Bytes with the items `ys` after those that hold `xs`. -/
theorem Filled.append {bs bt : Array Byte} {xs ys : List T} (h : Filled bs xs) (h' : Filled bt ys)
    (hl : Enc.size T * xs.length ≤ bs.size) :
    Filled (bs.extract 0 (Enc.size T * xs.length) ++ bt) (xs ++ ys) := by
  have e0 : (bs.extract 0 (Enc.size T * xs.length)).size = Enc.size T * xs.length := by simp; omega
  refine ⟨fun i hi => ?_⟩
  by_cases hx : i < xs.length
  · have hm : Enc.size T * i + Enc.size T ≤ Enc.size T * xs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
    rw [List.getElem_append_left hx, ← h.item i hx, itemBytes, itemBytes, Array.extract_append, e0,
      Nat.sub_eq_zero_of_le hm, Nat.sub_eq_zero_of_le (by omega), Array.extract_extract, Nat.zero_add, Nat.zero_add,
      Nat.min_eq_left hm]
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
    have hj : j < ys.length := by rw [List.length_append] at hi; omega
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [← h'.item j hj, itemBytes, itemBytes, Nat.mul_add, Array.extract_append, e0]
    rw [Array.extract_eq_empty_of_le (by rw [e0]; omega), Array.empty_append]
    congr 2 <;> omega

/-- **A triple about the end of a region is one about the region**: `c` leaves other bytes `bt` of the same size there. -/
theorem FTotalTriple.region_tail {α : Type} {c : MemM α} {P : FAssn} {Q : α → FAssn} {bs : Array Byte} {k : Nat}
    {φ : Array Byte → Prop} (hk : k ≤ bs.size)
    (t : FTotalTriple (P ⋆ up (regionIn (p.add k) A S K 1 (bs.extract k bs.size))) c
      (fun r => Q r ⋆ FAssn.ex fun bt : Array Byte => ⟪φ bt⟫ ⋆ up (regionIn (p.add k) A S K 1 bt))) :
    FTotalTriple (P ⋆ up (regionIn p A S K a bs)) c
      (fun r => Q r ⋆ FAssn.ex fun bt : Array Byte => ⟪φ bt⟫ ⋆ up (regionIn p A S K a (bs.extract 0 k ++ bt))) := by
  refine ((t.frame (R := up (regionIn p A S K a (bs.extract 0 k)))).pre fun _ h => ?_).post fun _ _ h => ?_
  · exact sep_assoc' (sep_mono_right (fun _ h => sep_comm (up_sep ⟨Region.regionIn_split h.1 hk (Nat.mod_one _), h.2⟩)) h)
  · refine sep_mono_right (fun r h => ?_) (sep_assoc h)
    obtain ⟨r₁, r₂, hd, rfl, ⟨bt, h1⟩, h2⟩ := h
    obtain ⟨hφ, h1⟩ := sep_lift.mp h1
    have j := sep_up (sep_comm ⟨r₁, r₂, hd, rfl, h1, h2⟩)
    refine ⟨bt, sep_lift.mpr ⟨hφ, Region.regionIn_join (a' := 1) ?_, j.2⟩⟩
    have e0 : (bs.extract 0 k).size = k := by simp; omega
    rw [e0]; exact j.1

/-- A store of the next item. -/
@[fsym] theorem Filled.push [LawfulEnc T] {bs : Array Byte} {xs ys : List T} {v : T} {o : Nat} (h : Filled bs xs)
    (ho : o = Enc.size T * xs.length) (hfit : o + Enc.size T ≤ bs.size) (hy : ys = xs ++ [v]) :
    Filled (writeBytes bs o (Enc.encode v)) ys := by
  subst ho hy
  refine ⟨fun i hi => ?_⟩
  by_cases hx : i < xs.length
  · have hm : Enc.size T * i + Enc.size T ≤ Enc.size T * xs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
    have hs := LawfulEnc.size_encode v
    rw [List.getElem_append_left hx, ← h.item i hx]
    exact congrArg _ (itemBytes_write_other (cs := Enc.encode v) (by omega) (by omega) (by omega))
  · have e : i = xs.length := by rw [List.length_append, List.length_singleton] at hi; omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using decode_itemBytes_write (v := v) rfl hfit

/-- A store over an item that is written already. -/
theorem Filled.over [LawfulEnc T] {bs : Array Byte} {xs ys : List T} {u v : T} {o : Nat} (h : Filled bs (xs ++ u :: ys))
    (ho : o = Enc.size T * xs.length) (hfit : o + Enc.size T * (ys.length + 1) ≤ bs.size) :
    Filled (writeBytes bs o (Enc.encode v)) (xs ++ v :: ys) := by
  subst ho
  have hs := LawfulEnc.size_encode v
  rw [Nat.mul_succ] at hfit
  refine ⟨fun i hi => ?_⟩
  simp only [List.length_append, List.length_cons] at hi
  by_cases hx : i = xs.length
  · subst hx
    simpa using decode_itemBytes_write (v := v) rfl (by omega)
  · have hm : Enc.size T * i + Enc.size T ≤ Enc.size T * xs.length ∨
        Enc.size T * xs.length + Enc.size T ≤ Enc.size T * i := by
      rcases Nat.lt_or_gt_of_ne hx with h | h
      · exact .inl (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
      · exact .inr (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
    have he : Enc.size T * i + Enc.size T ≤ Enc.size T * xs.length + (Enc.size T * ys.length + Enc.size T) := by
      rw [← Nat.mul_succ, ← Nat.mul_succ, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have g := h.item i (by simp only [List.length_append, List.length_cons]; exact hi)
    rw [itemBytes_write_other (by omega) (by omega) (by omega), g]
    congr 1
    rcases Nat.lt_or_gt_of_ne hx with h | h
    · rw [List.getElem_append_left h, List.getElem_append_left h]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      obtain ⟨j, hj⟩ : ∃ j, i - xs.length = j + 1 := ⟨i - xs.length - 1, by omega⟩
      simp only [hj, List.getElem_cons_succ]

/-- A store of a vector of items after the written ones. -/
theorem Filled.pushAll [LawfulEnc T] {bs : Array Byte} {xs : List T} {n : Nat} {u : Vector T n} {o : Nat} (h : Filled bs xs)
    (ho : o = Enc.size T * xs.length) (hfit : o + n * Enc.size T ≤ bs.size) :
    Filled (writeBytes bs o (Enc.encode u)) (xs ++ u.toList) := by
  subst ho
  have hs : (Enc.encode u).size = n * Enc.size T := vector_size_encode_of u fun x _ => LawfulEnc.size_encode x
  refine ⟨fun i hi => ?_⟩
  rw [List.length_append, Vector.length_toList] at hi
  by_cases hx : i < xs.length
  · have hm : Enc.size T * i + Enc.size T ≤ Enc.size T * xs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
    rw [List.getElem_append_left hx, ← h.item i hx, itemBytes_write_other (by omega) (by omega) (by omega)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
    have hj : j < n := by omega
    have hm : j * Enc.size T + Enc.size T ≤ n * Enc.size T := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have e := extract_writeBytes bs (Enc.size T * xs.length) (Enc.encode u) (by omega)
    have c := flatten_chunk (s := Enc.size T) (u.toArray.map Enc.encode) j
      (by intro a ha; obtain ⟨x, -, rfl⟩ := Array.mem_map.mp ha; exact LawfulEnc.size_encode x) (by simpa using hj)
    have c' : (Enc.encode u).extract (j * Enc.size T) ((j + 1) * Enc.size T) = Enc.encode u[j] := c.trans (by simp)
    rw [← e, Array.extract_extract, Nat.succ_mul, Nat.min_eq_left (by omega)] at c'
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, Vector.getElem_toList]
    rw [itemBytes, Nat.mul_add, Nat.mul_comm (Enc.size T) j, Nat.add_assoc, c']
    exact LawfulEnc.decode_encode _

/-- **`@memcpy`** of the first `n` items of an array to the start of a region: they are its first items. -/
theorem FTotalTriple.memcpyFill0 {d s : Ptr} {bd : Array Byte} {vs : List T} {n m : BitVec 64} {sz da : Nat}
    (hm : n.toNat = m.toNat) (hsz : sz = Enc.size T) (hnd : n.toNat * sz ≤ bd.size) (hns : n.toNat ≤ vs.length)
    (hda : da ∣ a) :
    FTotalTriple (up (arr s vs) ⋆ up (regionIn d A S K a bd)) (Zig.memcpy sz da (Enc.align T) d s n m)
      (fun _ => up (arr s vs) ⋆ FAssn.ex fun bt : Array Byte =>
        ⟪bt.size = bd.size ∧ Filled bt (vs.take n.toNat)⟫ ⋆ up (regionIn d A S K a bt)) := by
  subst hsz
  refine .of_cases fun r hp => ?_
  obtain ⟨r₁, r₂, hd, rfl, ⟨⟨A', S', K', bs, hA, hs, hv, hb, hK⟩, hr⟩, h1⟩ := hp
  have hle : n.toNat * Enc.size T ≤ bs.size := by rw [hs, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hns
  have hx : (bs.extract 0 (n.toNat * Enc.size T)).size = n.toNat * Enc.size T := by simp; omega
  refine ⟨_, _, memcpyBytes (d := d) (s := s) (A := A) (S := S) (K := K) (a := a) (A' := A') (S' := S') (K' := K')
    (bd := bd) (bsrc := bs) hm hnd hle hda hA, sep_comm ⟨r₁, r₂, hd, rfl, ⟨hb, hr⟩, h1⟩, fun _ _ h => ?_⟩
  obtain ⟨q₁, q₂, hdq, rfl, g1, g2, g3⟩ := sep_comm h
  refine ⟨q₁, q₂, hdq, rfl, ⟨⟨A', S', K', bs, hA, hs, hv, g1.1, hK⟩, g1.2⟩, _, sep_lift.mpr ⟨⟨?_, ⟨fun i hi => ?_⟩⟩, g2, g3⟩⟩
  · exact writeBytes_size _ _ _ (by omega)
  · rw [List.length_take, Nat.min_eq_left hns] at hi
    have hm : Enc.size T * i + Enc.size T ≤ n.toNat * Enc.size T := by
      rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi
    have e := congrArg (fun x : Array Byte => x.extract (Enc.size T * i) (Enc.size T * i + Enc.size T))
      (extract_writeBytes bd 0 (bs.extract 0 (n.toNat * Enc.size T)) (by omega))
    simp only [hx, Nat.zero_add, Array.extract_extract, Nat.min_eq_left hm] at e
    rw [List.getElem_take, itemBytes, e]
    exact hv i (Nat.lt_of_lt_of_le hi hns)

/-- **`@memcpy`** of `n` items of an array, from the item that `q` points to, to the end of the written part of a
region (`buf[len..][0..n].* = src[k..][0..n].*`): they follow the items `xs`. -/
theorem FTotalTriple.memcpyFill {d d' s q : Ptr} {bd : Array Byte} {xs vs : List T} {n m : BitVec 64} {sz da sa : Nat}
    (hf : Filled bd xs) (hpos : 0 < Enc.size T) (hal : Enc.align T ∣ Enc.size T)
    (hdb : d'.block = d.block) (hdo : d'.off = d.off + ((Enc.size T * xs.length : Nat) : Int))
    (hqb : q.block = s.block) (h0 : s.off ≤ q.off)
    (hd : (q.off - s.off).toNat % Enc.size T = 0) (hm : n.toNat = m.toNat) (hsz : sz = Enc.size T)
    (hnd : Enc.size T * xs.length + n.toNat * sz ≤ bd.size)
    (hns : (q.off - s.off).toNat / Enc.size T + n.toNat ≤ vs.length) (hda : da = 1)
    (hsa : sa = Enc.align T) :
    FTotalTriple (up (arr s vs) ⋆ up (regionIn d A S K a bd)) (Zig.memcpy sz da sa d' q n m)
      (fun _ => up (arr s vs) ⋆ FAssn.ex fun bt : Array Byte =>
        ⟪bt.size = bd.size ∧ Filled bt (xs ++ (vs.drop ((q.off - s.off).toNat / Enc.size T)).take n.toNat) ∧
          (xs ++ (vs.drop ((q.off - s.off).toNat / Enc.size T)).take n.toNat).length = xs.length + n.toNat⟫ ⋆
          up (regionIn d A S K a bt)) := by
  have e := Ptr.eq_add_items hqb h0 hd
  generalize (q.off - s.off).toNat / Enc.size T = k at hns e ⊢
  obtain rfl : d' = d.add ((Enc.size T * xs.length : Nat) : Int) :=
    Ptr.eq_add hdb hdo
  subst e hda hsa
  have hx : (bd.extract (Enc.size T * xs.length) bd.size).size = bd.size - Enc.size T * xs.length := by simp
  have t := memcpyFill0 (A := A) (S := S) (K := K) (a := 1) (d := d.add ((Enc.size T * xs.length : Nat) : Int))
    (bd := bd.extract (Enc.size T * xs.length) bd.size) (s := s.add ((Enc.size T : Int) * (k : Int)))
    (vs := (vs.drop k).take n.toNat) (n := n) (m := m) hm hsz (by rw [hx]; omega)
    (by rw [List.length_take, List.length_drop]; omega) (Nat.dvd_refl 1)
  have u := (FTotalTriple.arr_slice hpos hal hns ((t.pre fun _ h => sep_comm h).post fun _ _ h => sep_comm h))
  have w := FTotalTriple.region_tail (a := a) (by omega) ((u.pre fun _ h => sep_comm h).post fun _ _ h => sep_comm h)
  refine w.post fun _ _ h => sep_mono_right (fun r h => ?_) h
  obtain ⟨bt, h⟩ := h
  obtain ⟨⟨hz, hb⟩, h⟩ := sep_lift.mp h
  rw [List.take_take, Nat.min_self] at hb
  refine ⟨_, sep_lift.mpr ⟨⟨?_, hf.append hb (by omega), ?_⟩, h⟩⟩
  · rw [Array.size_append, hz, hx, Array.size_extract]; omega
  · rw [List.length_append, List.length_take, List.length_drop]; omega

/-- **`@memset`** of the rest of a region after its written part: copies of `v` follow the items `xs`. -/
theorem FTotalTriple.memsetFill [LawfulEnc T] {d d' : Ptr} {bd : Array Byte} {xs : List T} {n : BitVec 64} {v : T} {al : Nat}
    (hf : Filled bd xs) (hpos : 0 < Enc.size T) (hdb : d'.block = d.block)
    (hdo : d'.off = d.off + ((Enc.size T * xs.length : Nat) : Int))
    (hn : Enc.size T * xs.length + n.toNat * Enc.size T = bd.size) (hal : al = 1) :
    FTotalTriple (up (regionIn d A S K a bd)) (Zig.memset al d' n (some v))
      (fun _ => FAssn.ex fun bt : Array Byte =>
        ⟪bt.size = bd.size ∧ Filled bt (xs ++ List.replicate n.toNat v)⟫ ⋆ up (regionIn d A S K a bt)) := by
  obtain rfl : d' = d.add ((Enc.size T * xs.length : Nat) : Int) :=
    Ptr.eq_add hdb hdo
  subst hal
  have hx : (bd.extract (Enc.size T * xs.length) bd.size).size = bd.size - Enc.size T * xs.length := by simp
  have hz : (memsetBytes n.toNat (some v)).size = n.toNat * Enc.size T := by simp [memsetBytes, LawfulEnc.size_encode]
  have t := memsetRegion (p := d.add ((Enc.size T * xs.length : Nat) : Int)) (A := A) (S := S) (K := K) (a := 1)
    (bs := bd.extract (Enc.size T * xs.length) bd.size) (n := n) (v := some v) (al := 1) (by rw [hx]; omega) (Nat.dvd_refl 1)
  have emp_sep : ∀ {X : FAssn} {r : Res}, (FAssn.emp ⋆ X) r ↔ X r :=
    ⟨fun h => sep_emp.mp (sep_comm h), fun h => sep_comm (sep_emp.mpr h)⟩
  have w := FTotalTriple.region_tail (P := FAssn.emp) (Q := fun _ => FAssn.emp) (a := a) (p := d)
    (φ := fun bt => bt = memsetBytes n.toNat (some v)) (bs := bd) (k := Enc.size T * xs.length) (by omega)
    ((t.pre fun _ h => emp_sep.mp h).post fun _ _ h => emp_sep.mpr ⟨_, sep_lift.mpr ⟨rfl, h⟩⟩)
  refine (w.pre fun _ h => emp_sep.mpr h).post fun _ _ h => ?_
  obtain ⟨bt, h⟩ := emp_sep.mp h
  obtain ⟨rfl, h⟩ := sep_lift.mp h
  refine ⟨_, sep_lift.mpr ⟨⟨by rw [Array.size_append, hz, Array.size_extract]; omega, hf.append ⟨fun i hi => ?_⟩ (by omega)⟩, h⟩⟩
  rw [List.length_replicate] at hi
  have hm : Enc.size T * i + Enc.size T ≤ n.toNat * Enc.size T := by
    rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi
  rw [List.getElem_replicate, itemBytes, extract_memsetBytes_item hpos (Nat.mul_mod_right ..) rfl hm]
  exact LawfulEnc.decode_encode v

end Zig
