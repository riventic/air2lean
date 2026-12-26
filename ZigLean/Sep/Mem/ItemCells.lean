import ZigLean.Sep.Mem.Arr

/-!
# The items of a slice, each in its cell (`docs/sep-full-state.md`)

`itemCells p a xs` owns the items `xs` at `p` one after the other, each aligned to `a`. It is `arr p xs`
where there are items (`EUpd.itemCells_of_arr`, `EUpd.arr_of_itemCells`), and nothing where there is none: a
slice of length 0 may point anywhere, so a statement over every slice uses this form.

An item is loaded through any pointer to it, and the whole stays (`FTotalTriple.itemCells_loadAt`); a thread
that holds the items reads them (`OwnsPtr.itemCells`).
-/

namespace Zig

open FAssn

variable {T : Type} [Enc T] {p q : Ptr} {a k : Nat} {xs : List T}

/-- The items `xs` at `p`, `Enc.size T` bytes each, every one aligned to `a`. -/
@[fsym_atom] def itemCells (p : Ptr) (a : Nat) : List T → FAssn
  | [] => FAssn.emp
  | x :: xs => up (pts p a x) ⋆ itemCells (p.add (Enc.size T)) a xs

/-- Item `k` is the cell at its pointer; the others do not depend on it. -/
theorem itemCells_at : ∀ {xs : List T} {p : Ptr} {k : Nat} (hk : k < xs.length),
    ∃ R, itemCells p a xs = (up (pts (p.add ((Enc.size T : Int) * (k : Int))) a xs[k]) ⋆ R)
  | x :: xs, p, 0, _ => ⟨itemCells (p.add (Enc.size T)) a xs, by simp [itemCells]⟩
  | x :: xs, p, k + 1, hk => by
    obtain ⟨R, h⟩ := itemCells_at (xs := xs) (p := p.add (Enc.size T)) (Nat.lt_of_succ_lt_succ hk)
    refine ⟨up (pts p a x) ⋆ R, ?_⟩
    have hq : (p.add (Enc.size T)).add ((Enc.size T : Int) * (k : Int)) =
        p.add ((Enc.size T : Int) * ((k + 1 : Nat) : Int)) := by
      simp [Ptr.add_add, Int.mul_add, Int.add_comm]
    rw [itemCells, h, hq, List.getElem_cons_succ]
    ac_rfl

/-- **Load** of item `k` by its byte offset; the items stay. -/
theorem FTotalTriple.itemCells_load_nat (hn : 0 < Enc.size T) (hk : k < xs.length) :
    FTotalTriple (itemCells p a xs) (Zig.load T a (p.add ((Enc.size T : Int) * (k : Int))))
      (fun v => ⟪v = xs[k]⟫ ⋆ itemCells p a xs) := by
  obtain ⟨R, h⟩ := itemCells_at (p := p) (a := a) hk
  rw [h]
  exact (FTotalTriple.frame (FTotalTriple.load hn)).post fun _ _ h => sep_assoc h

/-- **Load** through a pointer `q` at an item, however `q` was computed (`FTotalTriple.arr_loadAt`). -/
@[fsym] theorem FTotalTriple.itemCells_loadAt (hn : 0 < Enc.size T) (hqb : q.block = p.block)
    (h0 : p.off ≤ q.off) (hd : (q.off - p.off).toNat % Enc.size T = 0)
    (hi : (q.off - p.off).toNat / Enc.size T < xs.length) :
    FTotalTriple (itemCells p a xs) (Zig.load T a q)
      (fun v => ⟪v = xs[(q.off - p.off).toNat / Enc.size T]⟫ ⋆ itemCells p a xs) := by
  have e := Ptr.eq_add_items hqb h0 hd
  generalize (q.off - p.off).toNat / Enc.size T = k at hi e ⊢
  subst e
  exact FTotalTriple.itemCells_load_nat hn hi

/-- **Load** of the item at an index of any width. -/
@[fsym] theorem FTotalTriple.itemCells_loadOf {w : Nat} {i : BitVec w} (hn : 0 < Enc.size T)
    (hi : i.toNat < xs.length) :
    FTotalTriple (itemCells p a xs) (Zig.load T a (p.elemOf (Enc.size T) i))
      (fun v => ⟪v = xs[i.toNat]⟫ ⋆ itemCells p a xs) :=
  FTotalTriple.itemCells_load_nat hn hi

/-- `itemCells_loadOf` at 64 bits. -/
@[fsym] theorem FTotalTriple.itemCells_load {i : BitVec 64} (hn : 0 < Enc.size T)
    (hi : i.toNat < xs.length) :
    FTotalTriple (itemCells p a xs) (Zig.load T a (p.elem (Enc.size T) i))
      (fun v => ⟪v = xs[i.toNat]⟫ ⋆ itemCells p a xs) :=
  FTotalTriple.itemCells_loadOf hn hi

/-! A loop over the items holds them as `zs ++ x :: ys`, the item `x` at its index after the `zs` it has passed
(`eachItem`, `ZigLean/Sep/Inv/Swept.lean`): the load of that item is `x`. An item may be a part of what the
list names (`f`: `xs.map (·.1)`, the items with their ghost values). Declared after the rules above, so
`fsym` tries them first. -/

section Next

variable {α : Type} {f : α → T} {zs ys : List α} {x : α} {us vs : List T} {v : T}

/-- **Load** of the item after the `us`. -/
@[fsym] theorem FTotalTriple.itemCells_nextOf {w : Nat} {i : BitVec w} (hn : 0 < Enc.size T)
    (hi : i.toNat = us.length) :
    FTotalTriple (itemCells p a (us ++ v :: vs)) (Zig.load T a (p.elemOf (Enc.size T) i))
      (fun r => ⟪r = v⟫ ⋆ itemCells p a (us ++ v :: vs)) := by
  simpa [hi] using FTotalTriple.itemCells_loadOf (p := p) (a := a) (i := i) (xs := us ++ v :: vs) hn (by simp; omega)

/-- `itemCells_nextOf` at 64 bits. -/
@[fsym] theorem FTotalTriple.itemCells_next {i : BitVec 64} (hn : 0 < Enc.size T) (hi : i.toNat = us.length) :
    FTotalTriple (itemCells p a (us ++ v :: vs)) (Zig.load T a (p.elem (Enc.size T) i))
      (fun r => ⟪r = v⟫ ⋆ itemCells p a (us ++ v :: vs)) :=
  FTotalTriple.itemCells_nextOf hn hi

/-- **Load** of the part `f x` of the item `x` after the `zs`. -/
@[fsym] theorem FTotalTriple.itemCells_nextMapOf {w : Nat} {i : BitVec w} (hn : 0 < Enc.size T)
    (hi : i.toNat = zs.length) :
    FTotalTriple (itemCells p a ((zs ++ x :: ys).map f)) (Zig.load T a (p.elemOf (Enc.size T) i))
      (fun r => ⟪r = f x⟫ ⋆ itemCells p a ((zs ++ x :: ys).map f)) := by
  rw [List.map_append, List.map_cons]
  exact FTotalTriple.itemCells_nextOf hn (by simpa using hi)

/-- `itemCells_nextMapOf` at 64 bits. -/
@[fsym] theorem FTotalTriple.itemCells_nextMap {i : BitVec 64} (hn : 0 < Enc.size T) (hi : i.toNat = zs.length) :
    FTotalTriple (itemCells p a ((zs ++ x :: ys).map f)) (Zig.load T a (p.elem (Enc.size T) i))
      (fun r => ⟪r = f x⟫ ⋆ itemCells p a ((zs ++ x :: ys).map f)) :=
  FTotalTriple.itemCells_nextMapOf hn hi

end Next

/-- The bytes of item `i` are bytes of the items (the locality of its load in a thread). -/
@[fsym_provider] theorem OwnsPtr.itemCells {i : BitVec 64} (hi : i.toNat < xs.length) :
    OwnsPtr (itemCells p a xs) (p.elem (Enc.size T) i) (Enc.size T) := by
  obtain ⟨R, h⟩ := itemCells_at (p := p) (a := a) hi
  rw [h, Ptr.elem]
  simpa only [Int.natCast_mul] using (OwnsPtr.pts (T := T)).sepL

/-- The items of an array, each in its cell. -/
@[fsym_view, fsym_upd] theorem EUpd.itemCells_of_arr (hs : Enc.align T ∣ Enc.size T) :
    EUpd (up (arr p xs)) (itemCells p (Enc.align T) xs) := by
  induction xs generalizing p with
  | nil =>
    refine EUpd.of_imp fun r ⟨⟨_, _, _, bs, _, hz, _, hb, _⟩, hk⟩ => up_emp.mp ⟨?_, hk⟩
    exact Zig.bytesAt_heap_empty hb (by simpa using hz)
  | cons x xs ih =>
    refine EUpd.trans (EUpd.arr_split (k := 1) (by simp) hs) ?_
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, Int.natCast_one,
      Int.mul_one]
    exact EUpd.trans (EUpd.of_imp fun _ h =>
      sep_mono_left (fun _ h => ⟨arr_singleton_pts h.1 (Nat.dvd_refl _), h.2⟩) h) ih.frameL

/-- The cells of the items of an array, together: where there is none, the pointer's block is known from
the array (`Auto.facts_arr`). -/
@[fsym_view, fsym_upd] theorem EUpd.arr_of_itemCells (hn : 0 < Enc.size T) (ha : 0 < Enc.align T)
    (hp : (∃ b, p.block = some b) ∧ 0 ≤ p.off) :
    EUpd (itemCells p (Enc.align T) xs) (up (arr p xs)) := by
  induction xs generalizing p with
  | nil =>
    obtain ⟨⟨b, hb⟩, h0⟩ := hp
    refine EUpd.of_imp fun r h => ?_
    have ⟨h, hk⟩ := up_emp.mpr h
    have hal : ((Enc.align T - 1) * p.off.toNat + p.off.toNat) % Enc.align T = 0 := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]; exact Nat.mul_mod_right ..
    refine ⟨⟨(Enc.align T - 1) * p.off.toNat, 0, .heap, #[], hal, by simp, by simp, ⟨b, hb, h0, fun l => ?_⟩, nofun⟩, hk⟩
    rw [ite_eq_right (by simp)]
    exact congrFun h l
  | cons x xs ih =>
    refine EUpd.trans (EUpd.frameL (ih ⟨hp.1, ?_⟩)) ?_
    · have := hp.2; simp only [Ptr.add]; omega
    · refine EUpd.trans (P' := up (arr p [x]) ⋆ up (arr (p.add (Enc.size T)) xs)) (EUpd.of_imp fun _ h =>
        sep_mono_left (fun _ h => ⟨pts_arr_singleton h.1, h.2⟩) h) ?_
      simpa using EUpd.arr_join (p := p) (xs := [x]) (ys := xs) hn

-- The bound of an item of a list of tuples (`xs.map (·.1)`) is arithmetic.
attribute [fsym_arith] List.length_map

end Zig
