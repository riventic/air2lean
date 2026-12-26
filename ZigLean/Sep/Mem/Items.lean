import ZigLean.Sep.Alloc.Region
import ZigLean.Sep.Mem.Typed

/-!
# Items of a partly written region (`docs/sep-full-state.md`)

A local array starts `undefined` and the code writes its items one by one, in any order and field
by field, so the array is not `arr p vs` until every item is written. It is a region of bytes, and
what is known of its items is a proposition about the bytes: `HasItem T bs i` says that item `i`
of `bs` holds a value of `T`, and `itemAt T bs i` is that value. An invariant of a loop over such an array
is a proposition about `HasItem` and `itemAt` of the region's bytes; a write is `writeBytes`, whose
items are `decode_itemBytes_write` (an item stored whole), `HasItem.of_decode` (an item whose
fields were stored one by one) and `itemBytes_write_other` (every item the write does not reach).

`FTotalTriple.regionLoadItemOf` is the step rule of a load: an item that is there is loaded, whatever
wrote it (`regionLoadWrittenOf` is the load of the bytes of the last store). `regionStoreFieldOf` is
the store of one field of an item, which keeps the region whole.
-/

namespace Zig

open FAssn

section Items

variable (T : Type) [Enc T]

/-- The bytes of item `i` of an array of `T` in `bs`. -/
def itemBytes (bs : Array Byte) (i : Nat) : Array Byte :=
  bs.extract (Enc.size T * i) (Enc.size T * i + Enc.size T)

/-- Item `i` of `bs` holds a value of `T`. -/
def HasItem (bs : Array Byte) (i : Nat) : Prop :=
  ∃ v : T, Enc.decode (itemBytes T bs i) = pure v

open Classical in
/-- The value that item `i` of `bs` holds (`HasItem`; a default without one). -/
noncomputable def itemAt [Inhabited T] (bs : Array Byte) (i : Nat) : T :=
  if h : HasItem T bs i then h.choose else default

variable {T} {bs : Array Byte} {i : Nat}

theorem HasItem.decode [Inhabited T] (h : HasItem T bs i) :
    Enc.decode (itemBytes T bs i) = pure (itemAt T bs i) := by
  rw [itemAt, dite_eq_left h]; exact h.choose_spec

/-- Bytes that decode to `v` hold `v`. -/
theorem HasItem.of_decode {v : T} (h : Enc.decode (itemBytes T bs i) = pure v) : HasItem T bs i :=
  ⟨v, h⟩

theorem itemAt_of_decode [Inhabited T] {v : T} (h : Enc.decode (itemBytes T bs i) = pure v) :
    itemAt T bs i = v :=
  Except.ok.inj (Option.some.inj ((HasItem.of_decode h).decode.symm.trans h))

/-- A write that does not reach item `i` keeps its bytes. -/
theorem itemBytes_write_other {o : Nat} {cs : Array Byte} (hfit : o + cs.size ≤ bs.size)
    (hi : Enc.size T * i + Enc.size T ≤ bs.size)
    (h : o + cs.size ≤ Enc.size T * i ∨ Enc.size T * i + Enc.size T ≤ o) :
    itemBytes T (writeBytes bs o cs) i = itemBytes T bs i :=
  extract_writeBytes_disjoint _ _ _ _ _ hfit (by omega) (by omega)

/-- An item stored whole holds its value. -/
theorem decode_itemBytes_write [LawfulEnc T] {v : T} {o : Nat} (ho : o = Enc.size T * i)
    (hfit : o + Enc.size T ≤ bs.size) :
    Enc.decode (itemBytes T (writeBytes bs o (Enc.encode v)) i) = pure v := by
  subst ho
  have hw := LawfulEnc.size_encode v
  have e := extract_writeBytes bs (Enc.size T * i) (Enc.encode v) (by omega)
  rw [hw] at e
  rw [itemBytes, e]; exact LawfulEnc.decode_encode v

/-! ### A region filled in order

`FirstItems f bs n`: the first `n` items of `bs` are `f 0 … f (n - 1)`. It is the invariant of a loop that
fills an `undefined` array by index, also when an item is computed from earlier ones (`f` is then the
recurrence): the empty region has it, the store of item `n` extends it, an item is read by its index, and
a region filled to its end is a `[n]T`. -/

/-- The first `n` items of `bs` are `f 0 … f (n - 1)`. A structure: `fsym` keeps the fact folded. -/
structure FirstItems {T : Type} [Enc T] (f : Nat → T) (bs : Array Byte) (n : Nat) : Prop where
  item : ∀ i, i < n → Enc.decode (itemBytes T bs i) = pure (f i)

variable {f : Nat → T} {n : Nat}

@[fsym] theorem FirstItems.zero (h0 : n = 0) : FirstItems f bs n :=
  ⟨fun _ h => absurd (h0 ▸ h) (Nat.not_lt_zero _)⟩

@[fsym] theorem FirstItems.hasItem (h : FirstItems f bs n) (hi : i < n) : HasItem T bs i := .of_decode (h.item i hi)

theorem FirstItems.itemAt_eq [Inhabited T] (h : FirstItems f bs n) (hi : i < n) : itemAt T bs i = f i :=
  itemAt_of_decode (h.item i hi)

/-- The store of the next item. -/
@[fsym] theorem FirstItems.store [LawfulEnc T] {v : T} {o k : Nat} (h : FirstItems f bs n)
    (hk : k = n + 1) (ho : o = Enc.size T * n) (hfit : o + Enc.size T ≤ bs.size) (hv : v = f n) :
    FirstItems f (writeBytes bs o (Enc.encode v)) k := by
  subst hk hv
  refine ⟨fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · have hm : Enc.size T * i + Enc.size T ≤ Enc.size T * n := Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ hi
    have hs := LawfulEnc.size_encode (f n)
    exact (congrArg _ (itemBytes_write_other (cs := Enc.encode (f n)) (by omega) (by omega) (by omega))).trans (h.item i hi)
  · exact decode_itemBytes_write ho hfit

/-- A region filled to its end decodes to an array value. -/
theorem FirstItems.decode (h : FirstItems f bs n) :
    (Enc.decode bs : Result (Vector T n)) = pure (Vector.ofFn fun i => f i) :=
  vector_decode_iff.mpr fun i hi => by
    simpa [itemBytes, Nat.mul_comm] using h.item i hi

end Items

/-- **A region filled to its end is an array value** (`FirstItems`). -/
theorem EUpd.region_firstItems {T : Type} [Enc T] {f : Nat → T} {n : Nat} {p : Ptr} {A S a : Nat}
    {K : BlockKind} {bs : Array Byte} {v : Vector T n} (h : FirstItems f bs n) (hs : bs.size = Enc.size T * n)
    (hv : v = Vector.ofFn fun i => f i) :
    EUpd (up (regionIn p A S K a bs)) (up (pts p a v)) :=
  EUpd.of_imp fun _ hr => up_pts_of_region (hs.trans (Nat.mul_comm ..)) (hv ▸ h.decode)
    ⟨⟨A, S, K, hr.1.1, hr.1.2.1, hr.1.2.2⟩, hr.2⟩

namespace FTotalTriple

variable {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte}

/-- **Load of an item that the region holds**: its value, and the fact that it is there (what a
pure lemma about two items read finds the other one by). The index is a `usize` of any width;
`regionLoadItem` is the 64-bit instance. -/
@[fsym] theorem regionLoadItemOf {T : Type} [Enc T] [Inhabited T] {w : Nat} {i : BitVec w} {al : Nat}
    (hit : HasItem T bs i.toNat) (hpos : 0 < Enc.size T)
    (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ Enc.size T * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.load T al (p.elemOf (Enc.size T) i))
      (fun r => ⟪r = itemAt T bs i.toNat ∧ HasItem T bs i.toNat⟫ ⋆ up (regionIn p A S K a bs)) := by
  rw [Ptr.elemOf_eq]
  exact (region_of fun hA _ => load_bytesAt hpos ho (mod_add_dvd hA hal halo) hit.decode).post
    fun _ _ h => have h := sep_lift.mp h; sep_lift.mpr ⟨⟨h.1, hit⟩, h.2⟩

@[fsym] theorem regionLoadItem {T : Type} [Enc T] [Inhabited T] {i : BitVec 64} {al : Nat}
    (hit : HasItem T bs i.toNat) (hpos : 0 < Enc.size T)
    (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ Enc.size T * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.load T al (p.elem (Enc.size T) i))
      (fun r => ⟪r = itemAt T bs i.toNat ∧ HasItem T bs i.toNat⟫ ⋆ up (regionIn p A S K a bs)) :=
  regionLoadItemOf hit hpos ho hal halo

/-- **Load of an item of a region filled in order** (`FirstItems`): the item by its index. -/
@[fsym] theorem regionLoadFirst {T : Type} [Enc T] {f : Nat → T} {n : Nat} {i : BitVec 64} {al : Nat}
    (h : FirstItems f bs n) (hi : i.toNat < n) (hpos : 0 < Enc.size T)
    (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a) (halo : al ∣ Enc.size T * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.load T al (p.elem (Enc.size T) i))
      (fun r => ⟪r = f i.toNat⟫ ⋆ up (regionIn p A S K a bs)) := by
  have : Inhabited T := ⟨f 0⟩
  exact (regionLoadItem (h.hasItem hi) hpos ho hal halo).post fun _ _ hr =>
    have hr := sep_lift.mp hr; sep_lift.mpr ⟨hr.1.1.trans (h.itemAt_eq hi), hr.2⟩

/-- `regionLoadItemOf` at item `0`, through the region's own pointer (the form `fsym_norm` gives
`p.elem _ 0`). -/
theorem regionLoadItem0 {T : Type} [Enc T] [Inhabited T] {al : Nat}
    (hit : HasItem T bs 0) (hpos : 0 < Enc.size T) (ho : Enc.size T ≤ bs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.load T al p)
      (fun r => ⟪r = itemAt T bs 0 ∧ HasItem T bs 0⟫ ⋆ up (regionIn p A S K a bs)) := by
  have t := regionLoadItemOf (p := p) (A := A) (S := S) (K := K) (a := a) (al := al)
    (i := (0 : BitVec 64)) (T := T) hit hpos (by simpa using ho) hal (by simp)
  simpa [Ptr.elemOf_eq, Ptr.add_zero] using t

/-! A field stored through its item's pointer: the stride `sz` is the item's size, not the field's. -/

/-- **Store of a field at byte `k` of an item** of a region: `p.elemOf sz i` is the item's pointer. The
region stays whole (`regionStoreOf` is the store of a whole item). The index is a `usize` of any width;
`regionStoreField` is the 64-bit instance. -/
@[fsym] theorem regionStoreFieldOf {T : Type} [Enc T] [LawfulEnc T] {w sz : Nat} {i : BitVec w} {k : Int}
    {al : Nat} (v : T) (hpos : 0 < Enc.size T) (h0 : 0 ≤ k)
    (ho : sz * i.toNat + k.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ sz * i.toNat + k.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al ((p.elemOf sz i).add k) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs (sz * i.toNat + k.toNat) (Enc.encode v)))) := by
  have e : (p.elemOf sz i).add k = p.add ((sz * i.toNat + k.toNat : Nat) : Int) := by
    rw [Ptr.elemOf_eq]; simp only [Ptr.add, Int.natCast_add, Int.toNat_of_nonneg h0, Int.add_assoc]
  rw [e]
  exact regionStoreAdd v hpos (Int.natCast_nonneg _) (by rwa [Int.toNat_natCast]) hal
    (by rwa [Int.toNat_natCast])

@[fsym] theorem regionStoreField {T : Type} [Enc T] [LawfulEnc T] {sz : Nat} {i : BitVec 64} {k : Int}
    {al : Nat} (v : T) (hpos : 0 < Enc.size T) (h0 : 0 ≤ k)
    (ho : sz * i.toNat + k.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ sz * i.toNat + k.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al ((p.elem sz i).add k) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs (sz * i.toNat + k.toNat) (Enc.encode v)))) :=
  regionStoreFieldOf v hpos h0 ho hal halo

/-- `regionStoreFieldOf` for the field at byte `0`, through the item's pointer itself. -/
@[fsym] theorem regionStoreFirstOf {T : Type} [Enc T] [LawfulEnc T] {w sz : Nat} {i : BitVec w}
    {al : Nat} (v : T) (hpos : 0 < Enc.size T) (ho : sz * i.toNat + Enc.size T ≤ bs.size)
    (hal : al ∣ a) (halo : al ∣ sz * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.elemOf sz i) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs (sz * i.toNat) (Enc.encode v)))) := by
  simpa [Ptr.add_zero] using regionStoreFieldOf (p := p) (A := A) (S := S) (K := K) (i := i) (k := 0)
    v hpos (Int.le_refl 0) (by simpa using ho) hal (by simpa using halo)

@[fsym] theorem regionStoreFirst {T : Type} [Enc T] [LawfulEnc T] {sz : Nat} {i : BitVec 64}
    {al : Nat} (v : T) (hpos : 0 < Enc.size T) (ho : sz * i.toNat + Enc.size T ≤ bs.size)
    (hal : al ∣ a) (halo : al ∣ sz * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.elem sz i) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs (sz * i.toNat) (Enc.encode v)))) :=
  regionStoreFirstOf v hpos ho hal halo

/-- **A value stored over all of a block's bytes**: the typed value, whose parts the field and item rules then
read and write (a local array assigned whole). For a caller, `fsym [FTotalTriple.store_value]`: by default a
stored value stays bytes, which `fsym` folds only for a load of the value's own type. -/
theorem store_value {T : Type} [Enc T] [LawfulEnc T] {al : Nat} (v : T) (hs : bs.size = Enc.size T)
    (hpos : 0 < Enc.size T) (hK : K ≠ .constGlobal) (hA : (A + p.off.toNat) % al = 0) :
    FTotalTriple (up (bytesAt p A S K bs)) (Zig.store al p v) (fun _ => up (pts p al v)) := by
  have hv := LawfulEnc.size_encode v
  have hw : (writeBytes bs 0 (Enc.encode v)).size = Enc.size T := by
    rw [writeBytes_size _ _ _ (by omega), hs]
  have hd : Enc.decode (writeBytes bs 0 (Enc.encode v)) = pure v := by
    have e := extract_writeBytes bs 0 (Enc.encode v) (by omega)
    rw [Nat.zero_add, hv, ← hw, Array.extract_size] at e
    rw [e]; exact LawfulEnc.decode_encode v
  have t := FTotalTriple.region_storeAt (q := p) (a := al) (b := al) (o := 0) (bs := bs) v hpos (Nat.dvd_refl _)
    (Nat.dvd_zero _) (by omega)
  simp only [Int.natCast_zero, Ptr.add_zero] at t
  exact (t.post fun _ _ h => up_pts_of_region hw hd h).pre fun _ h => ⟨⟨A, S, K, hA, hK, h.1⟩, h.2⟩

end FTotalTriple

end Zig
