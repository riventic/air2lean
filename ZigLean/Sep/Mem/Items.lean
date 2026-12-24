import ZigLean.Sep.Alloc.Region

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

end Items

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

end FTotalTriple

end Zig
