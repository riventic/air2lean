import ZigLean.ByteViews
import ZigLean.Sep.Core.Const
import ZigLean.Sep.Fsym.AutoRules
import ZigLean.Sep.Fsym.AutoThread

/-!
# Typed values in the full-state logic: bytes, fields, payloads (Plan A library lane A1)

`pts q a v` (`ZigLean/Sep/Triple.lean`) owns the bytes of a typed value `v : T` at `q`, for any
encoding `Enc T`. A part of the value is read or written through a pointer `q.add o` with
another type `U` (a struct field, the payload of an error union or of an optional, the active
field of a union): such an access sees only the bytes `[o, o + Enc.size U)`. Here:

* **Bytes view**: `pts_iff_region`, `up_pts_iff`: a typed value is a byte region (`region`,
  `ZigLean/Sep/Base/Region.lean`) whose bytes decode to it. `up_pts_of_region` packs a
  region back.
* **Byte rules**: `FTotalTriple.region_load` (a `U` at byte `o` of a region, decoding to `v`)
  and `FTotalTriple.region_store` (`@[fsym]`: the region's bytes become `writeBytes bs o
  (Enc.encode w)`), also at offset 0 (`region_load0`, `region_store0`).
* **Fields** of a typed value, from the byte rules: `FTotalTriple.field_load` reads `v` at byte
  `o` of `pts q a s` if every byte string of `s` has `v` there; `FTotalTriple.field_store`
  writes `w` there and gives `pts q a s'` if every byte string of `s` with `w` written there
  decodes to `s'`. With the field's `EncField` (`AutoRules.lean`) the value is determined:
  `FTotalTriple.encField_load`/`_store` (`@[fsym]`) read `get s` and write `set s w`, and `fsym`
  derives the `EncField` of the structs of generated code (`docs/proof-automation.md` §Fields).
  A write that leaves the value undecodable in between (a tag and a payload written one after
  the other) goes through the bytes view: `up_pts_iff`, the byte rules, `up_pts_of_region`.
* **Payloads** (`@[fsym]`): the payload of an error union holding `.ok x`
  (`errPayload_load`/`errPayload_store` through `errPayloadPtr`).
* **Read-only fields** of a `const` global (`cpts`, `Core/Const.lean`): `FTotalTriple.cfield_load`
  from the provider `ConstAt.add` (a part of known `const` bytes).
* **In a thread** (`docs/sep-threads.md` S2) the byte, field and payload rules apply with the
  locality of their access (`fsym`'s `ofSeq` step, `Fsym/AutoThread.lean`); the read-only ones
  are native thread rules (`FTTotalTriple.cfield_*`: a `const` read records nothing, MM-20).

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open Assn

section Bytes

variable {T U : Type} [Enc T] [Enc U] {q : Ptr} {a b o : Nat} {bs : Array Byte}

/-- **The bytes view of a typed value**: a region whose bytes decode to it. -/
theorem pts_iff_region {v : T} {h : Heap} :
    pts q a v h ↔ ∃ bs, bs.size = Enc.size T ∧ Enc.decode bs = pure v ∧ region q a bs h :=
  ⟨fun ⟨A, S, K, bs, ha, hs, hv, hb, hK⟩ => ⟨bs, hs, hv, A, S, K, ha, hK, hb⟩,
    fun ⟨bs, hs, hv, A, S, K, ha, hK, hb⟩ => ⟨A, S, K, bs, ha, hs, hv, hb, hK⟩⟩

end Bytes

section

open FAssn

section Bytes

variable {T U : Type} [Enc T] [Enc U] {q : Ptr} {a b o : Nat} {bs : Array Byte}

/-- **The bytes view** of an owned typed value. -/
theorem up_pts_iff {v : T} {r : Res} :
    up (pts q a v) r ↔ (FAssn.ex fun bs : Array Byte =>
      ⟪bs.size = Enc.size T ∧ Enc.decode bs = pure v⟫ ⋆ up (Zig.region q a bs)) r := by
  constructor
  · rintro ⟨hp, hk, hg⟩
    obtain ⟨bs, hs, hv, hr⟩ := pts_iff_region.mp hp
    exact ⟨bs, sep_lift.mpr ⟨⟨hs, hv⟩, hr, hk, hg⟩⟩
  · rintro ⟨bs, hx⟩
    obtain ⟨⟨hs, hv⟩, hr, hk, hg⟩ := sep_lift.mp hx
    exact ⟨pts_iff_region.mpr ⟨bs, hs, hv, hr⟩, hk, hg⟩

/-- A region whose bytes decode to `v` is the typed value `v`. -/
theorem up_pts_of_region {v : T} {r : Res} (hs : bs.size = Enc.size T)
    (hv : Enc.decode bs = pure v) (h : up (Zig.region q a bs) r) : up (pts q a v) r :=
  up_pts_iff.mpr ⟨bs, sep_lift.mpr ⟨⟨hs, hv⟩, h⟩⟩

/-- Expose a typed value's owned byte region for a byte operation, retaining the size and
decoding facts. This is the reverse view of folding stored bytes into a typed value. -/
@[fsym_view] theorem pts_region_view {v : T} :
    EUpd (up (pts q a v)) (FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K =>
      FAssn.ex fun bs : Array Byte =>
        ⟪bs.size = Enc.size T ∧ Enc.decode bs = pure v⟫ ⋆ up (regionIn q A S K a bs)) :=
  EUpd.of_imp fun _ h => by
    obtain ⟨A, S, K, bs, ⟨ha, hs, hv, hK⟩, hb⟩ := FTotalTriple.up_pts_iff_bytesAt.mp h
    exact ⟨A, S, K, bs, sep_lift.mpr ⟨⟨hs, hv⟩, ⟨⟨ha, hK, hb.1⟩, hb.2⟩⟩⟩

/-! ## Alignment -/

variable {p p' : Ptr} {a' : Nat} {v : T} in
/-- A typed value at a weaker alignment. -/
theorem EUpd.pts_align_le (hp : p = p') (h : a' ∣ a) :
    EUpd (up (pts p a v)) (up (pts p' a' v)) := hp ▸
  EUpd.of_imp fun _ ⟨⟨A, S, K, bs, ha, hr⟩, hk⟩ =>
    ⟨⟨A, S, K, bs, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h (Nat.dvd_of_mod_eq_zero ha)), hr⟩, hk⟩

variable {p p' : Ptr} {a' : Nat} {v : T} {w : U} in
/-- **A typed value at the alignment that a neighbour gives**: an owned value of the same block at
alignment `b` fixes the block's address up to `b`. -/
theorem EUpd.pts_align_of (hp : p = p') (hq : q.block = p.block) (hT : 0 < Enc.size T) (hU : 0 < Enc.size U)
    (hb : a' ∣ b) (ho : (a' : Int) ∣ q.off - p.off) :
    EUpd (up (pts p a v) ⋆ up (pts q b w)) (up (pts p' a' v) ⋆ up (pts q b w)) := by
  subst hp
  intro m r rF hh h _
  obtain ⟨r₁, r₂, hd, rfl, ⟨⟨A, S, K, bs, ha, hs, hv, hbs, hK⟩, hk⟩,
    ⟨⟨A', S', K', cs, ha', hs', hv', hcs, hK'⟩, hk'⟩⟩ := h
  obtain ⟨blk, hpb, h0, -⟩ := id hbs
  obtain ⟨blk', hqb, h0', -⟩ := id hcs
  obtain ⟨hA, -⟩ := Auto.facts_regions_labels (a := a) (a' := b) hpb (hq.trans hpb)
    (hs ▸ hT) (hs' ▸ hU) m _ rF hh ⟨r₁, r₂, hd, rfl, ⟨⟨ha, hK, hbs⟩, hk⟩, ⟨ha', hK', hcs⟩, hk'⟩ ‹_›
  subst hA
  refine ⟨_, hh, r₁, r₂, hd, rfl, ⟨⟨A, S, K, bs, ?_, hs, hv, hbs, hK⟩, hk⟩,
    ⟨⟨A, S', K', cs, ha', hs', hv', hcs, hK'⟩, hk'⟩⟩
  have h1 : (a' : Int) ∣ ((A + q.off.toNat : Nat) : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_trans hb (Nat.dvd_of_mod_eq_zero ha'))
  have h2 := Int.dvd_sub h1 ho
  refine Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp ?_)
  rwa [show ((A + q.off.toNat : Nat) : Int) - (q.off - p.off) = ((A + p.off.toNat : Nat) : Int) by
    omega] at h2

/-! ## Byte rules -/

/-- **Load** of a `U` at byte `o` of a region whose bytes there decode to `v`. -/
theorem FTotalTriple.region_loadAt {v : U} (hn : 0 < Enc.size U) (hb : b ∣ a) (ho : b ∣ o)
    (hfit : o + Enc.size U ≤ bs.size) (hv : Enc.decode (bs.extract o (o + Enc.size U)) = pure v) :
    FTotalTriple (up (Zig.region q a bs)) (Zig.load U b (q.add o))
      (fun x => ⟪x = v⟫ ⋆ up (Zig.region q a bs)) :=
  FTotalTriple.up_view fun _ ⟨A, S, K, ha, hK, hbs⟩ =>
    ⟨_, _, FTotalTriple.load_bytesAt hn hfit (mod_add_dvd ha hb ho) hv, hbs,
      fun _ _ hb' => ⟨A, S, K, ha, hK, hb'⟩⟩

/-- **Store** of a `U` at byte `o` of a region. -/
theorem FTotalTriple.region_storeAt [LawfulEnc U] (w : U) (hn : 0 < Enc.size U) (hb : b ∣ a)
    (ho : b ∣ o) (hfit : o + Enc.size U ≤ bs.size) :
    FTotalTriple (up (Zig.region q a bs)) (Zig.store b (q.add o) w)
      (fun _ => up (Zig.region q a (writeBytes bs o (Enc.encode w)))) :=
  FTotalTriple.up_view' fun _ ⟨A, S, K, ha, hK, hbs⟩ =>
    ⟨_, _, FTotalTriple.store_bytesAt w (by rw [LawfulEnc.size_encode]; exact hn)
        (by rw [LawfulEnc.size_encode]; exact hfit) (mod_add_dvd ha hb ho) hK, hbs,
      fun _ _ hb' => ⟨A, S, K, ha, hK, hb'⟩⟩

/-- `region_loadAt` at the offset `k` of generated code (`p.add 2`: an `Int` literal). -/
theorem FTotalTriple.region_load {k : Int} {v : U} (hn : 0 < Enc.size U) (hb : b ∣ a)
    (h0 : 0 ≤ k) (ho : b ∣ k.toNat) (hfit : k.toNat + Enc.size U ≤ bs.size)
    (hv : Enc.decode (bs.extract k.toNat (k.toNat + Enc.size U)) = pure v) :
    FTotalTriple (up (Zig.region q a bs)) (Zig.load U b (q.add k))
      (fun x => ⟪x = v⟫ ⋆ up (Zig.region q a bs)) := by
  have t := FTotalTriple.region_loadAt (q := q) hn hb ho hfit hv
  rwa [Int.toNat_of_nonneg h0] at t

/-- `region_storeAt` at the offset `k` of generated code. -/
@[fsym] theorem FTotalTriple.region_store [LawfulEnc U] {k : Int} (w : U) (hn : 0 < Enc.size U)
    (hb : b ∣ a) (h0 : 0 ≤ k) (ho : b ∣ k.toNat) (hfit : k.toNat + Enc.size U ≤ bs.size) :
    FTotalTriple (up (Zig.region q a bs)) (Zig.store b (q.add k) w)
      (fun _ => up (Zig.region q a (writeBytes bs k.toNat (Enc.encode w)))) := by
  have t := FTotalTriple.region_storeAt (q := q) w hn hb ho hfit
  rwa [Int.toNat_of_nonneg h0] at t

/-- `region_loadAt` at byte 0. -/
theorem FTotalTriple.region_load0 {v : U} (hn : 0 < Enc.size U) (hb : b ∣ a)
    (hfit : Enc.size U ≤ bs.size) (hv : Enc.decode (bs.extract 0 (Enc.size U)) = pure v) :
    FTotalTriple (up (Zig.region q a bs)) (Zig.load U b q) (fun x => ⟪x = v⟫ ⋆ up (Zig.region q a bs)) := by
  have t := FTotalTriple.region_loadAt (q := q) (bs := bs) (o := 0) hn hb (Nat.dvd_zero b) (by omega)
    (by rwa [Nat.zero_add])
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-- `region_storeAt` at byte 0. -/
@[fsym] theorem FTotalTriple.region_store0 [LawfulEnc U] (w : U) (hn : 0 < Enc.size U) (hb : b ∣ a)
    (hfit : Enc.size U ≤ bs.size) :
    FTotalTriple (up (Zig.region q a bs)) (Zig.store b q w)
      (fun _ => up (Zig.region q a (writeBytes bs 0 (Enc.encode w)))) := by
  have t := FTotalTriple.region_storeAt (q := q) (bs := bs) (o := 0) w hn hb (Nat.dvd_zero b) (by omega)
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-! ## Fields -/

/-- **Load of a field**: a `U` at byte `o` of a typed value `s`, where every byte string of `s`
holds `v`. -/
theorem FTotalTriple.field_loadAt {s : T} {v : U} (hn : 0 < Enc.size U) (hb : b ∣ a) (ho : b ∣ o)
    (hfit : o + Enc.size U ≤ Enc.size T)
    (hv : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (bs.extract o (o + Enc.size U)) = pure v) :
    FTotalTriple (up (pts q a s)) (Zig.load U b (q.add o)) (fun x => ⟪x = v⟫ ⋆ up (pts q a s)) :=
  (FTotalTriple.ex fun bs => FTotalTriple.lift fun ⟨hs, hd⟩ =>
    (FTotalTriple.region_loadAt (q := q) hn hb ho (hs ▸ hfit) (hv bs hs hd)).post fun _ _ hx => by
      obtain ⟨e, hr⟩ := sep_lift.mp hx
      exact sep_lift.mpr ⟨e, up_pts_of_region hs hd hr⟩).pre fun _ h => up_pts_iff.mp h

/-- **Store of a field**: `w` at byte `o` of a typed value `s`; every byte string of `s` with
`w` written there decodes to `s'`. -/
theorem FTotalTriple.field_storeAt [LawfulEnc U] {s s' : T} (w : U) (hn : 0 < Enc.size U)
    (hb : b ∣ a) (ho : b ∣ o) (hfit : o + Enc.size U ≤ Enc.size T)
    (hw : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (writeBytes bs o (Enc.encode w)) = pure s') :
    FTotalTriple (up (pts q a s)) (Zig.store b (q.add o) w) (fun _ => up (pts q a s')) :=
  (FTotalTriple.ex fun bs => FTotalTriple.lift fun ⟨hs, hd⟩ =>
    (FTotalTriple.region_storeAt (q := q) w hn hb ho (hs ▸ hfit)).post fun _ _ hr =>
      up_pts_of_region (by rw [writeBytes_size _ _ _ (by rw [LawfulEnc.size_encode]; omega), hs])
        (hw bs hs hd) hr).pre fun _ h => up_pts_iff.mp h

/-- `field_loadAt` at the offset `k` of generated code. -/
theorem FTotalTriple.field_load {k : Int} {s : T} {v : U} (hn : 0 < Enc.size U) (hb : b ∣ a)
    (h0 : 0 ≤ k) (ho : b ∣ k.toNat) (hfit : k.toNat + Enc.size U ≤ Enc.size T)
    (hv : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (bs.extract k.toNat (k.toNat + Enc.size U)) = pure v) :
    FTotalTriple (up (pts q a s)) (Zig.load U b (q.add k)) (fun x => ⟪x = v⟫ ⋆ up (pts q a s)) := by
  have t := FTotalTriple.field_loadAt (q := q) hn hb ho hfit hv
  rwa [Int.toNat_of_nonneg h0] at t

/-- `field_storeAt` at the offset `k` of generated code. -/
theorem FTotalTriple.field_store [LawfulEnc U] {k : Int} {s s' : T} (w : U) (hn : 0 < Enc.size U)
    (hb : b ∣ a) (h0 : 0 ≤ k) (ho : b ∣ k.toNat) (hfit : k.toNat + Enc.size U ≤ Enc.size T)
    (hw : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (writeBytes bs k.toNat (Enc.encode w)) = pure s') :
    FTotalTriple (up (pts q a s)) (Zig.store b (q.add k) w) (fun _ => up (pts q a s')) := by
  have t := FTotalTriple.field_storeAt (q := q) w hn hb ho hfit hw
  rwa [Int.toNat_of_nonneg h0] at t

/-- `field_loadAt` at byte 0. -/
theorem FTotalTriple.field_load0 {s : T} {v : U} (hn : 0 < Enc.size U) (hb : b ∣ a)
    (hfit : Enc.size U ≤ Enc.size T)
    (hv : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (bs.extract 0 (Enc.size U)) = pure v) :
    FTotalTriple (up (pts q a s)) (Zig.load U b q) (fun x => ⟪x = v⟫ ⋆ up (pts q a s)) := by
  have t := FTotalTriple.field_loadAt (T := T) (q := q) (o := 0) hn hb (Nat.dvd_zero b) (by omega)
    (fun bs hs hd => by rw [Nat.zero_add]; exact hv bs hs hd)
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-- `field_storeAt` at byte 0. -/
theorem FTotalTriple.field_store0 [LawfulEnc U] {s s' : T} (w : U) (hn : 0 < Enc.size U)
    (hb : b ∣ a) (hfit : Enc.size U ≤ Enc.size T)
    (hw : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (writeBytes bs 0 (Enc.encode w)) = pure s') :
    FTotalTriple (up (pts q a s)) (Zig.store b q w) (fun _ => up (pts q a s')) := by
  have t := FTotalTriple.field_storeAt (T := T) (q := q) (o := 0) w hn hb (Nat.dvd_zero b) (by omega) hw
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-! ### Items of an array value at a computed index

`fsym` derives the view of an item only at a literal byte (`EncField.vectorItem`). At an index that a loop
computes the item is read and written by these two rules, tried after the field rules below. -/

/-- **Item `i` of an array** (`[n]T`, any item type, any encoding of it): its bytes are those of
item `i` (`i * Enc.size α` on), and bytes written there that decode to `x` make the array
`v.set i x`. -/
theorem EncField.vectorElem {α : Type} [Enc α] {n i : Nat} (hi : i < n) :
    EncField (Vector α n) α (i * Enc.size α) (fun v => v[i]) (fun v x => v.set i x) where
  fit := by
    show i * Enc.size α + Enc.size α ≤ n * Enc.size α
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  get_dec _ hd := vector_decode_iff.mp hd i hi
  set_dec {bs cs s v} hs hd hc hv := by
    have hs : bs.size = n * Enc.size α := hs
    have hle : ∀ j, j < n → j * Enc.size α + Enc.size α ≤ bs.size := fun j hj => by
      rw [hs, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hfit : i * Enc.size α + cs.size ≤ bs.size := hc ▸ hle i hi
    refine vector_decode_iff.mpr fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      have e := extract_writeBytes bs (i * Enc.size α) cs hfit
      rw [hc] at e
      rw [e, hv, Vector.getElem_set_self]
    · have hd' : i * Enc.size α + cs.size ≤ j * Enc.size α ∨
          j * Enc.size α + Enc.size α ≤ i * Enc.size α := by
        rw [hc]
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · left; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
        · right; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
      rw [extract_writeBytes_disjoint bs _ cs _ _ hfit (hle j hj) hd',
        vector_decode_iff.mp hd j hj, Vector.getElem_set_ne _ _ hij]

/-- **Load of item `i`** of an owned `[n]T` value. -/
@[fsym] theorem FTotalTriple.vector_loadElem {n : Nat} {i : BitVec 64} {v : Vector U n}
    (hi : i.toNat < n) (hn : 0 < Enc.size U) (hb : b ∣ a) (ho : b ∣ Enc.size U * i.toNat) :
    FTotalTriple (up (pts q a v)) (Zig.load U b (q.elem (Enc.size U) i))
      (fun x => ⟪x = v[i.toNat]⟫ ⋆ up (pts q a v)) := by
  have hf := EncField.vectorElem (α := U) hi
  rw [Nat.mul_comm] at hf
  exact FTotalTriple.field_loadAt (o := Enc.size U * i.toNat) hn hb ho hf.fit fun _ hs hd => hf.get_dec hs hd

/-- **Store of item `i`** of an owned `[n]T` value. -/
@[fsym] theorem FTotalTriple.vector_storeElem [LawfulEnc U] {n : Nat} {i : BitVec 64} {v : Vector U n} (w : U)
    (hi : i.toNat < n) (hn : 0 < Enc.size U) (hb : b ∣ a) (ho : b ∣ Enc.size U * i.toNat) :
    FTotalTriple (up (pts q a v)) (Zig.store b (q.elem (Enc.size U) i) w)
      (fun _ => up (pts q a (v.set i.toNat w))) := by
  have hf := EncField.vectorElem (α := U) hi
  rw [Nat.mul_comm] at hf
  exact FTotalTriple.field_storeAt (o := Enc.size U * i.toNat) w hn hb ho hf.fit fun _ hs hd =>
    hf.set_dec hs hd (LawfulEnc.size_encode w) (LawfulEnc.decode_encode w)

/-! ### Fields by `EncField` (`@[fsym]`)

The field rules with the field's value from its `EncField` (`AutoRules.lean`): a read gives
`get s`, a write `set s w`. `fsym` derives the `EncField` of the structs of generated code (and
of `Slice`), a field of a field included, so a stored struct is read and written whole and by
field alike. -/

/-- **Load of a field** `get s`. -/
@[fsym] theorem FTotalTriple.encField_load {k : Int} {s : T} {get : T → U} {set : T → U → T}
    (hf : EncField T U k.toNat get set) (hn : 0 < Enc.size U) (hb : b ∣ a) (h0 : 0 ≤ k)
    (ho : b ∣ k.toNat) :
    FTotalTriple (up (pts q a s)) (Zig.load U b (q.add k)) (fun x => ⟪x = get s⟫ ⋆ up (pts q a s)) :=
  FTotalTriple.field_load hn hb h0 ho hf.fit fun _ hs hd => hf.get_dec hs hd

/-- **Store of a field**: the value becomes `set s w`. -/
@[fsym] theorem FTotalTriple.encField_store [LawfulEnc U] {k : Int} {s : T} {get : T → U}
    {set : T → U → T} (w : U) (hf : EncField T U k.toNat get set) (hn : 0 < Enc.size U)
    (hb : b ∣ a) (h0 : 0 ≤ k) (ho : b ∣ k.toNat) :
    FTotalTriple (up (pts q a s)) (Zig.store b (q.add k) w) (fun _ => up (pts q a (set s w))) :=
  FTotalTriple.field_store w hn hb h0 ho hf.fit fun _ hs hd =>
    hf.set_dec hs hd (LawfulEnc.size_encode w) (LawfulEnc.decode_encode w)

/-- `encField_load` at byte 0. -/
@[fsym] theorem FTotalTriple.encField_load0 {s : T} {get : T → U} {set : T → U → T}
    (hf : EncField T U 0 get set) (hn : 0 < Enc.size U) (hb : b ∣ a) :
    FTotalTriple (up (pts q a s)) (Zig.load U b q) (fun x => ⟪x = get s⟫ ⋆ up (pts q a s)) :=
  FTotalTriple.field_load0 hn hb (by have := hf.fit; omega) fun _ hs hd => by
    simpa using hf.get_dec hs hd

/-- `encField_load` through an item pointer (`*u32` as `*[4]u8`, item `i`), the index a `usize` of
any width; `encField_loadElem` is the 64-bit instance. -/
@[fsym] theorem FTotalTriple.encField_loadOf {size w : Nat} {i : BitVec w} {s : T} {get : T → U}
    {set : T → U → T} (hf : EncField T U (size * i.toNat) get set) (hn : 0 < Enc.size U)
    (hb : b ∣ a) (ho : b ∣ size * i.toNat) :
    FTotalTriple (up (pts q a s)) (Zig.load U b (q.elemOf size i))
      (fun x => ⟪x = get s⟫ ⋆ up (pts q a s)) :=
  FTotalTriple.encField_load (k := ((size * i.toNat : Nat) : Int)) hf hn hb (by omega) ho

@[fsym] theorem FTotalTriple.encField_loadElem {size : Nat} {i : BitVec 64} {s : T} {get : T → U}
    {set : T → U → T} (hf : EncField T U (size * i.toNat) get set) (hn : 0 < Enc.size U)
    (hb : b ∣ a) (ho : b ∣ size * i.toNat) :
    FTotalTriple (up (pts q a s)) (Zig.load U b (q.elem size i))
      (fun x => ⟪x = get s⟫ ⋆ up (pts q a s)) :=
  FTotalTriple.encField_loadOf hf hn hb ho

/-- `encField_store` through an item pointer, as `encField_loadOf`. -/
@[fsym] theorem FTotalTriple.encField_storeOf [LawfulEnc U] {size w : Nat} {i : BitVec w} {s : T}
    {get : T → U} {set : T → U → T} (v : U) (hf : EncField T U (size * i.toNat) get set)
    (hn : 0 < Enc.size U) (hb : b ∣ a) (ho : b ∣ size * i.toNat) :
    FTotalTriple (up (pts q a s)) (Zig.store b (q.elemOf size i) v)
      (fun _ => up (pts q a (set s v))) :=
  FTotalTriple.encField_store (k := ((size * i.toNat : Nat) : Int)) v hf hn hb (by omega) ho

@[fsym] theorem FTotalTriple.encField_storeElem [LawfulEnc U] {size : Nat} {i : BitVec 64} {s : T}
    {get : T → U} {set : T → U → T} (v : U) (hf : EncField T U (size * i.toNat) get set)
    (hn : 0 < Enc.size U) (hb : b ∣ a) (ho : b ∣ size * i.toNat) :
    FTotalTriple (up (pts q a s)) (Zig.store b (q.elem size i) v)
      (fun _ => up (pts q a (set s v))) :=
  FTotalTriple.encField_storeOf v hf hn hb ho

/-- `encField_store` at byte 0. -/
@[fsym] theorem FTotalTriple.encField_store0 [LawfulEnc U] {s : T} {get : T → U}
    {set : T → U → T} (w : U) (hf : EncField T U 0 get set) (hn : 0 < Enc.size U) (hb : b ∣ a) :
    FTotalTriple (up (pts q a s)) (Zig.store b q w) (fun _ => up (pts q a (set s w))) :=
  FTotalTriple.field_store0 w hn hb (by have := hf.fit; omega) fun _ hs hd =>
    hf.set_dec hs hd (LawfulEnc.size_encode w) (LawfulEnc.decode_encode w)

end Bytes

/-! ## Payloads of error unions -/

section ErrUnion

variable {α : Type} [Enc α] {q : Ptr} {a b : Nat} {x : α}

/-- **Load of the payload** of an error union that holds `.ok x`, through its payload pointer. -/
@[fsym] theorem FTotalTriple.errPayload_load (hn : 0 < Enc.size α) (hb : b ∣ a)
    (hpo : b ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).2) :
    FTotalTriple (up (pts q a (Except.ok x : Except ErrName α))) (Zig.load α b (errPayloadPtr α q))
      (fun r => ⟪r = x⟫ ⋆ up (pts q a (Except.ok x : Except ErrName α))) :=
  FTotalTriple.field_loadAt hn hb hpo (errUnion_bounds _ _).2.1 fun _ _ h => (errUnion_decode_ok h).2

/-- **Store of the payload** of an error union that holds `.ok x`: it then holds `.ok y` (the
error code is not written). -/
@[fsym] theorem FTotalTriple.errPayload_store [LawfulEnc α] (y : α) (hn : 0 < Enc.size α)
    (hb : b ∣ a) (hpo : b ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).2) :
    FTotalTriple (up (pts q a (Except.ok x : Except ErrName α))) (Zig.store b (errPayloadPtr α q) y)
      (fun _ => up (pts q a (Except.ok y : Except ErrName α))) :=
  FTotalTriple.field_storeAt y hn hb hpo (errUnion_bounds _ _).2.1 fun _ hs h =>
    errUnion_decode_setPayload y hs (errUnion_decode_ok h).1

end ErrUnion

/-! ## Owned bytes (locality in a thread)

The providers of `fsym`'s thread backend (`Fsym/AutoThread.lean`) for a region and an error
union's payload: the rules above apply in a thread with the locality of their access. -/

section Thread

variable {T : Type} [Enc T] {p q : Ptr} {a n : Nat} {bs : Array Byte}

/-- The bytes `[k, k + n)` of a typed value. -/
theorem OwnsPtr.pts_add {s : T} {k : Nat} (hk : k + n ≤ Enc.size T) :
    OwnsPtr (up (Zig.pts q a s)) (q.add k) n := by
  rintro b hb r ⟨⟨_, _, _, bs, -, hs, -, hbt, -⟩, hk', hg⟩
  exact OwnsPtr.bytesAt_add (by omega) b hb r ⟨hbt, hk', hg⟩

/-- The `n` bytes at `q`, inside a region (`Zig.region`) at `p`. -/
theorem OwnsPtr.region_in (hq : q.block = p.block) (h0 : p.off ≤ q.off)
    (hk : q.off.toNat + n ≤ p.off.toNat + bs.size) : OwnsPtr (up (Zig.region p a bs)) q n := by
  rintro b hb r ⟨⟨_, _, _, -, -, hbt⟩, hk', hg⟩
  exact OwnsPtr.bytesAt_in hq h0 hk b hb r ⟨hbt, hk', hg⟩

/-- The payload of an error union at `p` (`errPayloadPtr`, inside it by the layout). -/
theorem OwnsPtr.errPayload {x : Except ErrName T} :
    OwnsPtr (up (Zig.pts p a x)) (errPayloadPtr T p) (Enc.size T) :=
  OwnsPtr.pts_add (errUnion_bounds _ _).2.1

/-- The error code of an error union at `p` (inside it by the layout). -/
theorem OwnsPtr.errCode {x : Except ErrName T} :
    OwnsPtr (up (Zig.pts p a x)) (p.add (errUnionOffsets (Enc.size T) (Enc.align T)).1) 2 :=
  OwnsPtr.pts_add (errUnion_bounds _ _).1

attribute [fsym_provider] OwnsPtr.region_in OwnsPtr.errPayload OwnsPtr.errCode

end Thread

/-! ## Read-only fields -/

section Const

variable {p : Ptr} {φ : Nat → Array Byte → Prop} {P : FAssn}

/-- **A part of known `const` bytes**: the `n` bytes from byte `o` on. -/
theorem ConstAt.add {o n : Nat} (h : ConstAt p φ P) (hn : 0 < n)
    (hfit : ∀ A bs, φ A bs → o + n ≤ bs.size) :
    ConstAt (p.add o) (fun A bs' => 0 ≤ p.off ∧ ∃ bs, φ A bs ∧ bs' = bs.extract o (o + n)) P :=
  fun m r rF hh hp => by
    obtain ⟨b, blk, bs, hpb, hblk, hk, hl, h0, -, hφ, hx⟩ := h m r rF hh hp
    have hf := hfit _ _ hφ
    have hoff : (p.add o).off.toNat = p.off.toNat + o := by simp [Ptr.add]; omega
    refine ⟨b, blk, bs.extract o (o + n), by simpa [Ptr.add] using hpb, hblk, hk, hl,
      by simp [Ptr.add]; omega, by simp; omega, ⟨h0, bs, hφ, rfl⟩, fun i hi => ?_⟩
    simp only [Array.size_extract] at hi
    rw [hoff, Nat.add_assoc, hx (o + i) (by omega)]
    simp [Array.getElem_extract]

/-- **Load of a read-only field in a thread**: a `U` at byte `o` of a `const` typed value `s`,
where every byte string of `s` holds `v`; the knowledge stays. -/
theorem FTTotalTriple.cfield_loadAt {T U : Type} [Enc T] [Enc U] {a b o : Nat} {s : T} {v : U}
    (hn : 0 < Enc.size U) (hb : b ∣ a) (ho : b ∣ o) (hfit : o + Enc.size U ≤ Enc.size T)
    (hv : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (bs.extract o (o + Enc.size U)) = pure v) :
    FTTotalTriple (cpts p a s) (Zig.load U b (p.add o)) (fun x => ⟪x = v⟫ ⋆ cpts p a s) :=
  FTTotalTriple.load_const ((ConstAt.cpts (by omega)).add hn fun _ _ h => by omega)
    fun A _ ⟨h0, bs, ⟨ha, hs, hd⟩, e⟩ => by
      subst e
      refine ⟨?_, by simp; omega, hv bs hs hd⟩
      have hoff : (p.add o).off.toNat = p.off.toNat + o := by simp [Ptr.add]; omega
      rw [hoff, ← Nat.add_assoc]
      exact mod_add_dvd ha hb ho

/-- **Load of a read-only field** (`FTTotalTriple.cfield_loadAt`). -/
theorem FTotalTriple.cfield_loadAt {T U : Type} [Enc T] [Enc U] {a b o : Nat} {s : T} {v : U}
    (hn : 0 < Enc.size U) (hb : b ∣ a) (ho : b ∣ o) (hfit : o + Enc.size U ≤ Enc.size T)
    (hv : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (bs.extract o (o + Enc.size U)) = pure v) :
    FTotalTriple (cpts p a s) (Zig.load U b (p.add o)) (fun x => ⟪x = v⟫ ⋆ cpts p a s) :=
  (FTTotalTriple.cfield_loadAt hn hb ho hfit hv).toFTotalTriple

/-- `FTTotalTriple.cfield_loadAt` at the offset `k` of generated code. -/
theorem FTTotalTriple.cfield_load {T U : Type} [Enc T] [Enc U] {a b : Nat} {k : Int} {s : T}
    {v : U} (hn : 0 < Enc.size U) (hb : b ∣ a) (h0 : 0 ≤ k) (ho : b ∣ k.toNat)
    (hfit : k.toNat + Enc.size U ≤ Enc.size T)
    (hv : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (bs.extract k.toNat (k.toNat + Enc.size U)) = pure v) :
    FTTotalTriple (cpts p a s) (Zig.load U b (p.add k)) (fun x => ⟪x = v⟫ ⋆ cpts p a s) := by
  have t := FTTotalTriple.cfield_loadAt (p := p) hn hb ho hfit hv
  rwa [Int.toNat_of_nonneg h0] at t

/-- `cfield_loadAt` at the offset `k` of generated code. -/
theorem FTotalTriple.cfield_load {T U : Type} [Enc T] [Enc U] {a b : Nat} {k : Int} {s : T}
    {v : U} (hn : 0 < Enc.size U) (hb : b ∣ a) (h0 : 0 ≤ k) (ho : b ∣ k.toNat)
    (hfit : k.toNat + Enc.size U ≤ Enc.size T)
    (hv : ∀ bs : Array Byte, bs.size = Enc.size T → Enc.decode bs = pure s →
      Enc.decode (bs.extract k.toNat (k.toNat + Enc.size U)) = pure v) :
    FTotalTriple (cpts p a s) (Zig.load U b (p.add k)) (fun x => ⟪x = v⟫ ⋆ cpts p a s) :=
  (FTTotalTriple.cfield_load hn hb h0 ho hfit hv).toFTotalTriple

end Const

/-! ## A `bool` field of the translation's encoding -/

/-- The encoding of a client struct's `bool` field: the translation's `bool` dictionary (Zig up
to 0.16.0 `boolEncLoose`, `store i1`, as `BoolEnc.loose` in `Sync/StructRest.lean`; Zig 0.17 the
registered `Enc Bool`), which reads back as stored (`LawfulEnc`) and has one byte. A client
protocol and its code structure take the struct's `bool` encoding from its layout, so one proof
covers every version's translation. -/
structure BoolEnc where
  enc : Enc Bool
  [lawful : @LawfulEnc Bool enc]
  size_eq : enc.size = 1

-- (`fsym`'s side conditions on the encoding's size, `0 < Enc.size Bool`, by its arithmetic)
attribute [instance] BoolEnc.lawful
attribute [fsym_arith] BoolEnc.size_eq

namespace BoolEnc

/-- Zig 0.17's `bool` (`store i8` of the zero extension): the registered `Enc Bool`. -/
def std : BoolEnc := ⟨inferInstance, rfl⟩

/-- A `bool`'s bytes in the encoding: one byte. -/
theorem size_encode (eb : BoolEnc) (b : Bool) : (eb.enc.encode b).size = 1 :=
  (@LawfulEnc.size_encode Bool eb.enc _ b).trans eb.size_eq

end BoolEnc

end
end Zig
