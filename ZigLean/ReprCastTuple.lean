import ZigLean.ReprCast
import ZigLean.Mem.Tuple

/-!
# Representation casts: lawful tuple dictionaries

A tuple's dictionary (`Zig.Enc.tupleCons`/`tupleLast`, `ZigLean/Mem/Tuple.lean`) reads back what
it writes when each field's dictionary does, each field lies inside the tuple and the fields do
not overlap. Overlap is stated through `Enc.Ignores`: the fields after the first (`rest`) decode
without reading the first field's bytes. `Enc.tupleLast_ignores` and `Enc.tupleCons_ignores`
discharge it from the offsets alone, one disjointness fact per pair of fields, so a concrete
tuple's lawfulness is arithmetic on the exporter's offsets (`Air2Lean/Check.lean`'s
`checkFieldRanges` checks the same ranges). With it `reprCast_roundtrip` applies to tuple items
(`reprCast_tuples_u64`). Padding needs no condition: it is undefined in the image and no field
reads it. Proof-only, like `ZigLean/ReprCast.lean` (`docs/aggregate-casts.md`).
-/

namespace Zig

/-- `e`'s decode does not read the `n` bytes at offset `o` of its image: writing any `n` bytes
there leaves the decoded result unchanged. -/
def Enc.Ignores {α : Type} (e : Enc α) (o n : Nat) : Prop :=
  ∀ bs x : Array Byte, bs.size = e.size → x.size = n → o + n ≤ bs.size →
    e.decode (writeBytes bs o x) = e.decode bs

/-- Reading a field's range ignores a write to a disjoint range. -/
private theorem decodeAt_writeBytes_disjoint {α : Type} (enc : Enc α) {bs x : Array Byte}
    {off o : Nat} (h : off + enc.size ≤ bs.size) (hx : o + x.size ≤ bs.size)
    (hd : o + x.size ≤ off ∨ off + enc.size ≤ o) :
    @Enc.decodeAt _ enc (writeBytes bs o x) off = @Enc.decodeAt _ enc bs off := by
  unfold Enc.decodeAt
  rw [extract_writeBytes_disjoint bs o x off _ hx h hd]

/-- The last field reads only its own bytes. -/
theorem Enc.tupleLast_ignores {α : Type} {size align off o n : Nat} (enc : Enc α)
    (h : off + enc.size ≤ size) (hd : o + n ≤ off ∨ off + enc.size ≤ o) :
    (Enc.tupleLast size align off enc).Ignores o n := by
  intro bs x hs hx hb
  have hs' : bs.size = size := hs
  subst hx
  exact decodeAt_writeBytes_disjoint enc (by omega) hb hd

/-- A field before `rest` reads only its own bytes and what `rest` reads. -/
theorem Enc.tupleCons_ignores {α β : Type} {off o n : Nat} (enc : Enc α) (rest : Enc β)
    (hr : rest.Ignores o n) (h : off + enc.size ≤ rest.size)
    (hd : o + n ≤ off ∨ off + enc.size ≤ o) :
    (Enc.tupleCons off enc rest).Ignores o n := by
  intro bs x hs hx hb
  have hs' : bs.size = rest.size := hs
  show (do pure ((← @Enc.decodeAt _ enc (writeBytes bs o x) off),
      (← rest.decode (writeBytes bs o x))) : Result (α × β)) =
    (do pure ((← @Enc.decodeAt _ enc bs off), (← rest.decode bs)))
  rw [decodeAt_writeBytes_disjoint enc (by omega) (by omega) (by subst hx; exact hd),
    hr bs x hs' hx hb]

/-- The last field of a tuple: lawful when the field is and lies inside the tuple. -/
theorem Enc.tupleLast_lawful {α : Type} {size align off : Nat} (enc : Enc α)
    [hl : @LawfulEnc α enc] (h : off + enc.size ≤ size) :
    @LawfulEnc α (Enc.tupleLast size align off enc) :=
  @LawfulEnc.mk α (Enc.tupleLast size align off enc)
    (fun v => by
      have hv := @LawfulEnc.size_encode α enc hl v
      show (Enc.fields size [(off, enc.encode v)]).size = size
      simp only [Enc.fields, List.foldl_cons, List.foldl_nil]
      rw [writeBytes_size _ _ _ (by simp only [Array.size_replicate]; omega)]
      simp)
    (fun v => by
      have hv := @LawfulEnc.size_encode α enc hl v
      show @Enc.decodeAt _ enc (Enc.fields size [(off, enc.encode v)]) off = pure v
      simp only [Enc.fields, List.foldl_cons, List.foldl_nil, Enc.decodeAt]
      have hx := extract_writeBytes (Array.replicate size Byte.undef) off (enc.encode v)
        (by simp only [Array.size_replicate]; omega)
      rw [hv] at hx
      rw [hx]
      exact @LawfulEnc.decode_encode α enc hl v)

/-- A field before `rest`: lawful when both are, the field lies inside the tuple and `rest` does
not read its bytes (`Enc.tupleCons_ignores`, `Enc.tupleLast_ignores`). -/
theorem Enc.tupleCons_lawful {α β : Type} {off : Nat} (enc : Enc α) (rest : Enc β)
    [ha : @LawfulEnc α enc] [hb : @LawfulEnc β rest] (h : off + enc.size ≤ rest.size)
    (hr : rest.Ignores off enc.size) :
    @LawfulEnc (α × β) (Enc.tupleCons off enc rest) :=
  @LawfulEnc.mk (α × β) (Enc.tupleCons off enc rest)
    (fun p => by
      have hv := @LawfulEnc.size_encode α enc ha p.1
      have hw := @LawfulEnc.size_encode β rest hb p.2
      show (writeBytes (rest.encode p.2) off (enc.encode p.1)).size = rest.size
      rw [writeBytes_size _ _ _ (by omega), hw])
    (fun p => by
      have hv := @LawfulEnc.size_encode α enc ha p.1
      have hw := @LawfulEnc.size_encode β rest hb p.2
      show (do pure ((← @Enc.decodeAt _ enc (writeBytes (rest.encode p.2) off (enc.encode p.1)) off),
        (← rest.decode (writeBytes (rest.encode p.2) off (enc.encode p.1)))) : Result (α × β)) =
        pure p
      have hx := extract_writeBytes (rest.encode p.2) off (enc.encode p.1) (by omega)
      rw [hv] at hx
      rw [hr _ _ hw hv (by omega), @LawfulEnc.decode_encode β rest hb p.2]
      simp only [Enc.decodeAt, hx, @LawfulEnc.decode_encode α enc ha p.1]
      rfl)

/-! ## A concrete case -/

/-- The dictionary of `struct { u8, u8, u16 }` at its offsets 0, 1, 2 (4 bytes, no padding). -/
@[instance_reducible] def tupleU8U8U16 : Enc (BitVec 8 × BitVec 8 × BitVec 16) :=
  Enc.tupleCons 0 inferInstance (Enc.tupleCons 1 inferInstance (Enc.tupleLast 4 2 2 inferInstance))

/-- It is lawful by the generic rules: each field inside the tuple, the ranges disjoint. -/
theorem tupleU8U8U16_lawful : @LawfulEnc _ tupleU8U8U16 :=
  haveI : @LawfulEnc (BitVec 16) (Enc.tupleLast 4 2 2 inferInstance) :=
    Enc.tupleLast_lawful _ (by decide)
  haveI : @LawfulEnc _ (Enc.tupleCons 1 inferInstance (Enc.tupleLast 4 2 2 inferInstance) :
      Enc (BitVec 8 × BitVec 16)) :=
    Enc.tupleCons_lawful _ _ (by decide) (Enc.tupleLast_ignores _ (by decide) (by decide))
  Enc.tupleCons_lawful _ _ (by decide)
    (Enc.tupleCons_ignores _ _ (Enc.tupleLast_ignores _ (by decide) (by decide)) (by decide)
      (by decide))

/-- No padding: `[2]struct { u8, u8, u16 } ↔ u64` round-trips (`reprCast_roundtrip`). -/
theorem reprCast_tuples_u64 :
    letI := tupleU8U8U16
    reprCast (BitVec 64) (#v[(0x11, 0x22, 0x4433), (0x55, 0x66, 0x8877)] :
        Vector (BitVec 8 × BitVec 8 × BitVec 16) 2) = pure 0x8877665544332211 ∧
      reprCast (Vector (BitVec 8 × BitVec 8 × BitVec 16) 2) (0x8877665544332211 : BitVec 64) =
        pure #v[(0x11, 0x22, 0x4433), (0x55, 0x66, 0x8877)] :=
  letI := tupleU8U8U16
  haveI := tupleU8U8U16_lawful
  haveI := lawfulEnc_vector (α := BitVec 8 × BitVec 8 × BitVec 16) 2
  haveI := lawfulEnc_bitVec 64
  reprCast_roundtrip (by decide +kernel)

end Zig
