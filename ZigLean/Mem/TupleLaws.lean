import ZigLean.Mem.Lemmas
import ZigLean.Mem.Tuple

/-!
# Lawful tuple dictionaries

A tuple's dictionary (`Zig.Enc.tupleCons`/`tupleLast`, `ZigLean/Mem/Tuple.lean`) reads back what
it writes when each field's dictionary does, each field lies inside the tuple and the fields do
not overlap. This holds for every tuple the translator admits in memory, at every Zig version: the
tuple rule (`Air2Lean/Check.lean`'s `tupleLayoutError?`, `docs/aggregate-casts.md` §Tuples in
memory) puts the fields with storage one after the other in declaration order, so they are inside
the tuple and disjoint, and a field without storage (zero bits) has an empty range.

Overlap is stated through `Enc.Ignores`: the fields after the first (`rest`) decode without
reading the first field's bytes. Two ways discharge it from the offsets alone:

* pairwise: `Enc.tupleLast_ignores` and `Enc.tupleCons_ignores`, one disjointness fact per pair
  of fields;
* by ranges: `Enc.ReadsOnly e rs` says `e` reads only the byte ranges `rs`, which each level adds
  its field's range to (`Enc.tupleLast_readsOnly`, `Enc.tupleCons_readsOnly`). A level is then
  lawful by one Boolean check of its field against the ranges after it (`Enc.tupleCons_lawful_of`),
  which `decide` closes on the exporter's offsets: one obligation per field.

Padding needs no condition: it is undefined in the image and no field reads it.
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
not read its bytes (`Enc.tupleCons_ignores`, `Enc.tupleLast_ignores`, `Enc.ReadsOnly.ignores`). -/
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

/-! ## By ranges: one check per field -/

/-- The range `(o, n)` misses each range of `rs` (offset, length). -/
def rangesMiss (o n : Nat) (rs : List (Nat × Nat)) : Bool :=
  rs.all fun r => o + n ≤ r.1 || r.1 + r.2 ≤ o

/-- `e` reads only the byte ranges `rs` (offset, length) of its image: it ignores a write to any
range that misses them all. -/
def Enc.ReadsOnly {α : Type} (e : Enc α) (rs : List (Nat × Nat)) : Prop :=
  ∀ o n, rangesMiss o n rs = true → e.Ignores o n

theorem rangesMiss_cons {o n : Nat} {r : Nat × Nat} {rs : List (Nat × Nat)} :
    rangesMiss o n (r :: rs) = true ↔ (o + n ≤ r.1 ∨ r.1 + r.2 ≤ o) ∧ rangesMiss o n rs = true := by
  simp [rangesMiss]

/-- The last field reads its own range. -/
theorem Enc.tupleLast_readsOnly {α : Type} {size align off : Nat} (enc : Enc α)
    (h : off + enc.size ≤ size) :
    (Enc.tupleLast size align off enc).ReadsOnly [(off, enc.size)] := by
  intro o n hm
  obtain ⟨hd, -⟩ := rangesMiss_cons.mp hm
  exact Enc.tupleLast_ignores enc h hd

/-- A field before `rest` adds its range to `rest`'s. -/
theorem Enc.tupleCons_readsOnly {α β : Type} {off : Nat} {rs : List (Nat × Nat)} (enc : Enc α)
    (rest : Enc β) (hr : rest.ReadsOnly rs) (h : off + enc.size ≤ rest.size) :
    (Enc.tupleCons off enc rest).ReadsOnly ((off, enc.size) :: rs) := by
  intro o n hm
  obtain ⟨hd, hm⟩ := rangesMiss_cons.mp hm
  exact Enc.tupleCons_ignores enc rest (hr o n hm) h hd

/-- A field before `rest`, which reads only `rs`: lawful when both are, the field lies inside the
tuple and its range misses `rs` (a Boolean fact on the offsets). -/
theorem Enc.tupleCons_lawful_of {α β : Type} {off : Nat} {rs : List (Nat × Nat)} (enc : Enc α)
    (rest : Enc β) [@LawfulEnc α enc] [@LawfulEnc β rest] (hr : rest.ReadsOnly rs)
    (h : off + enc.size ≤ rest.size) (hm : rangesMiss off enc.size rs = true) :
    @LawfulEnc (α × β) (Enc.tupleCons off enc rest) :=
  Enc.tupleCons_lawful enc rest h (hr _ _ hm)

end Zig
