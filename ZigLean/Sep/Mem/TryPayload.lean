import ZigLean.Sep.Mem.Try
import ZigLean.Sep.Mem.Arr

/-!
# The payload of an owned container as a cell of its own (L04)

An owned error union that holds a payload is one atom, `up (pts q a (.ok x))`, and an owned
optional `up (pts q a (some x))`. The rules of `Mem/Try.lean` and `Mem/Typed.lean` read and write
the payload through the payload pointer at the payload's own type. A program may also access it at
another element type (`@ptrCast(&(try cell.*))` to `*[4]u8` for a `u32` payload) or pass its address
to a function that owns a plain `*u32`: both need the payload as an owned cell of its own, at which
the rules for a typed cell apply (`Mem/EncViews.lean` for the other element types).

Stated once for a part `V` at byte `o` of a `T` whose other bytes say "this constructor":

* `PartOf T V o mk`: bytes that decode to `mk x` hold `x` at `o`, and stay a `mk _` when bytes of any
  `y` are written there;
* `part_split`: `mk x` is the part's cell and the rest of its bytes (`partRest`), for every
  alignment `a'` of the part that divides `T`'s and the offset;
* `part_join`: the part's cell holding any `y` and the rest are `mk y` again (the labels of the
  pieces are read from the memory, as `StructLayout.join` does).

The instances are registered views (`@[fsym_view]`), so `fsym` splits such a container when it needs
a typed atom inside it and joins it when the container is wanted again: `errPayload_split`/`_join`
(every payload type; `errPayloadPtr`, `errUnionOffsets`: the default 16-bit error code, a union under
another `--error-limit`, `errPayloadPtrW`, has no such view yet) and `optPayload_split`/`_join` (every
payload type with `PrefixDecode`, which the encodings of the model and of generated code have; not
`?*T` and `?[]T`, whose null is a payload byte pattern). Proof-only: not reachable from
`ZigLean.lean`.
-/

namespace Zig

open Assn

section

open FAssn

/-! ## A part whose other bytes fix the constructor -/

/-- **`V` is the part at byte `o` of a `T` of the form `mk _`**: its bytes decode to the `x` of
`mk x`, and bytes of any `y` written there make `mk y`. The rest of `T` is never empty. -/
structure PartOf (T V : Type) [Enc T] [Enc V] (o : Nat) (mk : V → T) : Prop where
  fit : o + Enc.size V ≤ Enc.size T
  lt : Enc.size V < Enc.size T
  get_dec : ∀ {bs : Array Byte} {x : V}, bs.size = Enc.size T → Enc.decode bs = pure (mk x) →
    Enc.decode (bs.extract o (o + Enc.size V)) = pure x
  set_dec : ∀ {bs cs : Array Byte} {x y : V}, bs.size = Enc.size T → Enc.decode bs = pure (mk x) →
    cs.size = Enc.size V → Enc.decode cs = pure y → Enc.decode (writeBytes bs o cs) = pure (mk y)

section Part

variable {T V : Type} [Enc T] [Enc V] {o : Nat} {mk : V → T} {q : Ptr} {a : Nat}

/-- Owned bytes `bs` at `p`, of a block that is not a `const` global and whose address puts
`q` at a multiple of `a`: a piece of the value at `q` of alignment `a`. -/
def pieceOf (q : Ptr) (a : Nat) (p : Ptr) (bs : Array Byte) : Assn := fun h =>
  ∃ A S K, ((A + q.off.toNat) % a = 0 ∧ K ≠ .constGlobal) ∧ Zig.bytesAt p A S K bs h

theorem SizeFree.pieceOf (q : Ptr) (a : Nat) (p : Ptr) (bs : Array Byte) :
    SizeFree (fun _ => none) (pieceOf q a p bs) :=
  SizeFree.bytesAt_ex (p := p) (bs := bs)
    (φ := fun A _ K => (A + q.off.toNat) % a = 0 ∧ K ≠ .constGlobal)
    (fun _ _ K _ _ ⟨h1, h2⟩ hk => ⟨h1, fun e => h2 (by subst e; cases K <;> simp_all [BlockKind.norm])⟩)

/-- **The rest of a `mk _`** at `q` (alignment `a`) beside its part at `o`: the bytes before the
part and after it, of some bytes `bs` that decode to a `mk x₀`. The part's bytes of `bs` are not
owned here (any content). -/
def partRest (mk : V → T) (o : Nat) (q : Ptr) (a : Nat) : Assn :=
  Assn.ex fun bs : Array Byte =>
    Assn.lift (bs.size = Enc.size T ∧ ∃ x₀, Enc.decode bs = pure (mk x₀)) ∗
      (pieceOf q a q (bs.extract 0 o) ∗
        pieceOf q a (q.add ((o + Enc.size V : Nat) : Int)) (bs.extract (o + Enc.size V) bs.size))

theorem SizeFree.partRest : SizeFree (fun _ => none) (partRest mk o q a) :=
  SizeFree.ex fun _ => SizeFree.sep SizeFree.lift
    (SizeFree.sep (SizeFree.pieceOf _ _ _ _) (SizeFree.pieceOf _ _ _ _))

/-- **An owned `mk x` as its part's cell and the rest**: the part's `pts` at an alignment `a'` that
divides `T`'s and the part's offset. -/
theorem part_split (hP : PartOf T V o mk) {x : V} {a' : Nat} (ha : a' ∣ a) (ho : a' ∣ o) :
    EUpd (up (pts q a (mk x))) (up (pts (q.add (o : Int)) a' x) ⋆ up (partRest mk o q a)) :=
  EUpd.of_imp fun r hr => by
    obtain ⟨A, S, K, bs, ⟨hA, hs, hv, hK⟩, hb⟩ := FTotalTriple.up_pts_iff_bytesAt.mp hr
    have hfit := hP.fit
    have h0 : 0 ≤ q.off := by obtain ⟨_, _, h0, _⟩ := hb.1; exact h0
    -- the bytes: before the part, the part, after it
    have e1 : (bs.extract o bs.size).extract 0 (Enc.size V) = bs.extract o (o + Enc.size V) := by
      simp only [Array.extract_extract]; congr 1 <;> omega
    have e2 : (bs.extract o bs.size).extract (Enc.size V) (bs.extract o bs.size).size =
        bs.extract (o + Enc.size V) bs.size := by
      simp only [Array.extract_extract, Array.size_extract]; congr 1 <;> omega
    have hall : (Zig.bytesAt q A S K (bs.extract 0 o) ∗
        (Zig.bytesAt (q.add (o : Int)) A S K (bs.extract o (o + Enc.size V)) ∗
          Zig.bytesAt (q.add ((o + Enc.size V : Nat) : Int)) A S K
            (bs.extract (o + Enc.size V) bs.size))) r.heap.erase :=
      Zig.Assn.sep_mono (fun _ h => h) (fun _ h => by
          have t := Zig.bytesAt_split h (k := Enc.size V) (by simp only [Array.size_extract]; omega)
          rwa [e1, e2, Ptr.add_add, ← Int.natCast_add] at t)
        (Zig.bytesAt_split hb.1 (k := o) (by omega))
    -- the part first, then the rest
    have hre := Zig.Assn.sep_assoc (Zig.Assn.sep_mono (fun _ h => Zig.Assn.sep_comm h) (fun _ h => h)
      (Zig.Assn.sep_assoc' hall))
    refine up_sep ⟨Zig.Assn.sep_mono (fun _ h => ?_) (fun _ h => ?_) hre, hb.2⟩
    · have e : (q.add (o : Int)).off.toNat = q.off.toNat + o := by simp only [Ptr.add]; omega
      refine ⟨A, S, K, _, ?_, ?_, hP.get_dec hs hv, h, hK⟩
      · show (A + (q.add (o : Int)).off.toNat) % a' = 0
        rw [e, ← Nat.add_assoc]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero hA)) ho)
      · simp only [Array.size_extract]; omega
    · exact ⟨bs, Zig.Assn.sep_lift.mpr ⟨⟨hs, x, hv⟩, Zig.Assn.sep_mono (fun _ h' => ⟨A, S, K, ⟨hA, hK⟩, h'⟩)
        (fun _ h' => ⟨A, S, K, ⟨hA, hK⟩, h'⟩) h⟩⟩

/-- **The part's cell and the rest are the whole again**, holding the cell's value `y` (a write
through the part's cell at any type is a write of the whole's part). The pieces' labels are read
from the memory; the whole's alignment from the rest's bytes. -/
theorem part_join (hP : PartOf T V o mk) {y : V} {a' : Nat} :
    EUpd (up (pts (q.add (o : Int)) a' y) ⋆ up (partRest mk o q a)) (up (pts q a (mk y))) :=
  EUpd.trans (EUpd.of_imp fun _ => sep_up)
    (EUpd.up_of_heap (SizeFree.sep (SizeFree.pts _ _ _) SizeFree.partRest)
      fun m _ hF hm hp => by
        obtain ⟨h1, _, hd, rfl, ⟨A1, S1, K1, ys, -, hys, hy, hb1, -⟩, ⟨bs, hrest⟩⟩ := hp
        obtain ⟨⟨hs, x₀, hx₀⟩, h2, h3, hd23, rfl, ⟨A2, S2, K2, ⟨hA2, hK2⟩, hb2⟩,
          ⟨A3, S3, K3, ⟨hA3, hK3⟩, hb3⟩⟩ := Zig.Assn.sep_lift.mp hrest
        have hfit := hP.fit
        have hlt := hP.lt
        obtain ⟨b, hqb, h0, -⟩ := id hb2
        have hpb1 : (q.add (o : Int)).block = some b := by simpa [Ptr.add] using hqb
        have hpb3 : (q.add ((o + Enc.size V : Nat) : Int)).block = some b := by
          simpa [Ptr.add] using hqb
        -- each piece's part of the memory's heap
        have hmA : m.heap = h1 ∪ ((h2 ∪ h3) ∪ hF) := by
          rw [hm, Heap.union_assoc h1 (h2 ∪ h3) hF]
        have hmB : m.heap = (h2 ∪ h3) ∪ (h1 ∪ hF) := by
          rw [hm, Heap.union_comm hd, Heap.union_assoc (h2 ∪ h3) h1 hF]
        have hm2 : m.heap = h2 ∪ (h3 ∪ (h1 ∪ hF)) := by
          rw [hmB, Heap.union_assoc h2 h3 (h1 ∪ hF)]
        have hm3 : m.heap = h3 ∪ (h2 ∪ (h1 ∪ hF)) := by
          rw [hmB, Heap.union_comm hd23, Heap.union_assoc h3 h2 (h1 ∪ hF)]
        -- the block, its labels and the alignment from a piece of the rest that is not empty
        obtain ⟨blk, hblk, hAl, hKk⟩ : ∃ blk, m.blocks[b]? = some blk ∧
            (blk.addr + q.off.toNat) % a = 0 ∧ blk.kind ≠ .constGlobal := by
          by_cases hpos : 0 < o
          · have hn : 0 < (bs.extract 0 o).size := by simp only [Array.size_extract]; omega
            obtain ⟨blk, hblk, -⟩ := Mem.heap_some (Zig.bytesAt_cell hb2 hm2 hqb (j := 0) hn)
            obtain ⟨rfl, -, rfl⟩ := Zig.bytesAt_metadata hb2 hm2 hqb hblk hn
            exact ⟨_, hblk, hA2, hK2⟩
          · have hn : 0 < (bs.extract (o + Enc.size V) bs.size).size := by
              simp only [Array.size_extract]; omega
            obtain ⟨blk, hblk, -⟩ := Mem.heap_some (Zig.bytesAt_cell hb3 hm3 hpb3 (j := 0) hn)
            obtain ⟨rfl, -, rfl⟩ := Zig.bytesAt_metadata hb3 hm3 hpb3 hblk hn
            exact ⟨_, hblk, hA3, hK3⟩
        have hb1' := Zig.bytesAt_retag_of_heap hb1 hmA hpb1 hblk
        have hb2' := Zig.bytesAt_retag_of_heap hb2 hm2 hqb hblk
        have hb3' := Zig.bytesAt_retag_of_heap hb3 hm3 hpb3 hblk
        -- the whole's bytes: the rest's with the part's written in
        have hA : (bs.extract 0 o).size = o := by simp only [Array.size_extract]; omega
        have hAy : (bs.extract 0 o ++ ys).size = o + Enc.size V := by
          rw [Array.size_append, hA, hys]
        have hw : writeBytes bs o ys =
            bs.extract 0 o ++ ys ++ bs.extract (o + Enc.size V) bs.size := by
          rw [writeBytes_eq, hys]
        -- the pieces in address order: before the part, the part, after it
        have hX : (Zig.bytesAt (q.add (o : Int)) blk.addr blk.bytes.size blk.kind ys ∗
            (Zig.bytesAt q blk.addr blk.bytes.size blk.kind (bs.extract 0 o) ∗
              Zig.bytesAt (q.add ((o + Enc.size V : Nat) : Int)) blk.addr blk.bytes.size blk.kind
                (bs.extract (o + Enc.size V) bs.size))) (h1 ∪ (h2 ∪ h3)) :=
          ⟨h1, h2 ∪ h3, hd, rfl, hb1', h2, h3, hd23, rfl, hb2', hb3'⟩
        have hY := Zig.Assn.sep_assoc' (Zig.Assn.sep_mono (fun _ h => h) (fun _ h => Zig.Assn.sep_comm h)
          (Zig.Assn.sep_assoc (Zig.Assn.sep_comm hX)))
        have hZ : (Zig.bytesAt q blk.addr blk.bytes.size blk.kind (bs.extract 0 o ++ ys) ∗
            Zig.bytesAt (q.add ((o + Enc.size V : Nat) : Int)) blk.addr blk.bytes.size blk.kind
              (bs.extract (o + Enc.size V) bs.size)) (h1 ∪ (h2 ∪ h3)) :=
          Zig.Assn.sep_mono (fun _ h => Zig.bytesAt_append (by rw [hA]; exact h)) (fun _ h => h) hY
        exact ⟨blk.addr, blk.bytes.size, blk.kind, writeBytes bs o ys, hAl,
          (writeBytes_size _ _ _ (by omega)).trans hs, hP.set_dec hs hx₀ hys hy,
          by rw [hw]; exact Zig.bytesAt_append (by rw [hAy]; exact hZ), hKk⟩)

end Part

/-! ## The payload of an error union -/

section ErrUnion

variable {α : Type} [Enc α] {q : Ptr} {a : Nat}

/-- Bytes whose error code is 0 and whose payload bytes decode to `y` are the union `.ok y`
(its decoding reads no other byte). -/
theorem errUnion_decode_of_parts {bs : Array Byte} {y : α}
    (hc : errOfBytes (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).1
        ((errUnionOffsets (Enc.size α) (Enc.align α)).1 + 2)) = pure none)
    (hp : (Enc.decode (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).2
        ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α)) : Result α) = pure y) :
    (Enc.decode bs : Result (Except ErrName α)) = pure (.ok y) := by
  simp only [Enc.decode]
  generalize errUnionOffsets (Enc.size α) (Enc.align α) = r at hc hp ⊢
  obtain ⟨eo, po⟩ := r
  simp only at hc hp ⊢
  rw [hc, hp]
  rfl

/-- The payload of an error union `.ok _`. -/
theorem errPayload_part : PartOf (Except ErrName α) α (errUnionOffsets (Enc.size α) (Enc.align α)).2
    Except.ok := by
  obtain ⟨hB1, hB2, hBd⟩ := errUnion_bounds (Enc.size α) (Enc.align α)
  have hN : Enc.size (Except ErrName α) = errUnionSize (Enc.size α) (Enc.align α) := rfl
  refine ⟨by omega, by omega, fun _ hd => (errUnion_decode_ok hd).2, fun {bs cs x y} hs hd hc hv => ?_⟩
  refine errUnion_decode_of_parts ?_ ?_
  · rw [extract_writeBytes_disjoint bs (errUnionOffsets (Enc.size α) (Enc.align α)).2 cs
      (errUnionOffsets (Enc.size α) (Enc.align α)).1 2 (by omega) (by omega) (by omega)]
    exact (errUnion_decode_ok hd).1
  · have t := extract_writeBytes bs (errUnionOffsets (Enc.size α) (Enc.align α)).2 cs (by omega)
    rw [hc] at t
    rw [t]; exact hv

/-- **The rest of an error union `.ok _`** beside its payload: the bytes before the payload and
after it, whose error code is 0. -/
abbrev errOkRest (α : Type) [Enc α] (q : Ptr) (a : Nat) : Assn :=
  partRest (T := Except ErrName α) (V := α) Except.ok
    (errUnionOffsets (Enc.size α) (Enc.align α)).2 q a

/-- **The payload of an owned union `.ok x` as a cell of its own**: its `pts` at the payload
pointer, at an alignment `a'` that divides the union's and the payload's offset, and the rest of
the union's bytes (`errOkRest`). -/
@[fsym_view] theorem errPayload_split {x : α} {a' : Nat} (ha : a' ∣ a)
    (hpo : a' ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).2) :
    EUpd (up (pts q a (Except.ok x : Except ErrName α)))
      (up (pts (errPayloadPtr α q) a' x) ⋆ up (errOkRest α q a)) :=
  part_split errPayload_part ha hpo

/-- **A payload cell and the rest of its union are the union**, holding the cell's value `y`. -/
@[fsym_view] theorem errPayload_join {y : α} {a' : Nat} :
    EUpd (up (pts (errPayloadPtr α q) a' y) ⋆ up (errOkRest α q a))
      (up (pts q a (Except.ok y : Except ErrName α))) :=
  part_join errPayload_part

end ErrUnion

/-! ## The payload of an optional -/

section Optional

variable {α : Type} [Enc α] [PrefixDecode α] {q : Ptr} {a : Nat}

/-- The payload of an optional `some _` (`?T` for a `T` that is not a pointer or a slice: its
encoding is the payload at byte 0 and a flag). -/
theorem optPayload_part : PartOf (Option α) α 0 some := by
  have hlt : Enc.size α < Enc.size (Option α) := opt_size_lt
  refine ⟨by omega, hlt, fun {bs x} hs hd => ?_, fun {bs cs x y} hs hd hc hv => ?_⟩
  · rw [Nat.zero_add, ← PrefixDecode.decode_prefix bs (by omega)]
    exact (opt_decode hd).2 x rfl
  · have hw : (writeBytes bs 0 cs).size = bs.size := writeBytes_size _ _ _ (by omega)
    refine opt_decode_of (by omega) ?_ ?_
    · have e := extract_writeBytes_disjoint bs 0 cs (Enc.size α) 1 (by omega) (by omega) (by omega)
      rw [getElem?_flag e (by omega) (by omega)]
      simpa using (opt_decode hd).1
    · have t := extract_writeBytes bs 0 cs (by omega)
      rw [hc, Nat.zero_add] at t
      rw [t]; exact hv

/-- **The payload of an owned optional `some x` as a cell of its own**, at the optional's address
(`optional_payload_ptr`), and the rest: the flag and the padding. -/
@[fsym_view] theorem optPayload_split {x : α} {a' : Nat} (ha : a' ∣ a) :
    EUpd (up (pts q a (some x))) (up (pts q a' x) ⋆ up (partRest (T := Option α) some 0 q a)) := by
  have t := part_split (q := q) (x := x) optPayload_part ha (Nat.dvd_zero a')
  rwa [Int.natCast_zero, Ptr.add_zero] at t

/-- **A payload cell and the rest of its optional are the optional**, holding the cell's value. -/
@[fsym_view] theorem optPayload_join {y : α} {a' : Nat} :
    EUpd (up (pts q a' y) ⋆ up (partRest (T := Option α) some 0 q a)) (up (pts q a (some y))) := by
  have t := part_join (q := q) (a := a) (a' := a') (y := y) (optPayload_part (α := α))
  rwa [Int.natCast_zero, Ptr.add_zero] at t

end Optional

end
end Zig
