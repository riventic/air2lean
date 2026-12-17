import ZigLean.Sep.Full.Try
import ZigLean.Sep.Full.Arr

/-!
# The payload of an owned error union as a cell of its own (L04)

An owned error union that holds a payload is one atom, `up (pts q a (.ok x))`. The rules of
`Full/Try.lean` and `Full/Typed.lean` read and write its payload through the payload pointer at
the payload's own type (`errPayload_load`, `errPayload_store`). A program may also access the
payload at another element type (`@ptrCast(&(try cell.*))` to `*[4]u8` for a `u32` payload):
such an access is an access to an owned cell `pts (errPayloadPtr α q) a' x` of its own, at
which the rules for a typed cell apply. Here, stated once for every payload type `α` (any
encoding, no `LawfulEnc` needed), every union alignment `a` and every payload alignment `a'` that
divides `a` and the payload's offset:

* `errPayload_split`: the union `.ok x` is its payload's cell and the rest of its bytes
  (`errOkRest`: the bytes before and after the payload, whose error code is 0);
* `errPayload_join`: a payload cell holding any `y` and the rest give the union `.ok y` back
  (the labels of the pieces are read from the memory, as `StructLayout.join` does);
* `errUnion_decode_of_parts`: bytes whose error code is 0 and whose payload bytes decode to `y`
  decode to `.ok y` (the converse of `errUnion_decode_ok`).

`fsym` does not take these views by itself yet: its view step splits and joins a typed atom
only along a struct's layout (`splitFor`, `joinView?`), and an access at another element type
under the payload's cell needs that type's `EncField` of the payload's type (engine ledger row
`typed-cell-other-elem`, parts A, B1 and B2). Like the rules of `Full/Try.lean`, these are for
the default 16-bit error code (`errPayloadPtr`, `errUnionOffsets`); a union under another
`--error-limit` (`errPayloadPtrW`) has no such rule yet. Proof-only: not reachable from
`ZigLean.lean`.
-/

namespace Zig

open Assn

namespace Full

open FAssn

section Payload

variable {α : Type} [Enc α] {q : Ptr} {a : Nat}

/-- Owned bytes `bs` at `p`, of a block that is not a `const` global and whose address puts
`q` at a multiple of `a`: a part of the error union at `q` of alignment `a`. -/
def unionPart (q : Ptr) (a : Nat) (p : Ptr) (bs : Array Byte) : Assn := fun h =>
  ∃ A S K, ((A + q.off.toNat) % a = 0 ∧ K ≠ .constGlobal) ∧ Zig.bytesAt p A S K bs h

theorem SizeFree.unionPart (q : Ptr) (a : Nat) (p : Ptr) (bs : Array Byte) :
    SizeFree (fun _ => none) (unionPart q a p bs) :=
  SizeFree.bytesAt_ex (p := p) (bs := bs)
    (φ := fun A _ K => (A + q.off.toNat) % a = 0 ∧ K ≠ .constGlobal)
    (fun _ _ K _ _ ⟨h1, h2⟩ hk => ⟨h1, fun e => h2 (by subst e; cases K <;> simp_all [BlockKind.norm])⟩)

/-- **The rest of an error union `.ok _`** at `q` (alignment `a`) beside its payload: the bytes
before the payload and after it, of the union's bytes `bs`, whose error code is 0. The payload's
bytes of `bs` are not owned here (any content). -/
def errOkRest (α : Type) [Enc α] (q : Ptr) (a : Nat) : Assn :=
  Assn.ex fun bs : Array Byte =>
    Assn.lift (bs.size = Enc.size (Except ErrName α) ∧
      errOfBytes (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).1
        ((errUnionOffsets (Enc.size α) (Enc.align α)).1 + 2)) = pure none) ∗
    (unionPart q a q (bs.extract 0 (errUnionOffsets (Enc.size α) (Enc.align α)).2) ∗
      unionPart q a (q.add (((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α : Nat) : Int))
        (bs.extract ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α) bs.size))

theorem SizeFree.errOkRest : SizeFree (fun _ => none) (errOkRest α q a) :=
  SizeFree.ex fun _ => SizeFree.sep SizeFree.lift
    (SizeFree.sep (SizeFree.unionPart _ _ _ _) (SizeFree.unionPart _ _ _ _))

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

/-- **The payload of an owned union `.ok x` as a cell of its own**: its `pts` at the payload
pointer, at an alignment `a'` that divides the union's and the payload's offset, and the rest of
the union's bytes (`errOkRest`). -/
theorem errPayload_split {x : α} {a' : Nat} (ha : a' ∣ a)
    (hpo : a' ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).2) :
    EUpd (up (pts q a (Except.ok x : Except ErrName α)))
      (up (pts (errPayloadPtr α q) a' x) ⋆ up (errOkRest α q a)) :=
  EUpd.of_imp fun r hr => by
    obtain ⟨A, S, K, bs, ⟨hA, hs, hv, hK⟩, hb⟩ := FTotalTriple.up_pts_iff_bytesAt.mp hr
    obtain ⟨hcode, hpay⟩ := errUnion_decode_ok hv
    obtain ⟨hB1, hB2, hBd⟩ := errUnion_bounds (Enc.size α) (Enc.align α)
    have hN : bs.size = errUnionSize (Enc.size α) (Enc.align α) := hs
    have h0 : 0 ≤ q.off := by obtain ⟨_, _, h0, _⟩ := hb.1; exact h0
    -- the union's bytes: before the payload, the payload, after it
    have e1 : (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).2 bs.size).extract 0
        (Enc.size α) = bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).2
          ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α) := by
      simp only [Array.extract_extract]; congr 1 <;> omega
    have e2 : (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).2 bs.size).extract
        (Enc.size α) (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).2 bs.size).size =
        bs.extract ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α) bs.size := by
      simp only [Array.extract_extract, Array.size_extract]; congr 1 <;> omega
    have hall : (Zig.bytesAt q A S K (bs.extract 0 (errUnionOffsets (Enc.size α) (Enc.align α)).2) ∗
        (Zig.bytesAt (q.add ((errUnionOffsets (Enc.size α) (Enc.align α)).2 : Int)) A S K
            (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).2
              ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α)) ∗
          Zig.bytesAt (q.add (((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α : Nat) : Int))
            A S K (bs.extract ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α) bs.size)))
        r.heap.erase :=
      Zig.sep_mono (fun _ h => h) (fun _ h => by
          have t := Zig.bytesAt_split h (k := Enc.size α) (by simp only [Array.size_extract]; omega)
          rwa [e1, e2, Ptr.add_add, ← Int.natCast_add] at t)
        (Zig.bytesAt_split hb.1 (k := (errUnionOffsets (Enc.size α) (Enc.align α)).2) (by omega))
    -- the payload first, then the rest
    have hre := Zig.sep_assoc (Zig.sep_mono (fun _ h => Zig.sep_comm h) (fun _ h => h)
      (Zig.sep_assoc' hall))
    refine up_sep ⟨Zig.sep_mono (fun _ h => ?_) (fun _ h => ?_) hre, hb.2⟩
    · have e : (q.add ((errUnionOffsets (Enc.size α) (Enc.align α)).2 : Int)).off.toNat =
          q.off.toNat + (errUnionOffsets (Enc.size α) (Enc.align α)).2 := by
        simp only [Ptr.add]; omega
      refine ⟨A, S, K, _, ?_, ?_, hpay, h, hK⟩
      · show ((A + (q.add ((errUnionOffsets (Enc.size α) (Enc.align α)).2 : Int)).off.toNat) % a' = 0)
        rw [e, ← Nat.add_assoc]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero hA)) hpo)
      · simp only [Array.size_extract]; omega
    · exact ⟨bs, Zig.sep_lift.mpr ⟨⟨hs, hcode⟩, Zig.sep_mono (fun _ h' => ⟨A, S, K, ⟨hA, hK⟩, h'⟩)
        (fun _ h' => ⟨A, S, K, ⟨hA, hK⟩, h'⟩) h⟩⟩

/-- **A payload cell and the rest of its union are the union**, holding the cell's value `y` (a
write through the payload's cell at any type is a write of the union's payload). The pieces'
labels are read from the memory; the union's alignment from the rest's bytes. -/
theorem errPayload_join {y : α} {a' : Nat} :
    EUpd (up (pts (errPayloadPtr α q) a' y) ⋆ up (errOkRest α q a))
      (up (pts q a (Except.ok y : Except ErrName α))) :=
  EUpd.trans (EUpd.of_imp fun _ => sep_up)
    (EUpd.up_of_heap (SizeFree.sep (SizeFree.pts _ _ _) SizeFree.errOkRest)
      fun m _ hF hm hp => by
        obtain ⟨h1, _, hd, rfl, ⟨A1, S1, K1, ys, -, hys, hy, hb1, -⟩, ⟨bs, hrest⟩⟩ := hp
        obtain ⟨⟨hs, hc⟩, h2, h3, hd23, rfl, ⟨A2, S2, K2, ⟨hA2, hK2⟩, hb2⟩,
          ⟨A3, S3, K3, ⟨hA3, hK3⟩, hb3⟩⟩ := Zig.sep_lift.mp hrest
        obtain ⟨hB1, hB2, hBd⟩ := errUnion_bounds (Enc.size α) (Enc.align α)
        have hN : bs.size = errUnionSize (Enc.size α) (Enc.align α) := hs
        have hb1 : Zig.bytesAt (q.add ((errUnionOffsets (Enc.size α) (Enc.align α)).2 : Int))
            A1 S1 K1 ys h1 := hb1
        obtain ⟨b, hqb, h0, -⟩ := id hb2
        have hpb1 : (q.add ((errUnionOffsets (Enc.size α) (Enc.align α)).2 : Int)).block = some b := by
          simpa [Ptr.add] using hqb
        have hpb3 : (q.add (((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α : Nat) :
            Int)).block = some b := by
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
        -- the block, its labels and the union's alignment from the error code's piece (before
        -- or after the payload, never empty)
        obtain ⟨blk, hblk, hAl, hKk⟩ : ∃ blk, m.blocks[b]? = some blk ∧
            (blk.addr + q.off.toNat) % a = 0 ∧ blk.kind ≠ .constGlobal := by
          by_cases hpos : 0 < (errUnionOffsets (Enc.size α) (Enc.align α)).2
          · have hn : 0 < (bs.extract 0 (errUnionOffsets (Enc.size α) (Enc.align α)).2).size := by
              simp only [Array.size_extract]; omega
            obtain ⟨blk, hblk, -⟩ := Mem.heap_some (Zig.bytesAt_cell hb2 hm2 hqb (j := 0) hn)
            obtain ⟨rfl, -, rfl⟩ := Zig.bytesAt_metadata hb2 hm2 hqb hblk hn
            exact ⟨_, hblk, hA2, hK2⟩
          · have hn : 0 < (bs.extract ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α)
                bs.size).size := by
              simp only [Array.size_extract]; omega
            obtain ⟨blk, hblk, -⟩ := Mem.heap_some (Zig.bytesAt_cell hb3 hm3 hpb3 (j := 0) hn)
            obtain ⟨rfl, -, rfl⟩ := Zig.bytesAt_metadata hb3 hm3 hpb3 hblk hn
            exact ⟨_, hblk, hA3, hK3⟩
        have hb1' := Zig.bytesAt_retag_of_heap hb1 hmA hpb1 hblk
        have hb2' := Zig.bytesAt_retag_of_heap hb2 hm2 hqb hblk
        have hb3' := Zig.bytesAt_retag_of_heap hb3 hm3 hpb3 hblk
        -- the union's bytes: the rest's with the payload's written in
        have hP : (bs.extract 0 (errUnionOffsets (Enc.size α) (Enc.align α)).2).size =
            (errUnionOffsets (Enc.size α) (Enc.align α)).2 := by
          simp only [Array.size_extract]; omega
        have hPy : (bs.extract 0 (errUnionOffsets (Enc.size α) (Enc.align α)).2 ++ ys).size =
            (errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α := by
          rw [Array.size_append, hP, hys]
        have hw : writeBytes bs (errUnionOffsets (Enc.size α) (Enc.align α)).2 ys =
            bs.extract 0 (errUnionOffsets (Enc.size α) (Enc.align α)).2 ++ ys ++
              bs.extract ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α) bs.size := by
          rw [writeBytes_eq, hys]
        -- the pieces in address order: before the payload, the payload, after it
        have hX : (Zig.bytesAt (q.add ((errUnionOffsets (Enc.size α) (Enc.align α)).2 : Int))
              blk.addr blk.bytes.size blk.kind ys ∗
            (Zig.bytesAt q blk.addr blk.bytes.size blk.kind
                (bs.extract 0 (errUnionOffsets (Enc.size α) (Enc.align α)).2) ∗
              Zig.bytesAt (q.add (((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α :
                  Nat) : Int)) blk.addr blk.bytes.size blk.kind
                (bs.extract ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α) bs.size)))
            (h1 ∪ (h2 ∪ h3)) :=
          ⟨h1, h2 ∪ h3, hd, rfl, hb1', h2, h3, hd23, rfl, hb2', hb3'⟩
        have hY := Zig.sep_assoc' (Zig.sep_mono (fun _ h => h) (fun _ h => Zig.sep_comm h)
          (Zig.sep_assoc (Zig.sep_comm hX)))
        have hZ : (Zig.bytesAt q blk.addr blk.bytes.size blk.kind
              (bs.extract 0 (errUnionOffsets (Enc.size α) (Enc.align α)).2 ++ ys) ∗
            Zig.bytesAt (q.add (((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α :
                Nat) : Int)) blk.addr blk.bytes.size blk.kind
              (bs.extract ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α) bs.size))
            (h1 ∪ (h2 ∪ h3)) :=
          Zig.sep_mono (fun _ h => Zig.bytesAt_append (by rw [hP]; exact h)) (fun _ h => h) hY
        have hwsz : (writeBytes bs (errUnionOffsets (Enc.size α) (Enc.align α)).2 ys).size =
            bs.size := writeBytes_size _ _ _ (by omega)
        refine ⟨blk.addr, blk.bytes.size, blk.kind,
          writeBytes bs (errUnionOffsets (Enc.size α) (Enc.align α)).2 ys, hAl, hwsz.trans hs, ?_,
          by rw [hw]; exact Zig.bytesAt_append (by rw [hPy]; exact hZ), hKk⟩
        refine errUnion_decode_of_parts ?_ ?_
        · rw [extract_writeBytes_disjoint bs (errUnionOffsets (Enc.size α) (Enc.align α)).2 ys
            (errUnionOffsets (Enc.size α) (Enc.align α)).1 2 (by omega) (by omega) (by omega)]
          exact hc
        · have t := extract_writeBytes bs (errUnionOffsets (Enc.size α) (Enc.align α)).2 ys
            (by omega)
          rw [hys] at t
          rw [t]; exact hy)

end Payload

end Full
end Zig
