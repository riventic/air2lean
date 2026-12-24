import ZigLean.Sep.Mem.Struct
import ZigLean.Sep.Alloc.Region

/-!
# A local's stack slot between the iterations of a loop

A local whose address is taken has a stack slot. A loop that stores to it before each use keeps no
value in it from one iteration to the next: before the first iteration it is undefined, later it
holds the last value stored. `slotAt p a n` is that memory: `n` bytes at `p`, at the alignment `a`,
with any contents. A store sees it as bytes, and a value or bytes at `p` are a slot again at the end
of the iteration (the views below), so an invariant can own a slot that no iteration reads first.
-/

namespace Zig

open FAssn

/-- The `n` bytes at `p`, at the alignment `a`, with any contents. -/
@[fsym_atom] def slotAt (p : Ptr) (a n : Nat) : FAssn :=
  FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : BlockKind =>
    FAssn.ex fun bs : Array Byte => ⟪bs.size = n⟫ ⋆ up (regionIn p A S K a bs)

section Views

variable {p : Ptr} {a n A S : Nat} {K : BlockKind} {bs : Array Byte}

@[fsym_facts] theorem facts_slotAt :
    Auto.AtomFacts (slotAt p a n) ((∃ b, p.block = some b) ∧ 0 ≤ p.off) := fun r h => by
  obtain ⟨A, h⟩ := h; obtain ⟨S, h⟩ := h; obtain ⟨K, h⟩ := h; obtain ⟨bs, h⟩ := h
  have h := (sep_lift.mp h).2
  exact Auto.facts_bytes r ⟨h.1.2.2, h.2⟩

/-- A slot as bytes, for a store. -/
@[fsym_view] theorem slotAt_bytes :
    EUpd (slotAt p a n) (FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : BlockKind =>
      FAssn.ex fun bs : Array Byte =>
        ⟪bs.size = n ∧ (A + p.off.toNat) % a = 0 ∧ K ≠ .constGlobal⟫ ⋆ up (bytesAt p A S K bs)) :=
  EUpd.of_imp fun _ h => by
    obtain ⟨A, S, K, bs, h⟩ := h
    have ⟨hn, h⟩ := sep_lift.mp h
    exact ⟨A, S, K, bs, sep_lift.mpr ⟨⟨hn, h.1.1, h.1.2.1⟩, h.1.2.2, h.2⟩⟩

/-- Bytes as a slot: at the loop's entry, or after a call that filled a part of it. -/
@[fsym_view] theorem bytes_slotAt (hn : bs.size = n) (ha : (A + p.off.toNat) % a = 0)
    (hK : K ≠ .constGlobal) : EUpd (up (bytesAt p A S K bs)) (slotAt p a n) :=
  EUpd.of_imp fun _ h => ⟨A, S, K, bs, sep_lift.mpr ⟨hn, ⟨ha, hK, h.1⟩, h.2⟩⟩

@[fsym_view] theorem region_slotAt (hn : bs.size = n) :
    EUpd (up (regionIn p A S K a bs)) (slotAt p a n) :=
  EUpd.of_imp fun _ h => ⟨A, S, K, bs, sep_lift.mpr ⟨hn, h⟩⟩

/-- The value last stored as a slot. -/
@[fsym_view] theorem pts_slotAt {T : Type} [Enc T] {v : T} (hn : Enc.size T = n) :
    EUpd (up (pts p a v)) (slotAt p a n) :=
  EUpd.of_imp fun _ h => by
    obtain ⟨A, S, K, bs, ⟨ha, hs, _, hK⟩, hb⟩ := FTotalTriple.up_pts_iff_bytesAt.mp h
    exact ⟨A, S, K, bs, sep_lift.mpr ⟨hs.trans hn, ⟨ha, hK, hb.1⟩, hb.2⟩⟩

/-- A store of a value over the whole slot. -/
@[fsym] theorem slotAt_store {T : Type} [Enc T] [LawfulEnc T] (v : T) (hpos : 0 < Enc.size T)
    (hn : Enc.size T = n) :
    FTotalTriple (slotAt p a n) (Zig.store a p v) (fun _ => up (pts p a v)) := by
  subst hn
  refine FTotalTriple.ex fun A => FTotalTriple.ex fun S => FTotalTriple.ex fun K =>
    FTotalTriple.ex fun bs => FTotalTriple.lift fun hs => ?_
  refine FTotalTriple.pre (P := ⟪(A + p.off.toNat) % a = 0⟫ ⋆ up (regionIn p A S K a bs))
    (FTotalTriple.lift fun hA => ?_) fun r h => sep_lift.mpr ⟨h.1.1, h⟩
  refine ((FTotalTriple.region_storeAll v hpos hA).pre fun _ h => ⟨bs, sep_lift.mpr ⟨hs, h⟩⟩).post
    fun _ r h => ?_
  exact FTotalTriple.up_pts_iff_bytesAt.mpr ⟨A, S, K, _, ⟨h.1.1, LawfulEnc.size_encode v,
    LawfulEnc.decode_encode v, h.1.2.1⟩, h.1.2.2, h.2⟩

/-- A thread that owns the slot owns its bytes. -/
@[fsym_provider] theorem OwnsPtr.slotAt {k : Nat} (hk : k ≤ n) : OwnsPtr (slotAt p a n) p k :=
  fun b hb r ⟨_, _, _, _, h⟩ => by
    have ⟨hn, h⟩ := sep_lift.mp h
    exact OwnsPtr.regionIn_in rfl (Int.le_refl _) (by omega) b hb r h

end Views

end Zig
