import ZigLean.Sep.Sync.LockPair
import ZigLean.Sep.Thread.Group

/-!
# An `Io.Group` beside a lock

A protocol with a lock (`FLock`) that has an `Io.Group`'s bytes in its own rest `rX`. The group's
operations record accesses to them (`Mem.Records`), which keeps the lock's invariant
(`FLock.Inv.records`), and write the group's token, which changes only `rX` (`FLock.Inv.setGroup`).
The bytes can be accessed (`FLock.Inv.groupBlk`).
-/

namespace Zig

open Conc Proto

namespace FLock

variable {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX : Res} {m m' : Mem}

/-- Recorded accesses, by any thread, to bytes of the protocol's own rest keep the invariant. -/
theorem Inv.records {W : Loc → Prop} (hi : L.Inv G rX m) (hs : m.Records W m')
    (hW : ∀ l, W l → rX.heap l ≠ none) : L.Inv G rX m' := by
  obtain ⟨rL, ho, hLoff, hLX, hF, hnF⟩ := hi.rest
  have hrest : ∀ l, W l → (rsum (L.wordR m) (rsum rL rX)).heap l ≠ none := fun l hl => by
    have := hW l hl
    simp only [FHeap.union_apply, ne_eq, Option.or_eq_none_iff, not_and]
    exact fun _ _ => this
  have hnh : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ ¬ L.Hits e := fun e he =>
    (hs.new e he).imp_right fun ⟨hw, _⟩ ⟨hb, x, h1, h2, h3, h4⟩ =>
      hW _ (hw x h1 h2) (LockWord.off_erase.mp hi.xoff _ ⟨hb, h3, h4⟩)
  have hown : L.own G m' = L.own G m := by
    funext u; unfold FLock.own; rw [LockWord.joinedB_congr hs.threads]
  refine ⟨hi.w.mono hs.threads hs.blocks hs.atomics hs.waiters hs.size hs.clock
      (fun e he => (hnh e he).imp_right fun h h' => absurd h' h)
      (fun e he => (hnh e he).imp_right LockWord.plainHit_false),
    ⟨rL, ?_, hLoff, hLX, fun hF' => ⟨(hF hF').1, ?_⟩, hnF⟩, hi.xoff, hi.pdisj, hi.idle, hi.res⟩
  · rw [wordR_congr hs.blocks, hown]; exact ho.records hs hrest
  · exact (hF hF').2.mono hs.threads hs.blocks hs.atomics hs.clock fun e he =>
      (hs.new e he).imp_right fun ⟨hw, hb⟩ => .inl ⟨fun ⟨x, h1, h2, h3⟩ => h3 <|
        have hx := hW _ (hw x h1 h2)
        rest_owned_off ho (hrest _ (hw x h1 h2)) ((hLX _).resolve_right hx), hb⟩

/-- **A write to bytes of the protocol's own rest** keeps the invariant; the rest has the new
bytes. -/
theorem Inv.writeRest {b : BlockId} {blk : Block} {o : Nat} {bs : Array Byte} (hi : L.Inv G rX m)
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (hn : o + bs.size ≤ blk.bytes.size)
    (hlo : blk.kind.mappedLo ≤ o) (hK : blk.kind ≠ .constGlobal)
    (hin : ∀ i, i < bs.size → rX.heap (b, o + i) ≠ none) :
    L.Inv G (rX.writeAt b o bs) (m.write b blk o bs) := by
  obtain ⟨rL, ho, hLoff, hLX, hF, hnF⟩ := hi.rest
  have hw : ∀ i, i < bs.size → (L.wordR m).heap (b, o + i) = none := fun i hi' =>
    cellsAt_none fun h => hin i hi' (LockWord.off_erase.mp hi.xoff _ h)
  have hrL : ∀ i, i < bs.size → rL.heap (b, o + i) = none := fun i hi' =>
    (hLX _).resolve_right (hin i hi')
  have hcell : ∀ l, L.In l → (m.write b blk o bs).heap l = m.heap l := fun l hl =>
    Mem.heap_write_out hb hn l fun ⟨h1, h2, h3⟩ => hin (l.2 - o) (by omega) (by
      rw [show (b, o + (l.2 - o)) = l from Prod.ext h1.symm (by simp only; omega)]
      exact LockWord.off_erase.mp hi.xoff l hl)
  have hs := FStepIn.write (hF := (rsum (L.wordR m) (rsum rL rX)).owned) (hR := Heap.empty) hb o bs
  have hwF : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 →
      (rsum (L.wordR m) (rsum rL rX)).owned (L.b, x) ≠ none := fun x h1 h2 =>
    (Res.owned_sep rfl rfl).mpr
      (.inl (Res.owned_of_heap (LockWord.wordR_some hi.w.blk ⟨rfl, h1, h2, ‹_›⟩)))
  have ho' := ho.writeRest hb hl hn hlo hK fun i hi' => by
    simp [FHeap.union_apply, hw i hi', hrL i hi', hin i hi']
  rw [rsum_writeAt_right hw, rsum_writeAt_right hrL] at ho'
  refine ⟨hi.w.stepIn hs hwF (fun _ _ _ => rfl) fun x h1 h2 => by rw [hcell _ ⟨rfl, h1, h2, ‹_›⟩],
    ⟨rL, ?_, hLoff, fun l => (hLX l).imp_right Res.writeAt_none.mpr, fun hF' => ⟨(hF hF').1, ?_⟩,
      hnF⟩,
    LockWord.off_erase.mpr fun l hl => Res.writeAt_none.mpr (LockWord.off_erase.mp hi.xoff l hl),
    hi.pdisj, hi.idle, hi.res⟩
  · rw [show L.wordR (m.write b blk o bs) = L.wordR m from cellsAt_congr hcell]; exact ho'
  · exact (hF hF').2.stepIn hs (fun l h => (Res.owned_sep rfl rfl).mpr
      (.inr ((Res.owned_sep rfl rfl).mpr (.inl h)))) hwF (fun i l h => (hi.w.loc.ok i l h).1)
      fun _ _ => rfl

variable {g : Ptr} {v : Option ThreadId} {rG : Res}

/-- The bytes of a group in the protocol's own rest can be accessed, and hold its token. -/
theorem Inv.groupBlk (hi : L.Inv G rX m) (hG : GroupRes g v rG)
    (hsub : ∀ l, rG.heap l ≠ none → rX.heap l = rG.heap l) : GroupBlk g v m := by
  obtain ⟨rL, ho, -, hLX, -⟩ := hi.rest
  refine ho.groupBlk hG fun l hl => ?_
  have hx := hsub l hl
  have hX : rX.heap l ≠ none := by rw [hx]; exact hl
  have hw : (L.wordR m).heap l = none :=
    cellsAt_none fun h => hX (LockWord.off_erase.mp hi.xoff l h)
  simp [FHeap.union_apply, hw, (hLX l).resolve_right hX, hx]

/-- **A new token of a group** in the protocol's own rest. -/
theorem Inv.setGroup (v' : Option ThreadId) (hi : L.Inv G rX m) (hG : GroupRes g v rG)
    (hsub : ∀ l, rG.heap l ≠ none → rX.heap l = rG.heap l) :
    L.Inv G (rX.setGroup g v') (m.setGroup g v') := by
  obtain ⟨b, blk, hb, hblk, hl, h0, hsz, -, hlo, hk, -⟩ := hi.groupBlk hG hsub
  have hs := groupTokenBytes_size v'
  rw [Mem.setGroup_of hb hblk]
  simp only [Res.setGroup, hb]
  refine hi.writeRest hblk hl (by omega) hlo hk fun i hi' => ?_
  have hc := hG.cell (b, g.off.toNat + i) ⟨hb, by simp only; omega, by simp only; omega⟩
  rw [hsub _ hc]; exact hc

end FLock

end Zig
