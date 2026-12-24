import ZigLean.Sep.Sync.Lock
import ZigLean.Sep.Thread.Group

/-!
# An `Io.Group` beside a lock

A protocol with a lock (`FLock`) that has an `Io.Group`'s bytes in its own rest `rX`: the group's
operations only record accesses to them (`Mem.Records`), which keeps the lock's invariant
(`FLock.Inv.records`), and the bytes can be accessed (`FLock.Inv.groupBlk`).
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
    simp only [rsum, FHeap.union_apply, ne_eq, Option.or_eq_none_iff, not_and]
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

/-- The bytes of a group in the protocol's own rest can be accessed. -/
theorem Inv.groupBlk {g : Ptr} {rG : Res} (hi : L.Inv G rX m) (hG : GroupRes g rG)
    (hsub : ∀ l, rG.heap l ≠ none → rX.heap l = rG.heap l) : GroupBlk g m := by
  obtain ⟨rL, ho, -, hLX, -⟩ := hi.rest
  refine ho.groupBlk hG fun l hl => ?_
  have hx := hsub l hl
  have hX : rX.heap l ≠ none := by rw [hx]; exact hl
  have hw : (L.wordR m).heap l = none :=
    cellsAt_none fun h => hX (LockWord.off_erase.mp hi.xoff l h)
  simp [FHeap.union_apply, hw, (hLX l).resolve_right hX, hx]

end FLock

end Zig
