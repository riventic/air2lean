import EventTimed.Gen
import ZigLean.Conc.FutureLemmas
import ZigLean.Sep.Sync.EventTimed

/-!
# Why `once` has no proof through `EventTimedImpl` yet

The contracts of an event (`EventImpl`, `EventTimedImpl`) are for a protocol that keeps the event next to a
lock `L` (`FLock.Fits`), and a lock is a word in memory: its invariant has a live block with four
bytes of its own for it (`LockWord.BlkOk`), apart from the event's (`FPrim.Apart`). `once` has no lock.
Its `Box` is the event's word alone, and at the spawn it is the only block.

* `lock_word`: in every memory of a protocol that keeps an event, some live block has room for a word
  apart from the event's.
* `once_box`: after `main`'s store, before the spawn, the one block of `once` has 4 bytes.
* `once_no_protocol`: so no protocol that keeps `once`'s event has its invariant there, whatever its
  lock, ghost values and rest are. No rule of the contract applies.

The contract's rules hold; it is their premise that this program cannot meet. When an event no longer
needs a lock's word, `once_no_protocol` is false and this file goes (engine ledger #event-without-lock).
-/

namespace EventTimed.OnceGap

open Zig Zig.Conc Zig.Conc.Proto EventTimed

variable {γ Tgt' : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt' γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {G : ThreadId → γ} {m : Mem}

/-- **A protocol that keeps an event has the bytes of a lock's word**: a live block with four bytes
apart from the event's. -/
theorem lock_word (hE : L.Fits (E.prim L) P U ok) (hi : P.inv G m) :
    ∃ b blk o, m.blocks[b]? = some blk ∧ blk.live = true ∧ o + 4 ≤ blk.bytes.size ∧
      (b ≠ E.W.b ∨ o + 4 ≤ E.W.o ∨ E.W.o + 4 ≤ o) := by
  obtain ⟨rX, hL, -⟩ := (hE.inv G m).mp hi
  obtain ⟨blk, hb, hl, ho, -⟩ := hL.w.blk
  exact ⟨L.b, blk, L.o, hb, hl, ho, hE.wAp rfl⟩

/-- The start value of `once`'s `Box`. -/
abbrev box0 : Box := { e := { impl := { state := { raw := 0 } } } }

/-- **`once`'s memory before its spawn**: one block, the `Box`, of 4 bytes. -/
theorem once_box {σ : Placement} {p : Ptr} {m m' : Mem} {u : Unit}
    (ha : ((Zig.allocStack 4 4).run (mem0 σ)).run = some (.ok (p, m)))
    (hs : ((Zig.store 4 p box0).run m).run = some (.ok (u, m'))) :
    p = ⟨some 0, 0⟩ ∧ ∀ b blk, m'.blocks[b]? = some blk → b = 0 ∧ blk.bytes.size = 4 := by
  obtain ⟨rfl, rfl⟩ := alloc_ok ha
  obtain ⟨b₀, blk₀, o, ha, -, rfl⟩ := store_ok hs
  have h0 : (mem0 σ).blocks = #[] := rfl
  refine ⟨by simp [h0], fun b blk hb => ?_⟩
  obtain ⟨hpb, hb₀, -, -, hlen, -, rfl⟩ := access_eq ha
  simp only [Mem.afterAlloc, h0] at hpb hb₀
  cases hpb
  cases hb₀
  simp only [Mem.write, Mem.recordAt, Mem.afterAlloc, h0] at hb
  cases b with
  | succ b => simp at hb
  | zero =>
    simp only [Array.push_empty, Array.set!_eq_setIfInBounds, Array.size_empty] at hb
    cases hb
    exact ⟨rfl, (writeBytes_size _ _ _ (by simp at hlen ⊢; omega)).trans Array.size_replicate⟩

/-- **No protocol that keeps `once`'s event holds before the spawn.** -/
theorem once_no_protocol (hE : L.Fits (E.prim L) P U ok) {σ : Placement} {p : Ptr} {m m' : Mem}
    {u : Unit} (ha : ((Zig.allocStack 4 4).run (mem0 σ)).run = some (.ok (p, m)))
    (hs : ((Zig.store 4 p box0).run m).run = some (.ok (u, m'))) (hp : E.W.ptr = p) :
    ¬ P.inv G m' := by
  intro hi
  obtain ⟨rfl, hbox⟩ := once_box ha hs
  obtain ⟨b, blk, o, hb, -, ho, hap⟩ := lock_word hE hi
  obtain ⟨rfl, h4⟩ := hbox b blk hb
  have hW : E.W.b = 0 ∧ E.W.o = 0 := by
    simpa [Word.ptr] using hp
  rcases hap with h | h | h
  · exact h hW.1.symm
  all_goals omega

end EventTimed.OnceGap
