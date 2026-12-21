import ZigLean.Sep.Full.RwLockGhost

/-!
# A thread that waits at an unrelated futex, in the reader/writer lock's invariant

`FRw.Base.mal` (`ZigLean/Sep/Full/RwLockBase.lean`) says where a thread `away` from the outer mutex
is at the semaphore's mutex. It once ranged over every thread.

1. `foreign_away`: a thread in the futex queue at a key that is none of the lock's three (the two
   mutexes' and the epoch) is `away` from both mutexes. Each mutex's queue clause
   (`LockWord.Queue`) asks that of a waiter at another key, and the outer mutex's nest is the
   semaphore's mutex and the epoch.
2. `old_mal_excludes`: so the clause over every thread excludes such a thread at every point of a
   program, not only at the lock's start.

Kernel-checked; the expected axioms are `propext`, `Classical.choice`, `Quot.sound`. Run under
build-guard after the changed module build:
  lake env lean tests/roadmap/sync-contracts/RwLockAwayCX.lean
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn

namespace Zig.Full.RwLockAwayCX

variable {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C}
  {W : FRw γ X Y M L C S} {E : FClient X} {Sz : Nat} {K : BlockKind}

/-- **A thread waiting at an unrelated futex is `away` from both mutexes** (module doc). -/
theorem foreign_away {G : ThreadId → γ} {rX : Res} {m : Mem} (hu : W.Base E Sz K G rX m)
    (hM : M.WInv (M.pl G) m) (hL : L.WInv (L.pl G) m)
    (hnest : ∀ p, M.nest p → p = L.ptr ∨ p = C.Ep.ptr) (hnL : ∀ p, ¬ L.nest p)
    {w : ThreadId × FutexKey} (hw : w ∈ m.waiters) (h1 : w.2 ≠ M.key m) (h2 : w.2 ≠ L.key m)
    (h3 : w.2 ≠ C.Ep.key m) : M.ph (G w.1) = .away ∧ L.ph (G w.1) = .away := by
  constructor
  · rcases hM.fq w hw with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, p, hp, hk⟩
    · exact absurd h h1
    · exact h
    · rcases hnest p hp with rfl | rfl
      · exact absurd (Option.some.inj (hk.symm.trans hL.blk.keyAt)) h2
      · exact absurd (Option.some.inj (hk.symm.trans (hu.sub.1.2 C.Ep (.inr rfl)).1.keyAt)) h3
  · rcases hL.fq w hw with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, p, hp, -⟩
    · exact absurd h h2
    · exact h
    · exact absurd hp (hnL p)

/-- **The clause over every thread excludes it** (module doc): no thread waits at an unrelated
futex in a state with the clause `hmal`. -/
theorem old_mal_excludes {G : ThreadId → γ} {rX : Res} {m : Mem} (hu : W.Base E Sz K G rX m)
    (hmal : ∀ u, M.ph (G u) = .away → L.ph (G u) ≠ .away ∧ L.ph (G u) ≠ .holdsAway)
    (hM : M.WInv (M.pl G) m) (hL : L.WInv (L.pl G) m)
    (hnest : ∀ p, M.nest p → p = L.ptr ∨ p = C.Ep.ptr) (hnL : ∀ p, ¬ L.nest p)
    {w : ThreadId × FutexKey} (hw : w ∈ m.waiters) (h1 : w.2 ≠ M.key m) (h2 : w.2 ≠ L.key m)
    (h3 : w.2 ≠ C.Ep.key m) : False := by
  obtain ⟨ha, hb⟩ := foreign_away hu hM hL hnest hnL hw h1 h2 h3
  exact (hmal w.1 ha).1 hb

/-- Today's clause. -/
example {G : ThreadId → γ} {rX : Res} {m : Mem} (hu : W.Base E Sz K G rX m) :
    ∀ u, M.ph (G u) = .away → L.ph (G u) ≠ .away ∧ L.ph (G u) ≠ .holdsAway := hu.mal

end Zig.Full.RwLockAwayCX

#print axioms Zig.Full.RwLockAwayCX.foreign_away
#print axioms Zig.Full.RwLockAwayCX.old_mal_excludes
