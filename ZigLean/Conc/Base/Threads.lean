import ZigLean.Conc.Clock

/-!
# Ownership clocks across thread creation and join

These are memory-model facts about arbitrary heaps. They do not depend on a separation-logic
judgment or a protocol: fork copies the parent's clock after bumping it, and join merges the
child's clock into the parent's. The operations change neither blocks nor recorded accesses.
`Mem.OwnsBy` is ownership by a set of threads (the holders of read shares), which joins narrow to
one owner.
-/

namespace Zig

open Conc

/-- Changing neither the recorded accesses nor the number of blocks preserves ownership by
the same clock. -/
theorem Mem.OwnsC.congr {m m' : Mem} {c : VClock} {h : Heap} (ho : m.OwnsC c h)
    (hfp : m'.footprint = m.footprint) (hbs : m'.blocks.size = m.blocks.size) :
    m'.OwnsC c h := by
  intro e he ht
  rw [hfp] at he
  rw [hbs] at ht
  exact ho e he ht

/-- A fork makes no existing thread's clock smaller. -/
theorem Mem.Owns.fork {m m' : Mem} {t u c : ThreadId} {gt : Bool} {h : Heap}
    (ho : m.Owns u h) (hcs : m.clocks.size = m.threads.size) (hu : u < m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.Owns u h := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hu' : u < m.clocks.size := hcs ▸ hu
  refine Mem.OwnsC.mono (c := m.clocks[u]!) ?_ ?_
  · exact ho.congr rfl rfl
  · rw [Proto.getElem!_push, if_pos (by simpa using hu'), Proto.getElem!_set!_ite]
    split
    · rename_i e; rw [e.1]; exact VClock.le_bump _ _
    · exact VClock.le_refl _

/-- The new thread inherits ownership from its parent's clock. -/
theorem Mem.Owns.fork_child {m m' : Mem} {t c : ThreadId} {gt : Bool} {h : Heap}
    (ho : m.Owns t h) (hcs : m.clocks.size = m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.Owns c h := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  refine Mem.OwnsC.mono (c := m.clocks[t]!) ?_ ?_
  · exact ho.congr rfl rfl
  · rw [Proto.getElem!_push, if_neg (by simp [hcs]), if_pos (by simp [hcs])]
    exact VClock.le_bump _ _

/-- Join gives the parent ownership of both heaps. -/
theorem Mem.Owns.join {m m' : Mem} {t u : ThreadId} {h₁ h₂ : Heap}
    (h₁o : m.Owns t h₁) (h₂o : m.Owns u h₂) (ht : t < m.clocks.size)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.Owns t (h₁ ∪ h₂) := by
  obtain ⟨rec, _, _, rfl⟩ := Proto.join_eq hj
  apply Mem.OwnsC.union
  · refine Mem.OwnsC.mono (c := m.clocks[t]!) ?_ ?_
    · exact h₁o.congr rfl rfl
    · rw [Proto.getElem!_set!_ite, if_pos ⟨rfl, ht⟩]
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
  · refine Mem.OwnsC.mono (c := m.clocks[u]!) ?_ ?_
    · exact h₂o.congr rfl rfl
    · rw [Proto.getElem!_set!_ite, if_pos ⟨rfl, ht⟩]
      exact VClock.le_merge_right _ _

/-- A join changes no other thread's clock. -/
theorem Mem.Owns.join_other {m m' : Mem} {t u w : ThreadId} {h : Heap}
    (ho : m.Owns w h) (hw : w ≠ t)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.Owns w h := by
  obtain ⟨rec, _, _, rfl⟩ := Proto.join_eq hj
  change Mem.OwnsC _ _ _
  rw [Proto.getElem!_set!_ite, if_neg (by simp [hw])]
  exact ho.congr rfl rfl

/-! ### Read ownership (`Mem.OwnsR`) across fork and join, by the same clock facts -/

theorem Mem.OwnsRC.congr {m m' : Mem} {c : VClock} {h : Heap} (ho : m.OwnsRC c h)
    (hfp : m'.footprint = m.footprint) (hbs : m'.blocks.size = m.blocks.size) :
    m'.OwnsRC c h := by
  intro e he hw ht
  rw [hfp] at he
  rw [hbs] at ht
  exact ho e he hw ht

theorem Mem.OwnsR.fork {m m' : Mem} {t u c : ThreadId} {gt : Bool} {h : Heap}
    (ho : m.OwnsR u h) (hcs : m.clocks.size = m.threads.size) (hu : u < m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.OwnsR u h := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hu' : u < m.clocks.size := hcs ▸ hu
  refine Mem.OwnsRC.mono (c := m.clocks[u]!) ?_ ?_
  · exact ho.congr rfl rfl
  · rw [Proto.getElem!_push, if_pos (by simpa using hu'), Proto.getElem!_set!_ite]
    split
    · rename_i e; rw [e.1]; exact VClock.le_bump _ _
    · exact VClock.le_refl _

theorem Mem.OwnsR.fork_child {m m' : Mem} {t c : ThreadId} {gt : Bool} {h : Heap}
    (ho : m.OwnsR t h) (hcs : m.clocks.size = m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.OwnsR c h := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  refine Mem.OwnsRC.mono (c := m.clocks[t]!) ?_ ?_
  · exact ho.congr rfl rfl
  · rw [Proto.getElem!_push, if_neg (by simp [hcs]), if_pos (by simp [hcs])]
    exact VClock.le_bump _ _

theorem Mem.OwnsR.join {m m' : Mem} {t u : ThreadId} {h₁ h₂ : Heap}
    (h₁o : m.OwnsR t h₁) (h₂o : m.OwnsR u h₂) (ht : t < m.clocks.size)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.OwnsR t (h₁ ∪ h₂) := by
  obtain ⟨rec, _, _, rfl⟩ := Proto.join_eq hj
  apply Mem.OwnsRC.union
  · refine Mem.OwnsRC.mono (c := m.clocks[t]!) ?_ ?_
    · exact h₁o.congr rfl rfl
    · rw [Proto.getElem!_set!_ite, if_pos ⟨rfl, ht⟩]
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
  · refine Mem.OwnsRC.mono (c := m.clocks[u]!) ?_ ?_
    · exact h₂o.congr rfl rfl
    · rw [Proto.getElem!_set!_ite, if_pos ⟨rfl, ht⟩]
      exact VClock.le_merge_right _ _

theorem Mem.OwnsR.join_other {m m' : Mem} {t u w : ThreadId} {h : Heap}
    (ho : m.OwnsR w h) (hw : w ≠ t)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.OwnsR w h := by
  obtain ⟨rec, _, _, rfl⟩ := Proto.join_eq hj
  change Mem.OwnsRC _ _ _
  rw [Proto.getElem!_set!_ite, if_neg (by simp [hw])]
  exact ho.congr rfl rfl

/-! ### Accesses ordered by a set of holders

Read ownership does not record who read a byte, so it does not become ownership when the readers
end (`docs/sep-full-state.md` §Read shares). A protocol that shares bytes among threads records the
holders instead: `Mem.OwnsBy S h` says that every access to `h` happened before some thread of `S`.
A holder's step keeps it, a spawn keeps it, and a join of `u` takes `u` out of the holders, since
the joiner's clock is then above `u`'s. With one holder left it is that thread's ownership. -/

/-- Every recorded access to a byte of `h`, and every access to a block that does not exist yet,
happened before the clock of some thread of `S` (section doc). -/
def Mem.OwnsBy (m : Mem) (S : ThreadId → Prop) (h : Heap) : Prop :=
  ∀ e ∈ m.footprint, (e.Touches h ∨ m.blocks.size ≤ e.block) →
    ∃ u, S u ∧ VClock.le e.clock (m.clocks[u]!) = true

section OwnsBy

variable {m m' : Mem} {S S' : ThreadId → Prop} {h h₁ : Heap} {t u : ThreadId}

/-- What one holder owns, the holders own. -/
theorem Mem.Owns.by (ho : m.Owns t h) (hS : S t) : m.OwnsBy S h :=
  fun e he ht => ⟨t, hS, ho e he ht⟩

/-- **One holder left**: it owns the bytes. -/
theorem Mem.OwnsBy.owns (ho : m.OwnsBy S h) (hS : ∀ v, S v → v = t) : m.Owns t h :=
  fun e he ht => let ⟨v, hv, hle⟩ := ho e he ht; hS v hv ▸ hle

theorem Mem.OwnsBy.sub (ho : m.OwnsBy S h) (hs : ∀ l, h₁ l ≠ none → h l ≠ none) : m.OwnsBy S h₁ :=
  fun e he ht => ho e he (ht.imp (fun ⟨x, h1, h2, h3⟩ => ⟨x, h1, h2, hs _ h3⟩) id)

/-- More holders. -/
theorem Mem.OwnsBy.mono (ho : m.OwnsBy S h) (hS : ∀ v, S v → S' v) : m.OwnsBy S' h :=
  fun e he ht => let ⟨v, hv, hle⟩ := ho e he ht; ⟨v, hS v hv, hle⟩

/-- A step of a holder, or of a thread whose step touches no byte of `h` (a part of its frame apart
from the read shares it may read), keeps it. -/
theorem Mem.OwnsBy.fstep {hF hR : Heap} (ho : m.OwnsBy S h) (hs : FStepIn hF m m' hR)
    (hc : S m.current ∨ ∀ l, h l ≠ none → hF l ≠ none ∧ hR l = none) : m'.OwnsBy S h := by
  intro e he ht
  have old : ∀ e₀ ∈ m.footprint, e.Narrows e₀ →
      ∃ v, S v ∧ VClock.le e.clock (m'.clocks[v]!) = true := fun e₀ he₀ hn => by
    obtain ⟨v, hv, hle⟩ := ho e₀ he₀ (ht.imp hn.touches fun hb =>
      hn.2.1 ▸ Nat.le_trans hs.blocks hb)
    exact ⟨v, hv, VClock.le_trans hn.clock (VClock.le_trans hle (hs.clock v))⟩
  rcases hc with hc | hc
  · rcases hs.fpc e he with ⟨e₀, he₀, hn⟩ | hle
    · exact old e₀ he₀ hn
    · exact ⟨_, hc, hle⟩
  · rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hnt, hb, -⟩
    · exact old e₀ he₀ hn
    · rcases ht with ht | hb'
      · exact absurd ht (hnt.not_touches (fun l hl => (hc l hl).1) fun l hl => (hc l hl).2)
      · exact absurd hb' (Nat.not_le.mpr hb)

/-- A spawn keeps the holders: it makes no clock smaller and records no access. -/
theorem Mem.OwnsBy.fork {c : ThreadId} {gt : Bool} (ho : m.OwnsBy S h)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.OwnsBy S h := by
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  intro e he ht
  obtain ⟨v, hv, hle⟩ := ho e he ht
  refine ⟨v, hv, VClock.le_trans hle ?_⟩
  by_cases hs : v < m.clocks.size
  · rw [Proto.getElem!_push, if_pos (by simpa using hs), Proto.getElem!_set!_ite]
    split
    · rename_i e; rw [e.1]; exact VClock.le_bump _ _
    · exact VClock.le_refl _
  · rw [getElem!_neg m.clocks v hs]; exact VClock.le_default _

/-- **A join takes the joined thread out of the holders**: the joiner `t`, a holder, has a clock
above `u`'s afterwards. -/
theorem Mem.OwnsBy.join (ho : m.OwnsBy S h) (ht : t < m.clocks.size) (hS : S t) (hut : u ≠ t)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.OwnsBy (fun v => S v ∧ v ≠ u) h := by
  obtain ⟨rec, _, _, rfl⟩ := Proto.join_eq hj
  intro e he htc
  obtain ⟨v, hv, hle⟩ := ho e he htc
  by_cases hvu : v = u
  · refine ⟨t, ⟨hS, hut.symm⟩, VClock.le_trans hle ?_⟩
    rw [Proto.getElem!_set!_ite, if_pos ⟨rfl, ht⟩, hvu]
    exact VClock.le_merge_right _ _
  · refine ⟨v, ⟨hv, hvu⟩, VClock.le_trans hle ?_⟩
    rw [Proto.getElem!_set!_ite]
    split
    · rename_i e; rw [e.1]
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _

end OwnsBy

end Zig
