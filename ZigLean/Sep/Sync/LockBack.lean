import ZigLean.Sep.Sync.Lock

/-!
# A thread comes back from `gone`

A thread that is `gone` for a lock owes it nothing: the free lock's resource may then have accesses
that did not happen before the thread (`LockWord.LiveLe` leaves it out). A thread that never raced
with them may take the place `out` again. An example is a wait group's waiter, which is `gone`
during the group's `reset` (`WaitGroupImpl.reset_wp`, `FGroup.Fits.waiter_out`) and uses the lock
again after it.

- `LockWord.WayBack t m h`: what thread `t` needs. Each access to the word is atomic or happened
  before `t`, and each access to the bytes `h` (or to a block that does not exist yet) happened
  before `t` or before the word's newest message. A protocol keeps it while `t` is `gone`
  (`WayBack.of_inv`, `WayBack.stepIn`, `WayBack.step`).
- `FLock.Inv.back`: the step from `gone` to `out`.
-/

namespace Zig

open Conc Proto

namespace LockWord

variable {L : LockWord} {t : ThreadId} {m m' : Mem} {h : Heap}

/-- The places when only `t` has not left the lock for good. -/
def only (t : ThreadId) : ThreadId → LPh := fun u => if u = t then .out else .gone

theorem only_ne {u : ThreadId} (h : only t u ≠ .gone) : u = t :=
  Classical.byContradiction fun hu => h (ite_eq_right hu)

/-- A clock below `t`'s happened before the only thread that has not left the lock. -/
theorem LiveLe.only {c : VClock} (hc : VClock.le c (m.clocks[t]!) = true) :
    LiveLe (only t) m c := fun _ _ hu => only_ne hu ▸ hc

/-- **What `t` needs to come back to the lock** whose free resource is at the bytes `h` (module
doc). -/
structure WayBack (L : LockWord) (t : ThreadId) (m : Mem) (h : Heap) : Prop where
  word : ∀ e ∈ m.footprint, L.Hits e →
    (e.kind.isAtomic = true ∧ SomeLe m e.clock) ∨ LiveLe (only t) m e.clock
  owns : L.Owns (only t) m h

/-- A thread that has not left the lock has it. -/
theorem WayBack.of_inv {P : ThreadId → LPh} (hi : L.WInv P m) (ht : P t ≠ .gone)
    (ho : L.Owns P m h) : L.WayBack t m h :=
  have hg : ∀ u, only t u ≠ .gone → P u ≠ .gone := fun _ hu => only_ne hu ▸ ht
  ⟨hi.wfpW hg, ho.weaken hg⟩

/-- A step that frames the word and the bytes `h`, and reads none of them, keeps it. -/
theorem WayBack.stepIn {hF hR : Heap} (hr : L.WayBack t m h) (hs : FStepIn hF m m' hR)
    (hsub : ∀ l, h l ≠ none → hF l ≠ none ∧ hR l = none)
    (hwF : ∀ l, L.In l → hF l ≠ none ∧ hR l = none)
    (hok : ∀ i l, L.Loc m i l → l.len = 4) : L.WayBack t m' h := by
  refine ⟨fun e he hh => ?_, hr.owns.stepIn hs (fun l hl => (hsub l hl).1)
    (fun x h1 h2 => (hwF _ ⟨rfl, h1, h2, inferInstance⟩).1) hok fun _ l hl => (hsub l hl).2⟩
  rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hnt, -⟩
  · obtain ⟨hb, x, h1, h2, h3, h4⟩ := hh
    have hh₀ : L.Hits e₀ := by
      obtain ⟨-, hb₀, -, ho, hl, -⟩ := hn
      exact ⟨hb₀ ▸ hb, x, by omega, by omega, h3, h4⟩
    rcases hr.word e₀ he₀ hh₀ with ⟨hk, u, hu, hle⟩ | hle
    · exact .inl ⟨by rw [hn.2.2.1]; exact hk, u, hs.threads ▸ hu,
        VClock.le_trans hn.clock (VClock.le_trans hle (hs.clock u))⟩
    · exact .inr (LiveLe.mono hs.threads (fun u _ => hs.clock u) (hle.le hn.clock))
  · obtain ⟨hb, x, h1, h2, h3, h4⟩ := hh
    have hin : L.In (e.block, x) := ⟨hb, h3, h4⟩
    exact absurd (hwF _ hin).2 (hnt x h1 h2 (hwF _ hin).1).2

/-- A step of another object's code keeps it: each new access is off the word and the bytes `h` in
a block that exists, and the word's location stays. -/
theorem WayBack.step (hr : L.WayBack t m h) (ht : m'.threads = m.threads)
    (hb : m.blocks.size ≤ m'.blocks.size)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hloc : ∀ i l, L.Loc m i l → L.Loc m' i l)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
      ¬ L.Hits e ∧ ¬ e.Touches h ∧ e.block < m.blocks.size) : L.WayBack t m' h := by
  have hmono : ∀ {c}, LiveLe (only t) m c → LiveLe (only t) m' c :=
    LiveLe.mono ht (fun u _ => hcl u)
  refine ⟨fun e he hh => ?_, fun e he hw htc => ?_⟩
  · rcases hfp e he with he | ⟨hn, -⟩
    · exact (hr.word e he hh).imp (.imp_right (someLe_mono ht fun u _ => hcl u)) hmono
    · exact absurd hh hn
  · rcases hfp e he with he | ⟨-, hn, hlt⟩
    · exact (hr.owns e he hw (htc.imp_right (Nat.le_trans hb))).imp hmono
        fun ⟨i, l, hl, hle⟩ => ⟨i, l, hloc i l hl, hle⟩
    · exact (htc.elim hn fun h' => absurd (Nat.le_trans hb h') (Nat.not_le.mpr hlt)).elim

/-- **A thread that left the lock comes back**, given that it exists and was not joined. -/
theorem WInv.back {P : ThreadId → LPh} (hi : L.WInv P m) (hph : P t = .gone)
    (ht : t < m.threads.size) (hj : joinedB m t = false) (hr : L.WayBack t m h) :
    L.WInv (upd P t .out) m := by
  have hnh : (P t).held = false := by rw [hph]; rfl
  have hne : ∀ u, (P u).held = true → u ≠ t := fun u hu e => by rw [e, hnh] at hu; cases hu
  have hholds : ∀ u, (upd P t .out u).held = true ↔ (P u).held = true := fun u => by
    rw [held_upd hnh rfl]
  have hq := hi.notQ_mem (t := t) (by rw [hph]; decide) (by rw [hph]; decide)
    (by rw [hph]; decide)
  refine ⟨hi.csize, fun u hu => ?_, hi.blk, ?_, fun h => noCode_upd (hi.noCode h) t rfl,
    fun u v hu hv => hi.one u v ((hholds u).mp hu) ((hholds v).mp hv), hi.loc,
    fun e he hh => ?_, fun i l hl => ?_, fun w hw => ?_, fun hp => ?_, fun u hu => hi.owner u ((hholds u).mp hu)⟩
  · by_cases e : u = t
    · subst e; exact ⟨ht, hj⟩
    · rw [upd_ne _ _ e] at hu; exact hi.live u hu
  · intro _; obtain ⟨w, hw, hu, hz⟩ := hi.word; exact ⟨w, hw, hu, hz.trans (free_upd hnh rfl).symm⟩
  · rcases hr.word e he hh with h' | hle
    · exact .inl h'
    refine (hi.wfp e he hh).imp id fun h' u hu hg => ?_
    by_cases e : u = t
    · subst e; exact hle u hu (by simp [only])
    · exact h' u hu (by
        have hg' : upd P t .out u ≠ .gone := hg
        rwa [upd_ne _ _ e] at hg')
  · obtain ⟨h1, h2⟩ := hi.rel i l hl
    exact ⟨h1, fun u hu => h2 u ((hholds u).mp hu)⟩
  · rw [upd_ne _ _ (hq w hw)]; exact hi.fq w hw
  · obtain ⟨v, hv, hq, h1, h2⟩ := hi.wit hp
    have hvt : v ≠ t := fun e => by rw [e, hph] at h1; cases h1
    exact ⟨v, hv, by rw [upd_ne _ _ hvt]; exact hq, by rw [upd_ne _ _ hvt]; exact h1,
      fun hh => h2 (by rw [upd_ne _ _ hvt] at hh; exact hh)⟩

/-- What the free lock owns stays owned when `t` comes back. -/
theorem Owns.back {P : ThreadId → LPh} {h₁ : Heap} {w : Bool} (ho : L.Owns P m h₁ w)
    (hr : L.WayBack t m h) (hs : ∀ l, h₁ l ≠ none → h l ≠ none) :
    L.Owns (upd P t .out) m h₁ w := fun e he hw htc => by
  rcases hr.owns.sub hs e he nofun htc with hle | hb
  · refine (ho e he hw htc).imp (fun h' u hu hg => ?_) id
    by_cases e : u = t
    · subst e; exact hle u hu (by simp [only])
    · exact h' u hu (by
        have hg' : upd P t .out u ≠ .gone := hg
        rwa [upd_ne _ _ e] at hg')
  · exact .inr hb

end LockWord

namespace FLock

variable {γ : Type} {L : FLock γ}

/-- **A thread that left the lock comes back** (module doc): it goes from `gone` to `out` with its
part, given that it exists and was not joined, and that it may access the word and the free lock's
resource, whose bytes are in `h` (`LockWord.WayBack`). -/
theorem Inv.back {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} {g : γ} {h : Heap}
    (hi : L.Inv G rX m) (hph : L.ph (G t) = .gone) (hg : L.ph g = .out)
    (hpart : L.part g = L.part (G t)) (hheld : L.held g = rnil)
    (ht : t < m.threads.size) (hj : joinedB m t = false)
    (hRk : ∀ r, L.R G r → L.R (upd G t g) r) (hr : L.WayBack t m h)
    (hs : ∀ r, L.R G r → ∀ l, r.owned l ≠ none → h l ≠ none) : L.Inv (upd G t g) rX m := by
  have hnh : (L.ph (G t)).held = false := by rw [hph]; rfl
  have hgh : (L.ph g).held = false := by rw [hg]; rfl
  have hown : L.own (upd G t g) m = L.own G m := by
    funext u; unfold FLock.own
    by_cases h : u = t
    · subst h; rw [upd_self, hpart, hheld, hi.idle u hnh]
    · rw [upd_ne _ _ h]
  have hphu : ∀ u, u ≠ t → L.ph (upd G t g u) = L.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hholds : ∀ u, (L.ph (upd G t g u)).held = true ↔ (L.ph (G u)).held = true := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hgh, hnh]
    · rw [hphu u e]
  have hfree := free_iff_of (L := L) hholds
  obtain ⟨rL, ho, hLoff, hLX, hF, hnF⟩ := hi.rest
  refine ⟨by rw [pl_upd, hg]; exact hi.w.back hph ht hj hr, ⟨rL, hown ▸ ho, hLoff, hLX, fun hF' => ?_,
    fun h => hnF (fun h' => h (hfree.mpr h'))⟩, hi.xoff, fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hF (hfree.mp hF')
    refine ⟨hRk rL h1, ?_⟩
    rw [pl_upd, hg]
    exact ⟨h2.back hr fun l hl => hs rL h1 l (Res.owned_of_excl hl),
      h3.back hr fun l hl => hs rL h1 l (Res.owned_of_shared hl)⟩
  · by_cases e : u = t
    · subst e; rw [upd_self, hheld]; exact FHeap.disjoint_empty _
    · rw [upd_ne _ _ e]; exact hi.pdisj u
  · by_cases e : u = t
    · subst e; rw [upd_self]; exact hheld
    · rw [upd_ne _ _ e] at hu ⊢; exact hi.idle u hu
  · have hut : u ≠ t := fun e => by
      have := (hholds u).mp hu; rw [e, hnh] at this; cases this
    rw [upd_ne _ _ hut]; exact hRk _ (hi.res u ((hholds u).mp hu))

end FLock

end Zig
