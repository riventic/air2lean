import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Thread.TurnCost

/-!
# The turns of a lock's code

Why a thread that waits for a lock does not wait forever (`docs/research/C13.md` §The lock). A
protocol with the lock `L` counts turns by `FLock.Counts L P B`, where `B` bounds the number of
threads:

* **Due** is the thread that holds the lock or is about to wake a waiter (`FLock.Acts`). It never
  waits in the lock's code, so it can go on, and it pays for each of its stops.
* **The cost** is the turns that the threads hold (`Conc.Proto.turnCost`), and next to them
  `FLock.waits`: `B` while a thread is due, else the number of threads at the lock's futex wait.

So a thread in the lock's code pays or is covered at each stop:

| Step | Covered by |
|---|---|
| `lock`'s first try, and the stop after it fails | a turn each (`Covered.of_pay`): a strong `cmpxchg` may fail on an old message while the lock is free |
| an `xchg` that finds the lock taken, then the futex wait | the holder is due (`Covered.of_acts`) |
| the wait returns | the holder is due, or the lock is free: then `waits` falls by one (`Covered.of_wait`) |
| `unlock`'s `xchg` and its wake | a turn each |

A turn pays `B + 1`, so it also covers what an acquire adds to `waits`. A client therefore counts its
calls of `lock` and `unlock` and never the retries, and the lock needs no ghost state of its own.
A thread falls asleep only while the word is not `0`, so while the holder is due (`Proto.StopOk`).
-/

namespace Zig

open Conc Proto LockWord

namespace FLock

variable {γ : Type} (L : FLock γ)

/-- The thread must act for the lock: it holds it, or it is about to wake a waiter. -/
def Acts (g : γ) : Prop := (L.ph g).held = true ∨ L.ph g = .wake

instance : DecidablePred L.Acts := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- What the turn cost counts next to the turns: `B` while a thread is due, else the threads at the
futex wait (module doc). -/
def waits (B N : Nat) (G : ThreadId → γ) : Nat :=
  if ∃ u < N, L.Acts (G u) then B else tsum N fun u => if L.ph (G u) = .wait then 1 else 0

/-- **The protocol counts the turns of a program with the lock** and at most `B` threads (module
doc). -/
structure Counts {Tgt : Type} (P : Proto Tgt γ) (B : Nat) : Prop where
  cost : P.cost = some (turnCost L.part B (L.waits B))
  due : ∀ G u, P.due G u ↔ L.Acts (G u)
  size : ∀ G m, P.inv G m → m.threads.size ≤ B

variable {L} {Tgt : Type} {P : Proto Tgt γ} {B N : Nat} {t : ThreadId} {G : ThreadId → γ} {g : γ}

theorem not_acts_of_wait (h : L.ph g = .wait) : ¬ L.Acts g := by
  rintro (h' | h') <;> rw [h] at h' <;> cases h'

theorem not_acts_of_spin (h : L.ph g = .spin) : ¬ L.Acts g := by
  rintro (h' | h') <;> rw [h] at h' <;> cases h'

theorem not_acts_of_out (h : L.ph g = .out) : ¬ L.Acts g := by
  rintro (h' | h') <;> rw [h] at h' <;> cases h'

theorem not_acts_of_gone (h : L.ph g = .gone) : ¬ L.Acts g := by
  rintro (h' | h') <;> rw [h] at h' <;> cases h'

/-- Some thread is due while the lock is not free. -/
theorem acts_of_not_free (h : ¬ L.Free G) : ∃ u, L.Acts (G u) :=
  Classical.byContradiction fun hn => h fun u hu => hn ⟨u, .inl hu⟩

theorem Counts.due_iff (hC : L.Counts P B) (hfin : ∀ g, P.fin g → L.ph g = .gone)
    (G : ThreadId → γ) (u : ThreadId) : P.Due G u ↔ L.Acts (G u) :=
  ⟨fun h => (hC.due _ _).mp h.1, fun h => ⟨(hC.due _ _).mpr h, fun hf =>
    not_acts_of_gone (hfin _ hf) h⟩⟩

/-- A stop that a turn pays. -/
theorem _root_.Zig.Conc.Proto.Covered.of_pay (hC : P.cost = none ∨ L.Counts P B ∧ t < N ∧
    (L.part g).turns + 1 ≤ (L.part (G t)).turns) : P.Covered t N G g :=
  hC.elim .of_none fun h => .pay h.1.cost h.2.1 h.2.2

/-- A stop while another thread is due. -/
theorem _root_.Zig.Conc.Proto.Covered.of_acts (hfin : ∀ g, P.fin g → L.ph g = .gone)
    (hC : P.cost = none ∨ L.Counts P B ∧ t < N ∧ (L.part g).turns ≤ (L.part (G t)).turns)
    (hn : ¬ L.Acts (G t)) (hu : ∃ u < N, L.Acts (G u)) : P.Covered t N G g :=
  hC.elim .of_none fun ⟨hC, ht, h⟩ => .excuse hC.cost (hC.due_iff hfin) ht h (by
    have : L.waits B N G = B := by unfold waits; exact ite_eq_left hu
    rw [this, Nat.min_self]; exact Nat.min_le_left _ _) hn hu

/-- A thread that leaves the futex wait to try again: another thread is due, or one thread less
waits. -/
theorem _root_.Zig.Conc.Proto.Covered.of_wait (hfin : ∀ g, P.fin g → L.ph g = .gone)
    (hC : P.cost = none ∨ L.Counts P B ∧ t < N ∧ (L.part g).turns ≤ (L.part (G t)).turns)
    (hN : P.cost = none ∨ N ≤ B) (hw : L.ph (G t) = .wait) (hg : L.ph g = .spin) :
    P.Covered t N G g := by
  rcases hC with hc | hC
  · exact .of_none hc
  by_cases hu : ∃ u < N, L.Acts (G u)
  · exact .of_acts hfin (.inr hC) (not_acts_of_wait hw) hu
  obtain ⟨hC, ht, h⟩ := hC
  have hN : N ≤ B := hN.resolve_left fun h => by rw [hC.cost] at h; cases h
  refine .of_lt hC.cost ht h ?_
  have hu' : ¬ ∃ u < N, L.Acts (upd G t g u) := fun ⟨u, hu', ha⟩ => by
    by_cases hut : u = t
    · subst hut; rw [upd_self] at ha; exact not_acts_of_spin hg ha
    · rw [upd_ne _ _ hut] at ha; exact hu ⟨u, hu', ha⟩
  unfold waits
  rw [ite_eq_right hu, ite_eq_right hu']
  have hs := tsum_upd (g := fun u => if L.ph (G u) = .wait then 1 else 0)
    (g' := fun u => if L.ph (upd G t g u) = .wait then 1 else 0) ht
    fun u hu => by rw [upd_ne _ _ hu]
  simp only [upd_self, hw, hg, ↓reduceIte, reduceCtorEq] at hs
  have hle : tsum N (fun u => if L.ph (G u) = .wait then 1 else 0) ≤ N :=
    Nat.le_trans (tsum_le fun u _ => show _ ≤ (fun _ => 1) u by dsimp only; split <;> omega)
      (Nat.le_of_eq (tsum_one N))
  rw [Nat.min_eq_right (Nat.le_trans hle hN), Nat.min_eq_right (by omega)]
  omega

variable {K : FPrim γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {m : Mem}

/-- A stop in the lock's code while the lock is not free: its holder is due. -/
theorem Fits.covered_of_not_free (hP : L.Fits K P U ok)
    (hC : P.cost = none ∨ L.Counts P B ∧ (L.part g).turns ≤ (L.part (G t)).turns)
    (hi : P.inv G m) (hn : ¬ L.Acts (G t)) (hng : L.ph (G t) ≠ .gone) (hF : ¬ L.Free G) :
    P.Covered t m.threads.size G g := by
  obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
  obtain ⟨u, hu⟩ := not_free_iff.mp hF
  exact .of_acts hP.fin (hC.imp_right fun h => ⟨h.1, (hiL.ht hng).1, h.2⟩) hn
    ⟨u, (hiL.ht (t := u) (LPh.ne_gone_of_held hu)).1, .inl hu⟩

/-- **A thread falls asleep at the lock's futex wait only while another thread is due**: the word
is not `0`, so a thread holds the lock. -/
theorem Counts.stopOk_wait (hC : L.Counts P B) (hP : L.Fits K P U ok) (hc1 : L.c ≠ 1)
    (hg : L.ph g = .wait) {cr : Nat → (ThreadId → γ) → Nat} :
    P.StopOk cr t (.wait L.ptr (BitVec.ofNat 32 L.c) false) g 0 := by
  refine ⟨fun hf => (nomatch hg.symm.trans (hP.fin _ hf)), fun G m hG _ _ hd =>
    not_acts_of_wait (g := G t) (by rw [hG]; exact hg) ((hC.due_iff hP.fin _ _).mp hd),
    fun G m m' hG hi hi' hs _ => ?_⟩
  obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
  have := hiL.w.hasWord (u := t) (by show (L.ph (G t)).busy = _; rw [hG, hg]; rfl)
  obtain ⟨rX', hiL', -⟩ := (hP.inv _ _).mp hi'
  obtain ⟨u, hu⟩ := hiL.w.held_of_sleep hc1 hs
  exact ⟨u, (hiL'.ht (t := u) (LPh.ne_gone_of_held hu)).1, (hC.due_iff hP.fin _ _).mpr (.inl hu)⟩

/-- **A live thread gives up turns** of its part `r.addTurns a`. -/
theorem Fits.dropTurns (hP : L.Fits K P U ok) {r : Res} {a b : Nat} (hi : P.inv (upd G t g) m)
    (hr : L.part g = r.addTurns a) (hg : L.ph g ≠ .gone) (hab : b ≤ a)
    (hc : a = b ∨ m.current = t) : P.inv (upd G t (L.setPart g (r.addTurns b))) m := by
  rcases hc with rfl | hc
  · rwa [← hr, L.setPart_self]
  · obtain ⟨_, rfl, h⟩ := hP.eupdPart hi hc hg (by rw [hr]; exact EUpd.addTurns_drop r hab)
    exact h

/-- A new thread that is not in the lock's code adds nothing to `waits`. -/
theorem waits_new {g₀ : γ} (h : L.ph g₀ = .out) :
    L.waits B (N + 1) (upd G N g₀) = L.waits B N G := by
  have hiff : (∃ u < N + 1, L.Acts (upd G N g₀ u)) ↔ ∃ u < N, L.Acts (G u) := by
    constructor
    · rintro ⟨u, hu, ha⟩
      by_cases huN : u = N
      · subst huN; rw [upd_self] at ha; exact (not_acts_of_out h ha).elim
      · rw [upd_ne _ _ huN] at ha; exact ⟨u, by omega, ha⟩
    · rintro ⟨u, hu, ha⟩
      exact ⟨u, by omega, by rwa [upd_ne _ _ (Nat.ne_of_lt hu)]⟩
  unfold waits
  simp only [hiff]
  split
  · rfl
  · rw [tsum_succ, upd_self, h]
    simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero]
    exact tsum_congr fun u hu => by rw [upd_ne _ _ (Nat.ne_of_lt hu)]

end FLock

end Zig
