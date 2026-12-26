import Proofs.Sync.Gate.Protocol

/-!
# The steps of `gatePair`'s protocol

The facts of `Proofs/Sync/Gate/Protocol.lean` that each version's walk of `main` and the waiters uses,
once for every layout and every implementation of the sync objects:

- **No deadlock** (`live_of`, `cwait_live`): until `main` broadcast, `main` is neither ended nor
  joining, and it sleeps at most at the mutex; after it, every registered waiter has its signal
  (`sat`). It discharges the `hlive` premise of `CondImpl.wait_wp`.
- **The program places** (`U_relabel`, `inv_relabel`): a thread's step in its own code at the same
  memory moves its `Ph` (and `main`'s call snapshot); the shared words and the futex queue stay.
- **The contracts' client premises** at a waiter's condition wait (`cwait_ok`: `hroom`, `hent`
  from the waiter's read of `open = false` holding the mutex, `main_pre`), and the broadcast's
  post (`bc_sated`: `FCond.SigPost.sated` with the newest registration as `hseen`, `FCond.newest_rise`).
-/

namespace Zig
namespace Gate

open Conc Conc.Proto Zig Zig.FAssn

variable {Lo : Layout} {Tgt : Type} {kidOf : Tgt → Option Ptr}

/-- A thread out of the lock's code with the part `r` at the places `x`. -/
def gO (r : Res) (x : X) : Gh := (⟨.out, r, rnil⟩, x)

theorem part_gO {r : Res} {x : X} : (L Lo).part (gO r x) = r := rfl

/-- A thread with the part `r` at the places `x` that holds the mutex and its resource `rL`. -/
def gH (r rL : Res) (x : X) : Gh := (⟨.holds, r, rL⟩, x)

theorem upd0_ne (G : ThreadId → Gh) (g : Gh) {t : ThreadId} (ht : t ≠ 0) : upd G t g 0 = G 0 :=
  upd_ne _ _ (Ne.symm ht)

/-! ## No deadlock -/

/-- `main` is at a place of `main`. -/
theorem Shape.main {Y : ThreadId → X} {m : Mem} (h : Shape Y m) : (Y 0).ph.isMain = true := by
  obtain ⟨-, ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩⟩ := h
  · rw [h0]; rfl
  · rw [h0]; rfl
  · exact h0

/-- **No deadlock while `main` is not at its joins**: `main` has not ended, it does not wait at a
join, and it sleeps at no futex (at the mutex, `Fits.noWaits`; never at the epoch, `places`). -/
theorem live_of {G : ThreadId → Gh} {m : Mem} {t : ThreadId} (hi : (proto Lo kidOf).inv G m)
    (hj : (G 0).2.ph ≠ .jn) : (proto Lo kidOf).Live t G m := by
  intro _ hall
  obtain ⟨rX, hL, hu⟩ := hi
  have hm : (G 0).2.ph.isMain = true := hu.shape.main
  have h0 : 0 < m.threads.size := by
    obtain ⟨-, ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩⟩ := hu.shape <;> rw [hs] <;> decide
  rcases hall 0 h0 with h | h | h
  · rw [h.2.1] at hm; cases hm
  · obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp h
    have e : w.1 = 0 := by simpa using he
    rcases hu.q w hw with hq | hq
    · exact (fitsL (Lo := Lo) (kidOf := kidOf)).noWaits hL hu hall
        (Array.any_eq_true'.mpr ⟨w, hw, by simp [hq]⟩)
    · obtain ⟨i, jr, e', h1, -⟩ := hu.cinv.q w hw hq
      have hw1 : ((G 0).2.c).waits = true := by
        rw [← e]; show ((C Lo).ph (G w.1)).waits = true; rw [h1]; rfl
      rw [hu.places] at hw1; cases hw1
  · exact hj h.2.1

/-- **A waiter's sleep at the condition** is no deadlock (`hlive` of `CondImpl.wait_wp`): with a
registered waiter and no signal, `main` has not broadcast (`sat`: `signals = waiters ≥ 1`). -/
theorem cwait_live (t : ThreadId) (G₁ : ThreadId → Gh) (m₁ : Mem)
    (hreg : ∃ i jr e, (C Lo).ph (G₁ t) = .reg i jr false e) (_ : (L Lo).ph (G₁ t) = .away)
    (hi : (proto Lo kidOf).inv G₁ m₁) (hs : FCond.sOf ((C Lo).lastS m₁) = 0)
    (_ : ∀ v, ((C Lo).ph (G₁ v)).sig = false) :
    (proto Lo kidOf).Live t G₁ m₁ := by
  obtain ⟨i, jr, e, hr⟩ := hreg
  obtain ⟨rX, -, hu⟩ := id hi
  refine live_of hi fun hj => ?_
  have hsat := hu.sat hj
  obtain ⟨T, hT, hw, -⟩ := hu.cinv.cnt
  have ht : t < T := Nat.lt_of_not_le fun h => by have := hT t h; rw [hr] at this; cases this
  have h1 : 1 ≤ (C Lo).nreg G₁ T := by
    unfold FCond.nreg
    calc 1 = tsum T (fun u => if u = t then 1 else 0) := (tsum_point ht 1).symm
      _ ≤ _ := tsum_le fun u _ => by
        by_cases e' : u = t
        · rw [e', hr]; simp [CPh.isReg]
        · simp [e']
  unfold FCond.Sated at hsat
  omega

/-! ## The program places -/

/-- `Kid` over a change of `main`'s places that keeps the waiter it waits for. -/
theorem Kid.main {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {g₀ g₁ : Gh} (hu : u ≠ 0)
    (hK : Kid (fun v => (upd G 0 g₀ v).2) m u) (hjw : g₁.2.jw = g₀.2.jw) :
    Kid (fun v => (upd G 0 g₁ v).2) m u := by
  obtain ⟨j, hj, hk, hf⟩ := hK
  refine ⟨j, ?_, by simpa only [upd_ne _ _ hu] using hk, by simpa only [upd_ne _ _ hu] using hf⟩
  simp only [upd_self, X.joiner, hjw] at hj ⊢; exact hj

/-- **A change of thread `t`'s program place** at the same memory (or `main`'s join call), out of the
condition's code:
`U` holds with the new ghost value `g₁` given its fields that read the program places and the
lock places (the threads' shape, `hold`, `ep1`, `ent`, `reg`, `snap`, `sat`). -/
theorem U_relabel {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {v : ThreadId}
    {w w' : Option ThreadId} {t : ThreadId} {g₀ g₁ : Gh}
    (hu : U Lo (upd G t g₀) rX m) (hc₀ : g₀.2.c = .out) (hc₁ : g₁.2.c = .out)
    (hsh : Shape (fun u => (upd G t g₁ u).2) m')
    (hhold : (upd G t g₁ 0).2.ph = .hl → (upd G t g₁ 0).1.ph = .holds)
    (hep1 : (upd G t g₁ 0).2.ph.bcd = false → (Lo.WE.hist m).size = 1)
    (hent : ∀ u, ((upd G t g₁ u).2.c).crit → (upd G t g₁ 0).2.ph.preLock)
    (hreg : (upd G t g₁ 0).2.ph.bcd = false → ∀ j < ((C Lo).S.hist m).size,
      (j = 0 ∨ FCond.wOf ((C Lo).S.hist m)[j - 1]! < FCond.wOf ((C Lo).S.hist m)[j]!) →
      VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[0]!) = true ∨
      ((upd G t g₁ 0).2.ph.preLock ∧ ((∃ u, (upd G t g₁ u).1.ph = .holds ∧
          VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[u]!) = true) ∨
        (L Lo).Before m ((C Lo).S.hist m)[j]!.clock)))
    (hsnap : ∀ n, (upd G t g₁ 0).2.sz = some n → (upd G t g₁ 0).2.ph = .bc ∧ 0 < n ∧
      ∀ p, n - 1 ≤ p → p + 1 < ((C Lo).S.hist m).size →
        FCond.wOf ((C Lo).S.hist m)[p + 1]! ≤ FCond.wOf ((C Lo).S.hist m)[p]!)
    (hsat : (upd G t g₁ 0).2.ph = .jn → (C Lo).Sated m)
    (hjd : (upd G t g₁ 0).2.jd = (upd G t g₀ 0).2.jd)
    (hj : JoinCall v w w' m m' := by exact .same (u := 1) (w := none) rfl) :
    U Lo (upd G t g₁) rX m' := by
  have hI := FCond.Inv.out_upd (t := t) (g := g₁) hu.cinv (by rw [upd_self]; exact hc₀) hc₁
  rw [upd_upd] at hI
  have hcu : ∀ u, (upd G t g₁ u).2.c = (upd G t g₀ u).2.c := fun u => by
    by_cases e : u = t
    · rw [e, upd_self, upd_self, hc₀, hc₁]
    · rw [upd_ne _ _ e, upd_ne _ _ e]
  have hxc : ∀ u, (upd G t g₁ u).2.c ≠ .out → _ := fun u hu' => by
    by_cases e : u = t
    · rw [e, upd_self] at hu'; exact absurd hc₁ hu'
    · have := hu.xc u; rw [upd_ne _ _ e] at this hu'; exact this hu'
  rcases hj with ⟨rfl, -⟩ | ⟨-, rec, hr, rfl⟩
  · refine ⟨hsh, hu.io, hu.rest, hu.blk, hu.ws, hu.we, hI, by rw [hcu]; exact hu.places, hhold,
      hep1, by rw [hcu]; exact hu.epB, hent, hreg, hsnap, hsat, hu.q, fun u hu' => ?_,
      fun u => by rw [hjd]; exact hu.jn u, hu.jc⟩
    have := hxc u hu'
    by_cases e : u = t
    · rw [e, upd_self] at hu'; exact absurd hc₁ hu'
    · rw [upd_ne _ _ e]; exact this
  · refine ⟨hsh, hu.io.claim, hu.rest.claim, hu.blk.claim, hu.ws.claim, hu.we.claim, hI.claim,
      by rw [hcu]; exact hu.places, hhold,
      hep1, by rw [hcu]; exact hu.epB, hent, hreg, hsnap, hsat, hu.q, fun u hu' => ?_,
      fun u => by rw [hjd, joinedB_claimed hr]; exact hu.jn u, by rw [joinedB_claimed hr]; exact hu.jc⟩
    have := hxc u hu'
    by_cases e : u = t
    · rw [e, upd_self] at hu'; exact absurd hc₁ hu'
    · rw [upd_ne _ _ e]; exact this

/-- **A change of `t`'s program place at the same lock place** keeps the protocol's invariant,
given `U` after it (`U_relabel`) and the same mutex resource. -/
theorem inv_relabel {G : ThreadId → Gh} {m m' : Mem} {v : ThreadId} {w w' : Option ThreadId} {t : ThreadId} {g₀ g₁ : Gh}
    (hi : (proto Lo kidOf).inv (upd G t g₀) m) (h1 : g₁.1 = g₀.1)
    (hR : R Lo (fun u => (upd G t g₁ u).2) = R Lo (fun u => (upd G t g₀ u).2))
    (hU : ∀ rX, (L Lo).Inv (upd G t g₀) rX m → U Lo (upd G t g₀) rX m →
      U Lo (upd G t g₁) rX m')
    (hj : JoinCall v w w' m m' := by exact .same (u := 1) (w := none) rfl) :
    (proto Lo kidOf).inv (upd G t g₁) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hL' := hL.relabel (t := t) (g := g₁) (by rw [upd_self]; show g₁.1.ph = g₀.1.ph; rw [h1])
    (by rw [upd_self]; show g₁.1.part = g₀.1.part; rw [h1])
    (by rw [upd_self]; show g₁.1.held = g₀.1.held; rw [h1])
    (fun r hR' => by
      rw [upd_upd]
      show R Lo (fun u => (upd G t g₁ u).2) r
      rw [hR]; exact hR')
  rw [upd_upd] at hL'
  exact ⟨rX, hj.keep hL' fun _ hr => hL'.claim hr, hU rX hL hu⟩

/-- Two threads do not hold the mutex. -/
theorem one_holder {G : ThreadId → Gh} {rX : Res} {m : Mem} (hL : (L Lo).Inv G rX m)
    {u v : ThreadId} (hu : (G u).1.ph = .holds) (hv : (G v).1.ph = .holds) : u = v :=
  hL.w.one u v (LPh.held_of_holds hu) (LPh.held_of_holds hv)

/-- `R` after a change of `main`'s place with the same `open`. -/
theorem R_upd0 {G : ThreadId → Gh} {g₀ g₁ : Gh} (h : g₁.2.ph.hasOpen = g₀.2.ph.hasOpen) :
    R Lo (fun u => (upd G 0 g₁ u).2) = R Lo (fun u => (upd G 0 g₀ u).2) := by
  unfold R nOf
  simp only [upd_self, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0),
    upd_ne _ _ (by decide : (2 : ThreadId) ≠ 0), h]

/-- `R` after a change of a waiter's place with the same count. -/
theorem R_updK {G : ThreadId → Gh} {t : ThreadId} {g₀ g₁ : Gh} (ht : t = 1 ∨ t = 2)
    (h : g₁.2.ph.counted = g₀.2.ph.counted) :
    R Lo (fun u => (upd G t g₁ u).2) = R Lo (fun u => (upd G t g₀ u).2) := by
  unfold R nOf
  rcases ht with rfl | rfl <;>
    simp only [upd_self, upd_ne _ _ (by decide : (0 : ThreadId) ≠ 1),
      upd_ne _ _ (by decide : (0 : ThreadId) ≠ 2), upd_ne _ _ (by decide : (2 : ThreadId) ≠ 1),
      upd_ne _ _ (by decide : (1 : ThreadId) ≠ 2), h]

/-! ## `main`'s places -/

/-- **`main` takes the mutex** (`run → hl`): no thread is in the condition's critical code (it
would hold the mutex), and every registration happened before `main` (its holder or its
release, `reg`). `hL`: the lock's invariant with `main` holding. -/
theorem U_hl {G : ThreadId → Gh} {rX rX' : Res} {m : Mem} {rM rL rL' : Res}
    (hL : (L Lo).Inv (upd G 0 (gH rM rL' { ph := .run })) rX' m)
    (hu : U Lo (upd G 0 (gH rM rL { ph := .run })) rX m) :
    U Lo (upd G 0 (gH rM rL { ph := .hl })) rX m := by
  have hh : (upd G 0 (gH rM rL' { ph := .run }) 0).1.ph = .holds := by rw [upd_self]; rfl
  have hhu : ∀ u, (upd G 0 (gH rM rL { ph := .run }) u).1.ph = .holds →
      (upd G 0 (gH rM rL' { ph := .run }) u).1.ph = .holds := fun u h => by
    by_cases e : u = 0
    · rw [e]; exact hh
    · rw [upd_ne _ _ e] at h ⊢; exact h
  have hnc : ∀ u, ((upd G 0 (gH rM rL { ph := .run }) u).2.c).crit = false := fun u => by
    cases hc : ((upd G 0 (gH rM rL { ph := .run }) u).2.c).crit
    · rfl
    · have h0 := one_holder hL (hhu u (hu.cinv.crit u hc)) hh
      rw [h0, upd_self] at hc; cases hc
  obtain ⟨h00, ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ | ⟨hs, -, -, -, hk1, hk2, hy⟩⟩ := hu.shape
  · simp only [upd_self] at hy0; cases hy0
  · simp only [upd_self] at hy0; cases hy0
  refine U_relabel (g₁ := gH rM rL { ph := .hl }) hu rfl rfl ⟨h00, .inr (.inr ⟨hs,
      (by simp only [upd_self]; rfl), (by simp only [upd_self]; intro h; cases h),
      (by simp only [upd_self]; intro h; cases h), hk1.main (by decide) rfl, hk2.main (by decide) rfl,
      fun u hu' => by
        have := hy u hu'
        simp only [upd_ne _ _ (by unfold ThreadId at *; omega : u ≠ 0)] at this ⊢; exact this⟩)⟩
    (fun _ => by rw [upd_self]; rfl) (fun _ => hu.ep1 (by rw [upd_self]; rfl))
    (fun u hc => ?_) (fun _ j hj hr => ?_) (fun n h => by rw [upd_self] at h; cases h)
    (fun h => by rw [upd_self] at h; cases h) (by rw [upd_self, upd_self]; rfl)
  · by_cases e : u = 0
    · rw [e, upd_self] at hc; cases hc
    · rw [upd_ne _ _ e] at hc
      have := hnc u; rw [upd_ne _ _ e] at this; rw [this] at hc; cases hc
  · refine .inl ?_
    rcases hu.reg (by rw [upd_self]; rfl) j hj hr with h' | ⟨-, ⟨u, hu', hle⟩ | ⟨k, l, hl, hle, -⟩⟩
    · exact h'
    · have := one_holder hL (hhu u hu') hh; subst this; exact hle
    · exact VClock.le_trans hle ((hL.w.rel k l hl).2 0 (LPh.held_of_holds hh))

/-- `main` after its `lock`: it holds the mutex, at `hl`. -/
theorem inv_hl {G : ThreadId → Gh} {m : Mem} {rM rL : Res}
    (hi : (proto Lo kidOf).inv (upd G 0 (gH rM rL { ph := .run })) m) :
    (proto Lo kidOf).inv (upd G 0 (gH rM rL { ph := .hl })) m :=
  inv_relabel hi rfl (R_upd0 rfl) fun _ hL hu => U_hl hL hu

/-- **`main`'s program place moves** past its lock (`hl → opn → out → bc → jn`): out of the
condition's code, it is past every critical thread (`ent`), and every registration happened
before it (`reg`). The new place gives `hold`, `snap` and `sat`. The move may be `main`'s join call
(`hj`, `hK`). -/
theorem U_main {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {v : ThreadId} {w w' : Option ThreadId} {a₀ a₁ : FLG} {x₀ x₁ : X}
    (hu : U Lo (upd G 0 (a₀, x₀)) rX m) (hc₀ : x₀.c = .out) (hc₁ : x₁.c = .out)
    (hp₀ : x₀.ph.preLock = false) (hm : x₁.ph.isMain = true) (hp₁ : x₁.ph.preLock = false)
    (hhold : x₁.ph = .hl → a₁.ph = .holds)
    (hep1 : x₁.ph.bcd = false → x₀.ph.bcd = false)
    (hsnap : ∀ n, x₁.sz = some n → x₁.ph = .bc ∧ 0 < n ∧
      ∀ p, n - 1 ≤ p → p + 1 < ((C Lo).S.hist m).size →
        FCond.wOf ((C Lo).S.hist m)[p + 1]! ≤ FCond.wOf ((C Lo).S.hist m)[p]!)
    (hsat : x₁.ph = .jn → (C Lo).Sated m) (hjd : x₁.jd = x₀.jd)
    (hK : ∀ u, u ≠ 0 → Kid (fun v => (upd G 0 (a₀, x₀) v).2) m u →
      Kid (fun v => (upd G 0 (a₁, x₁) v).2) m' u := by exact fun _ hu h => h.main hu rfl)
    (hj : JoinCall v w w' m m' := by exact .same (u := 1) (w := none) rfl) (hv : v ≠ 0 := by decide) :
    U Lo (upd G 0 (a₁, x₁)) rX m' := by
  have hm0 : x₀.ph.isMain = true := by
    have := hu.shape.main; simpa only [upd_self] using this
  obtain ⟨h00, ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ | ⟨hs, -, -, -, hk1, hk2, hy⟩⟩ := hu.shape
  · simp only [upd_self] at hy0; rw [hy0] at hp₀; cases hp₀
  · simp only [upd_self] at hy0; rw [hy0] at hp₀; cases hp₀
  have hcu : ∀ u, (upd G 0 (a₁, x₁) u).2.c = (upd G 0 (a₀, x₀) u).2.c := fun u => by
    by_cases e : u = 0
    · rw [e, upd_self, upd_self]; exact hc₁.trans hc₀.symm
    · rw [upd_ne _ _ e, upd_ne _ _ e]
  refine U_relabel (g₁ := (a₁, x₁)) hu hc₀ hc₁ ⟨(hj.ne (Ne.symm hv)).trans h00, .inr (.inr ⟨hj.size.trans hs,
      (by simp only [upd_self]; exact hm),
      (by simp only [upd_self]; intro h; rw [h] at hp₁; cases hp₁),
      (by simp only [upd_self]; intro h; rw [h] at hp₁; cases hp₁),
      hK 1 (by decide) hk1, hK 2 (by decide) hk2,
      fun u hu' => by
        have := hy u hu'
        simp only [upd_ne _ _ (by unfold ThreadId at *; omega : u ≠ 0)] at this ⊢; exact this⟩)⟩
    (fun h => by rw [upd_self] at h ⊢; exact hhold h)
    (fun h => by
      rw [upd_self] at h; have := hu.ep1; rw [upd_self] at this; exact this (hep1 h))
    (fun u hc => by
      rw [hcu] at hc; have := hu.ent u hc; rw [upd_self] at this; rw [hp₀] at this; cases this)
    (fun hb j hj hr => by
      rw [upd_self] at hb
      have := hu.reg (by rw [upd_self]; exact hep1 hb) j hj hr
      rw [upd_self, hp₀] at this
      exact .inl (this.resolve_right fun h => by cases h.1))
    (fun n h => by rw [upd_self] at h ⊢; exact hsnap n h)
    (fun h => by rw [upd_self] at h; exact hsat h) (by rw [upd_self, upd_self]; exact hjd) hj

/-- `main`'s store of `open` holding the mutex (`hl → opn`; the obligation of `FLock.Fits.wp_hold`
after `U_stepIn`). -/
theorem U_opn {G : ThreadId → Gh} {rX : Res} {m : Mem} {rM r : Res}
    (hu : U Lo (upd G 0 (gH rM r { ph := .hl })) rX m) :
    U Lo (upd G 0 (gH rM r { ph := .opn })) rX m :=
  U_main hu rfl rfl rfl rfl rfl (fun h => by cases h) (fun _ => rfl) (fun _ h => by cases h)
    (fun h => by cases h) rfl

/-- `main` after its `unlock` at `opn`: out of the mutex, before its `broadcast`. -/
theorem inv_out {G : ThreadId → Gh} {m : Mem} {rM : Res}
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .opn })) m) :
    (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .out })) m :=
  inv_relabel hi rfl (R_upd0 rfl) fun _ _ hu =>
    U_main hu rfl rfl rfl rfl rfl (fun h => by cases h) (fun _ => rfl) (fun _ h => by cases h)
      (fun h => by cases h) rfl

/-- `main` at its `broadcast`'s call takes the snapshot of the state's writes (`snap`). -/
theorem inv_bc {G : ThreadId → Gh} {m : Mem} {rM : Res}
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .out })) m) :
    (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .bc, sz := some ((C Lo).S.hist m).size })) m :=
  inv_relabel hi rfl (R_upd0 rfl) fun _ _ hu =>
    U_main hu rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
      (fun n h => by
        obtain rfl := Option.some.inj h
        exact ⟨rfl, hu.cinv.spos, fun p hp1 hp2 => by omega⟩)
      (fun h => by cases h) rfl

/-- `main` after its `broadcast` (with any snapshot), the state sated (`bc_sated`): to its joins. -/
theorem inv_jn {G : ThreadId → Gh} {m : Mem} {rM : Res} {z : Option Nat}
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .bc, sz := z })) m) (hs : (C Lo).Sated m) :
    (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .jn })) m :=
  inv_relabel hi rfl (R_upd0 rfl) fun _ _ hu =>
    U_main hu rfl rfl rfl rfl rfl (fun h => by cases h) (fun h => by cases h)
      (fun _ h => by cases h) (fun _ => hs) rfl

/-- **`main`'s join call** of waiter `v` at its joins: it consumes the handle and waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {rM : Res} {k : Nat} {v : ThreadId} {rec : ThreadRec}
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .jn, jd := k })) m) (hc : m.current = 0)
    (hv : v ≠ 0) (hr : m.threads[v]? = some rec) :
    (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .jn, jd := k, jw := some v })) (m.claimed v rec) := by
  refine inv_relabel hi rfl (R_upd0 rfl) (fun _ _ hu => U_main hu rfl rfl rfl rfl rfl
    (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h)
    (fun _ => hu.sat (by rw [upd_self]; rfl)) rfl (fun u hu0 ⟨j, h, hk, hf⟩ => ?_)
    (.call (w := none) hr rfl) hv) (.call (w := none) hr rfl)
  refine ⟨j, ?_, by simpa only [upd_ne _ _ hu0] using hk, by simpa only [upd_ne _ _ hu0] using hf⟩
  simp only [upd_self] at h ⊢
  by_cases e : u = v
  · subst e; rw [claimed_rec hr, hc]; rw [h] at hr; cases hr; simp [gO, X.joiner]
  · rw [claimed_ne e, h]; simp [gO, X.joiner, Ne.symm e]

/-! ## The waiters' places -/

/-- A waiter's `Kid` after a change of a thread's place at a waiter's place. -/
theorem Kid_upd {G : ThreadId → Gh} {m : Mem} {t u : ThreadId} {g₀ g₁ : Gh} (ht : t ≠ 0)
    (hK : Kid (fun v => (upd G t g₀ v).2) m u) (hk₁ : g₁.2.ph.isKid = true)
    (hf : g₀.2.ph = .fin → g₁.2.ph = .fin) : Kid (fun v => (upd G t g₁ v).2) m u := by
  unfold Kid at hK ⊢
  obtain ⟨j, hj, hk, hjf⟩ := hK
  simp only [upd_ne _ _ (Ne.symm ht)] at hj ⊢
  by_cases e : u = t
  · rw [e] at hj hk hjf ⊢
    simp only [upd_self] at hk hjf ⊢
    exact ⟨j, hj, hk₁, fun h => hf (hjf h)⟩
  · simp only [upd_ne _ _ e] at hk hjf ⊢
    exact ⟨j, hj, hk, hjf⟩

/-- The threads' shape after a waiter's change of place among the waiters' places. -/
theorem Shape.kid_upd {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {g₀ g₁ : Gh}
    (h : Shape (fun u => (upd G t g₀ u).2) m) (ht : t ≠ 0) (hk₀ : g₀.2.ph.isKid = true)
    (hk₁ : g₁.2.ph.isKid = true) (hf : g₀.2.ph = .fin → g₁.2.ph = .fin) :
    Shape (fun u => (upd G t g₁ u).2) m := by
  have hrest : ∀ k, k ≤ t → (∀ u, k ≤ u → (fun u => (upd G t g₀ u).2) u = {}) → False :=
    fun k hk hy => by
      have := hy t hk; simp only [upd_self] at this; rw [this] at hk₀; exact absurd hk₀ (by decide)
  have hz : ∀ k, t < k → (∀ u, k ≤ u → (fun u => (upd G t g₀ u).2) u = {}) →
      ∀ u, k ≤ u → (fun u => (upd G t g₁ u).2) u = {} := fun k hk hy u hu => by
    have := hy u hu
    simp only [upd_ne _ _ (by unfold ThreadId at *; omega : u ≠ t)] at this ⊢; exact this
  have h0 : (upd G t g₁ 0).2 = (upd G t g₀ 0).2 := by rw [upd0_ne _ _ ht, upd0_ne _ _ ht]
  obtain ⟨h00, ⟨hs, hy0, hy⟩ | ⟨hs, hy0, hk1, hy⟩ | ⟨hs, hy0, hy1, hy2, hk1, hk2, hy⟩⟩ := h
  · exact (hrest 1 (by unfold ThreadId at *; omega) hy).elim
  · have ht1 : t < 2 := Nat.lt_of_not_le fun h => hrest 2 h hy
    exact ⟨h00, .inr (.inl ⟨hs, by simp only [h0]; exact hy0, Kid_upd ht hk1 hk₁ hf, hz 2 ht1 hy⟩)⟩
  · have ht3 : t < 3 := Nat.lt_of_not_le fun h => hrest 3 h hy
    exact ⟨h00, .inr (.inr ⟨hs, by simp only [h0]; exact hy0, by simp only [h0]; exact hy1,
      by simp only [h0]; exact hy2, Kid_upd ht hk1 hk₁ hf, Kid_upd ht hk2 hk₁ hf, hz 3 ht3 hy⟩)⟩

/-- **A waiter's program place moves** among the waiters' places (`lk → wl → cnt → fin`), out of
the condition's code, with the same holder status: `main`'s fields stay. -/
theorem U_kid {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {a₀ a₁ : FLG} {x₀ x₁ : X}
    (ht : t ≠ 0) (hu : U Lo (upd G t (a₀, x₀)) rX m) (hc₀ : x₀.c = .out) (hc₁ : x₁.c = .out)
    (hk₀ : x₀.ph.isKid = true) (hk₁ : x₁.ph.isKid = true) (hf : x₀.ph = .fin → x₁.ph = .fin)
    (ha : a₀.ph = .holds → a₁.ph = .holds) :
    U Lo (upd G t (a₁, x₁)) rX m := by
  have h0 : ∀ a x, upd G t (a, x) 0 = G 0 := fun _ _ => upd0_ne _ _ ht
  refine U_relabel hu hc₀ hc₁ (Shape.kid_upd hu.shape ht hk₀ hk₁ hf)
    (fun h => by rw [h0] at h ⊢; have := hu.hold; rw [h0] at this; exact this h)
    (fun h => by rw [h0] at h; have := hu.ep1; rw [h0] at this; exact this h)
    (fun u hc => ?_) (fun hb j hj hr => ?_)
    (fun n h => by rw [h0] at h ⊢; have := hu.snap n; rw [h0] at this; exact this h)
    (fun h => by rw [h0] at h; have := hu.sat; rw [h0] at this; exact this h)
    (by rw [h0, h0])
  · rw [h0]
    by_cases e : u = t
    · rw [e, upd_self] at hc; rw [hc₁] at hc; cases hc
    · rw [upd_ne _ _ e] at hc
      have := hu.ent u (by rw [upd_ne _ _ e]; exact hc); rw [h0] at this; exact this
  · rw [h0] at hb ⊢
    have := hu.reg (by rw [h0]; exact hb) j hj hr
    rw [h0] at this
    rcases this with h' | ⟨hl, ⟨u, hh, hle⟩ | h'⟩
    · exact .inl h'
    · refine .inr ⟨hl, .inl ⟨u, ?_, hle⟩⟩
      by_cases e : u = t
      · rw [e, upd_self] at hh ⊢; exact ha hh
      · rw [upd_ne _ _ e] at hh ⊢; exact hh
    · exact .inr ⟨hl, .inr h'⟩

theorem kid_ne {t : ThreadId} (ht : t = 1 ∨ t = 2) : t ≠ 0 := by
  rcases ht with rfl | rfl <;> decide

/-- A waiter after its `lock` (`lk → wl`), holding the mutex. -/
theorem inv_wl {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rK rL : Res} (ht : t = 1 ∨ t = 2)
    (hi : (proto Lo kidOf).inv (upd G t (gH rK rL { ph := .lk })) m) :
    (proto Lo kidOf).inv (upd G t (gH rK rL { ph := .wl })) m :=
  inv_relabel hi rfl (R_updK ht rfl) fun _ _ hu =>
    U_kid (kid_ne ht) hu rfl rfl rfl rfl (fun h => by cases h) id

/-- A waiter's store of `n + 1` holding the mutex (`wl → cnt`; the obligation of
`FLock.Fits.wp_hold` after `U_stepIn`). -/
theorem U_cnt {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {rK r : Res}
    (ht : t ≠ 0) (hu : U Lo (upd G t (gH rK r { ph := .wl })) rX m) :
    U Lo (upd G t (gH rK r { ph := .cnt })) rX m :=
  U_kid ht hu rfl rfl rfl rfl (fun h => by cases h) id

/-- **A waiter ends** after its `unlock` (`cnt`, out of the mutex → `gone`, `fin`). -/
theorem inv_fin {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rK : Res} (ht : t = 1 ∨ t = 2)
    (hi : (proto Lo kidOf).inv (upd G t (gO rK { ph := .cnt })) m) :
    (proto Lo kidOf).inv (upd G t (⟨.gone, rK, rnil⟩, { ph := .fin })) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hRk : ∀ r, (L Lo).R (upd G t (gO rK { ph := .cnt })) r →
      (L Lo).R (upd (upd G t (gO rK { ph := .cnt })) t (⟨.gone, rK, rnil⟩, { ph := .fin })) r :=
    fun r hR => by
      rw [upd_upd]
      show R Lo (fun u => (upd G t (⟨.gone, rK, rnil⟩, { ph := .fin }) u).2) r
      have e := R_updK (Lo := Lo) (G := G) (g₀ := gO rK { ph := .cnt })
        (g₁ := (⟨.gone, rK, rnil⟩, { ph := .fin })) ht rfl
      rw [e]; exact hR
  have hL' : (L Lo).Inv (upd (upd G t (gO rK { ph := .cnt })) t
      (⟨.gone, rK, rnil⟩, { ph := .fin })) rX m :=
    hL.ghost (by rw [upd_self]; rfl) (.inr (.inl rfl)) (by rw [upd_self]; rfl) rfl
      (fun h => absurd rfl h) hRk
  rw [upd_upd] at hL'
  have hU : U Lo (upd G t (⟨.gone, rK, rnil⟩, { ph := .fin })) rX m :=
    U_kid (a₀ := ⟨.out, rK, rnil⟩) (x₀ := { ph := .cnt }) (kid_ne ht) hu rfl rfl rfl rfl
      (fun h => by cases h) (fun h => by cases h)
  exact ⟨rX, hL', hU⟩

/-! ## The contracts' premises -/

/-- **A waiter holds the mutex and read `open = false`**: `main` is before its lock (at `hl` it
would hold the mutex, `hold`). -/
theorem main_pre {G : ThreadId → Gh} {rX : Res} {m : Mem} (hL : (L Lo).Inv G rX m)
    (hu : U Lo G rX m) {t : ThreadId} (ht : t ≠ 0) (hh : (G t).1.ph = .holds)
    (ho : (G 0).2.ph.hasOpen = false) : (G 0).2.ph.preLock = true := by
  have hm : (G 0).2.ph.isMain = true := hu.shape.main
  cases h : (G 0).2.ph with
  | pre | one | run => rfl
  | hl => exact absurd (one_holder hL (hu.hold h) hh).symm ht
  | _ => rw [h] at hm ho; simp [Ph.isMain, Ph.hasOpen] at hm ho

/-- **A waiter's condition wait**: the premises `hroom` and `hent` of `CondImpl.wait_wp`. The
waiter `t` holds the mutex at `wl` and read `open = false`, so `main` is before its lock
(`main_pre`); at most the two waiters are registered (`nreg_le`). -/
theorem cwait_ok {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rK rL : Res} (ht : t ≠ 0)
    (hi : (proto Lo kidOf).inv (upd G t (gH rK rL { ph := .wl })) m)
    (ho : (G 0).2.ph.hasOpen = false) :
    (∀ T, (∀ u, T ≤ u → (C Lo).ph (upd G t (gH rK rL { ph := .wl }) u) = .out) →
      (C Lo).nreg (upd G t (gH rK rL { ph := .wl })) T < 65535) ∧
    (∀ rX, U Lo (upd G t (gH rK rL { ph := .wl })) rX m →
      (C Lo).Inv (L Lo) (upd G t ((C Lo).set (gH rK rL { ph := .wl }) .en)) m →
      U Lo (upd G t ((C Lo).set (gH rK rL { ph := .wl }) .en)) rX m) := by
  obtain ⟨rX₀, hL, hu⟩ := hi
  have hpre : (G 0).2.ph.preLock = true := by
    have := main_pre hL hu ht (by rw [upd_self]; rfl) (by rw [upd0_ne _ _ ht]; exact ho)
    rwa [upd0_ne _ _ ht] at this
  refine ⟨fun T _ => Nat.lt_of_le_of_lt
    (nreg_le (fun u hr => hu.kid_of_waits (CPh.isReg_waits hr)) T) (by decide), fun rX hU hI => ?_⟩
  -- `t` enters the critical code; every other place stays
  have hX : ∀ u, u ≠ t → (upd G t ((C Lo).set (gH rK rL { ph := .wl }) .en) u) =
      (upd G t (gH rK rL { ph := .wl }) u) := fun u h => by rw [upd_ne _ _ h, upd_ne _ _ h]
  have hXt : (upd G t ((C Lo).set (gH rK rL { ph := .wl }) .en) t).2 = { ph := .wl, c := .en } := by
    rw [upd_self]; rfl
  have hX1 : ∀ u, (upd G t ((C Lo).set (gH rK rL { ph := .wl }) .en) u).1 =
      (upd G t (gH rK rL { ph := .wl }) u).1 := fun u => by
    by_cases e : u = t
    · rw [e, upd_self, upd_self]; rfl
    · rw [hX u e]
  have hph : ∀ u, (upd G t ((C Lo).set (gH rK rL { ph := .wl }) .en) u).2.ph =
      (upd G t (gH rK rL { ph := .wl }) u).2.ph := fun u => by
    by_cases e : u = t
    · rw [e, hXt, upd_self]; rfl
    · rw [hX u e]
  have h0 := hX 0 (Ne.symm ht)
  refine ⟨Shape.congr hU.shape rfl hph (by rw [h0]) (fun u hfr => ?_), hU.io, hU.rest, hU.blk,
    hU.ws, hU.we, hI, by rw [h0]; exact hU.places, by rw [h0]; exact hU.hold,
    by rw [h0]; exact hU.ep1, by rw [h0]; exact hU.epB, fun u hc => ?_,
    fun hb j hj hr => ?_, by rw [h0]; exact hU.snap, by rw [h0]; exact hU.sat, hU.q,
    fun u hu' => ?_, by rw [h0]; exact hU.jn, hU.jc⟩
  · by_cases e : u = t
    · rw [e, upd_self] at hfr; rcases hfr with h | h <;> cases h
    · rw [hX u e]
  · rw [h0]
    by_cases e : u = t
    · rw [upd0_ne _ _ ht]; exact hpre
    · rw [hX u e] at hc; exact hU.ent u hc
  · rw [h0] at hb ⊢
    rcases hU.reg hb j hj hr with h' | ⟨hl, h' | h'⟩
    · exact .inl h'
    · obtain ⟨u, hh, hle⟩ := h'
      exact .inr ⟨hl, .inl ⟨u, by rw [hX1]; exact hh, hle⟩⟩
    · exact .inr ⟨hl, .inr h'⟩
  · by_cases e : u = t
    · rw [e, hXt]; exact .inl rfl
    · rw [hX u e] at hu' ⊢; exact hU.xc u hu'

/-- **The broadcast sates the state** (`FCond.SigPost.sated`): at `main`'s call (at `out`, before
its relabel to `bc` with the call snapshot), the newest registration (or the state's first write)
happened before `main` (`reg`); no registration follows it in the call's writes, nor after them
(`snap`). -/
theorem bc_sated {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} (hu : U Lo G rX m)
    (h0 : (G 0).2.ph = .out) (hu' : U Lo G' rX' m')
    (hz : (G' 0).2.sz = some ((C Lo).S.hist m).size)
    (hp : (C Lo).SigPost ((C Lo).S.hist m) (m.clocks[0]!) true m') : (C Lo).Sated m' := by
  have hpos := hu.cinv.spos
  obtain ⟨jr, hjr, hr, hle⟩ := FCond.newest_rise (fun j => FCond.wOf ((C Lo).S.hist m)[j]!) _ hpos
  have hseen := (hu.reg (by rw [h0]; rfl) jr hjr hr).resolve_right fun h => by
    rw [h0] at h; exact absurd h.1 (by decide)
  obtain ⟨-, -, hsn⟩ := hu'.snap _ hz
  refine FCond.SigPost.sated hp hu'.cinv hjr hseen fun p hp1 hp2 => ?_
  by_cases hpn : p + 1 < ((C Lo).S.hist m).size
  · rw [hp.1.get hpn, hp.1.get (by omega)]; exact hle p hp1 hpn
  · exact hsn p (by omega) hp2

end Gate
end Zig
