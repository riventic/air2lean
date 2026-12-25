import Proofs.Shared.Late.Protocol

/-!
# The steps of the second phase of `late`

The facts of `Proofs/Shared/Late/Protocol.lean` that the walks of `main`, the bystander and the producer
use, once for every layout and every implementation of the sync objects:

- **No deadlock**: while the producer has not ended, a sleeping thread is not the last one
  (`live_of`, for `main`'s condition wait); while the event is not set, neither is the bystander
  (`live_unset`): `main` may sleep at the condition at the same time, and then the producer has
  still to run or its signal is pending (`FCond.Inv.noDeadlock`).
- **The program places** (`U_relabel` and the `inv_…` lemmas): a thread's step in its own code at the
  same memory moves its `Ph` (and the producer's call snapshot); the shared words and the futex queue
  stay.
- **`main`'s spawns** (`inv_spawn2`, `inv_spawn3`): it copies its plain mode for the child.
- **The contracts' client premises** at `main`'s condition wait (`cwait_ok`: `hroom`, `hent`;
  `cwait_live`: `hlive`) and the bystander's event wait (`ewait_ok`, `ewait_live`), and the producer's
  signal's post (`signal_sig`: `FCond.SigPost.one` with `main`'s registration).
-/

namespace Zig
namespace Late

open Zig.Handoff (Layout)
open Conc Conc.Proto Zig Zig.FAssn

variable {Lo : Layout} {Tgt : Type} {kidOf : Tgt → Option (Bool × Ptr)}

/-- A thread out of the lock's code with the part `r` at the places `x`. -/
def gO (r : Res) (x : X) : Gh := (⟨.out, r, rnil⟩, x)

/-- A thread with the part `r` at the places `x` that holds the mutex and its resource `rL`. -/
def gH (r rL : Res) (x : X) : Gh := (⟨.holds, r, rL⟩, x)

/-! ## No deadlock -/

/-- `main` after its spawns: four threads, the bystander and the producer at their places. -/
theorem Shape.run {Y : ThreadId → X} {m : Mem} (h : Shape Y m) (h0 : (Y 0).ph.isRun = true) :
    m.threads.size = 4 ∧
      m.threads[2]? = some (Y 0).ph.recB ∧ (Y 2).ph.isBy = true ∧
      m.threads[3]? = some (Y 0).ph.recP ∧ (Y 3).ph.isProd = true := by
  obtain ⟨-, -, -, ⟨-, hy, -⟩ | ⟨-, hy, -⟩ | ⟨hs, -, hr, hb, hr3, hp, -⟩⟩ := h
  · rw [hy] at h0; cases h0
  · rw [hy] at h0; cases h0
  · exact ⟨hs, hr, hb, hr3, hp⟩

section Live

variable {G : ThreadId → Gh} {m : Mem} {t : ThreadId}

/-- A thread in the futex queue sleeps at the condition or at the event, when no thread can go on. -/
theorem asleep {rX : Res} (hL : (L Lo).Inv G rX m) (hu : U Lo G rX m)
    (hall : ∀ u < m.threads.size, (proto Lo kidOf).fin (G u) ∨ m.waiters.any (·.1 == u) = true ∨
      (proto Lo kidOf).joins (G u)) {u : ThreadId} (h : m.waiters.any (·.1 == u) = true) :
    ((G u).2.c).waits = true ∨ (G u).2.ph.isBy = true := by
  obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp h
  have e : w.1 = u := by simpa using he
  rcases hu.q w hw with hq | hq | hq
  · exact ((fitsL (Lo := Lo) (kidOf := kidOf)).noWaits hL hu hall
      (Array.any_eq_true'.mpr ⟨w, hw, by simp [hq]⟩)).elim
  · obtain ⟨i, jr, e', h1, -⟩ := hu.cinv.q w hw hq
    refine .inl ?_
    rw [← e]; show ((C Lo).ph (G w.1)).waits = true; rw [h1]; rfl
  · refine .inr ?_
    rw [← e]; exact hu.einv.wx w.1 (Or.inr (hu.einv.q w hw hq).1)

/-- **No deadlock while the producer has not ended**: it does not wait at a join, and it sleeps at no
futex (at the mutex, `Fits.noWaits`; never at the epoch, `places`, or at the event). -/
theorem live_of (hi : (proto Lo kidOf).inv G m) (hf : (G 3).2.ph ≠ .fin)
    (h0 : (G 0).2.ph.isRun = true) : (proto Lo kidOf).Live t G m := by
  intro _ hall
  obtain ⟨rX, hL, hu⟩ := hi
  obtain ⟨hs, -, -, -, hp⟩ := hu.shape.run h0
  have hp : (G 3).2.ph.isProd = true := hp
  rcases hall 3 (by rw [hs]; decide) with h | h | h
  · rcases h.2.1 with h | h | h
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
    · exact hf h
  · rcases asleep hL hu hall h with h | h
    · rw [hu.places] at h; cases h
    · revert h hp; cases (G 3).2.ph <;> decide
  · have h := h.2.1; revert h hp; cases (G 3).2.ph <;> decide

/-- **No deadlock while the event is not set** (module doc). -/
theorem live_unset (hi : (proto Lo kidOf).inv G m) (hs : ¬ (E Lo).IsSet m) :
    (proto Lo kidOf).Live t G m := by
  intro ht hall
  obtain ⟨rX, hL, hu⟩ := id hi
  have h2 : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hu.shape.1).1
  have hm : (G 0).2.ph = .pre ∨ (G 0).2.ph = .one ∨ (G 0).2.ph.isRun = true := by
    rcases hu.shape.places 0 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h
    · exact h
    · cases h
    · cases h
    · cases h
    · have h : (G 0).2.ph = .none := h
      obtain ⟨-, -, -, ⟨-, hy, -⟩ | ⟨-, hy, -⟩ | ⟨-, hy, -⟩⟩ := hu.shape
      · exact .inl (congrArg X.ph hy)
      · exact .inr (.inl (congrArg X.ph hy))
      · exact .inr (.inr hy)
  rcases hall 0 h2 with h | h | h
  · rcases h.2.1 with h | h | h <;> rw [h] at hm <;> simp [Ph.isRun] at hm
  · rcases asleep hL hu hall h with h | h
    · -- `main` sleeps at the condition
      have h0 : (G 0).2.ph.isRun = true := by
        rcases hu.xc 0 (fun hc => by rw [hc] at h; cases h) with h' | h' <;> rw [h'] at hm ⊢
        · rfl
        · simp [Ph.isRun] at hm
      by_cases hf : (G 3).2.ph = .fin
      · refine (fitsC (Lo := Lo) (kidOf := kidOf)).liveC hi (.inl ?_) ht hall
        have := (hu.lvc h hf).ws.2
        omega
      · exact live_of (t := t) hi hf h0 ht hall
    · revert h hm; cases (G 0).2.ph <;> decide
  · exact hs (hu.est (by rcases h.2.1 with h | h <;> rw [h] <;> rfl))

end Live

/-! ## The program places -/

/-- `R` reads `v` and `ready` only. -/
theorem R_eq {Y Y' : ThreadId → X} (hv : (Y' 3).ph.hasV = (Y 3).ph.hasV)
    (hr : (Y' 3).ph.hasR = (Y 3).ph.hasR) : R Lo Y' = R Lo Y := by
  unfold R vOf; rw [hv, hr]

/-- `main`'s join calls: of the bystander (thread 2) at `jn`, of the producer (thread 3) at `j2`. The
call consumes the handle, and `main` waits. -/
def Calls (k : ThreadId) (p p' : Ph) : Prop :=
  (k = 2 ∧ p = .jn ∧ p' = .jw) ∨ (k = 3 ∧ p = .j2 ∧ p' = .j3)

/-- A move of `main` after its spawns: one that keeps the memory and the children's records, or a join
call. -/
def MainMove (p p' : Ph) (m m' : Mem) : Prop :=
  (m' = m ∧ p'.recB = p.recB ∧ p'.recP = p.recP) ∨
    ∃ k rec, Calls k p p' ∧ m.current = 0 ∧ m.threads[k]? = some rec ∧ m' = m.claimed k rec

/-- A thread that moves among its own places (`main` after its spawns, the bystander, the producer)
keeps the thread table's shape. -/
def Moves (t : ThreadId) (x x' : X) (m m' : Mem) : Prop :=
  (t = 0 ∧ x.ph.isRun = true ∧ x'.ph.isRun = true ∧ MainMove x.ph x'.ph m m') ∨
    (t = 2 ∧ x.ph.isBy = true ∧ x'.ph.isBy = true ∧ m' = m) ∨
    (t = 3 ∧ x.ph.isProd = true ∧ x'.ph.isProd = true ∧ m' = m)

/-- The memory after a move: the same, or a join call's. -/
def Moved (m m' : Mem) : Prop :=
  m' = m ∨ ∃ k rec, m.threads[k]? = some rec ∧ m' = m.claimed k rec

theorem Moves.moved {t : ThreadId} {x x' : X} {m m' : Mem} (h : Moves t x x' m m') : Moved m m' := by
  rcases h with ⟨-, -, -, ⟨h, -⟩ | ⟨k, rec, -, -, hr, h⟩⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
  · exact .inl h
  · exact .inr ⟨k, rec, hr, h⟩
  · exact .inl h
  · exact .inl h

/-- The thread table after a move of `main`. -/
theorem MainMove.rows {p p' : Ph} {m m' : Mem} (h : MainMove p p' m m')
    (h2 : m.threads[2]? = some p.recB) (h3 : m.threads[3]? = some p.recP) :
    m'.threads.size = m.threads.size ∧ m'.threads[0]? = m.threads[0]? ∧
      m'.threads[1]? = m.threads[1]? ∧ m'.threads[2]? = some p'.recB ∧
      m'.threads[3]? = some p'.recP := by
  rcases h with ⟨rfl, hb, hp⟩ | ⟨k, rec, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, hc, hr, rfl⟩
  · exact ⟨rfl, rfl, rfl, by rw [hb]; exact h2, by rw [hp]; exact h3⟩
  · refine ⟨claimed_size, claimed_ne (by decide), claimed_ne (by decide), ?_,
      (claimed_ne (by decide)).trans h3⟩
    obtain rfl := Option.some.inj (hr.symm.trans h2)
    rw [claimed_rec hr, hc]; rfl
  · refine ⟨claimed_size, claimed_ne (by decide), claimed_ne (by decide),
      (claimed_ne (by decide)).trans h2, ?_⟩
    obtain rfl := Option.some.inj (hr.symm.trans h3)
    rw [claimed_rec hr, hc]; rfl

theorem Shape.move {Y : ThreadId → X} {m m' : Mem} {t : ThreadId} {x : X} (h : Shape Y m)
    (hc : Moves t (Y t) x m m') : Shape (upd Y t x) m' := by
  obtain ⟨h0, h1, hj, h⟩ := h
  have hY : ∀ u, u ≠ t → upd Y t x u = Y u := fun u hu => upd_ne _ _ hu
  rcases hc with ⟨rfl, h2, h3, h4⟩ | ⟨rfl, h2, h3, rfl⟩ | ⟨rfl, h2, h3, rfl⟩
  · rcases h with ⟨-, hy, -⟩ | ⟨-, hy, -⟩ | ⟨a, -, b, c, d, e, f⟩
    · rw [hy] at h2; cases h2
    · rw [hy] at h2; cases h2
    · obtain ⟨hs, r0, r1, r2, r3⟩ := h4.rows b d
      refine ⟨r0.trans h0, r1.trans h1, by rw [hY 1 (by decide)]; exact hj, .inr (.inr
        ⟨hs.trans a, by rw [upd_self]; exact h3, by rw [upd_self]; exact r2,
        by rw [hY 2 (by decide)]; exact c, by rw [upd_self]; exact r3,
        by rw [hY 3 (by decide)]; exact e, fun u hu => ?_⟩)⟩
      rw [hY u (by unfold ThreadId at *; omega)]; exact f u hu
  · refine ⟨h0, h1, by rw [hY 1 (by decide)]; exact hj, ?_⟩
    rcases h with ⟨-, -, hu⟩ | ⟨a, b, c, -, f⟩ | ⟨a, a', b, -, d, e, f⟩
    · rw [hu 2 (Nat.le_refl _)] at h2; cases h2
    · refine .inr (.inl ⟨a, by rw [hY 0 (by decide)]; exact b, c, by rw [upd_self]; exact h3,
        fun u hu => ?_⟩)
      rw [hY u (by unfold ThreadId at *; omega)]; exact f u hu
    · refine .inr (.inr ⟨a, by rw [hY 0 (by decide)]; exact a', by rw [hY 0 (by decide)]; exact b,
        by rw [upd_self]; exact h3, by rw [hY 0 (by decide)]; exact d,
        by rw [hY 3 (by decide)]; exact e, fun u hu => ?_⟩)
      rw [hY u (by unfold ThreadId at *; omega)]; exact f u hu
  · refine ⟨h0, h1, by rw [hY 1 (by decide)]; exact hj, ?_⟩
    rcases h with ⟨-, -, hu⟩ | ⟨-, -, -, -, hu⟩ | ⟨a, a', b, c, d, -, f⟩
    · rw [hu 3 (by decide)] at h2; cases h2
    · rw [hu 3 (Nat.le_refl _)] at h2; cases h2
    · refine .inr (.inr ⟨a, by rw [hY 0 (by decide)]; exact a', by rw [hY 0 (by decide)]; exact b,
        by rw [hY 2 (by decide)]; exact c, by rw [hY 0 (by decide)]; exact d,
        by rw [upd_self]; exact h3, fun u hu => ?_⟩)
      rw [hY u (by unfold ThreadId at *; omega)]; exact f u hu

theorem Moves.ne1 {t : ThreadId} {x x' : X} {m m' : Mem} (h : Moves t x x' m m') : t ≠ 1 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

theorem Moves.by2 {t : ThreadId} {x x' : X} {m m' : Mem} (h : Moves t x x' m m')
    (hb : x.ph.isBy = true) : x'.ph.isBy = true := by
  rcases h with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩
  · exact absurd hb (by revert h; cases x.ph <;> decide)
  · exact h
  · exact absurd hb (by revert h; cases x.ph <;> decide)

/-- **A change of thread `t`'s program place** at the same memory, out of the condition's and
the event's code: `U` holds with the new ghost value `g₁` given its fields that read the
program places (`ep1`, `ent`, `hold`, `reg`, `snap`, `lvc`, `est`); `t` may leave the event's `sd`
(after its `set`: `FEvent.Inv.toOut`). The move may be `main`'s join call (`Moves`). -/
theorem U_relabel {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g₀ g₁ : Gh}
    (hu : U Lo (upd G t g₀) rX m) (hc₀ : g₀.2.c = .out) (hc₁ : g₁.2.c = .out)
    (he₀ : g₀.2.e = .out ∨ g₀.2.e = .sd) (he₁ : g₁.2.e = .out) (hmv : Moves t g₀.2 g₁.2 m m')
    (hep1 : (upd G t g₁ 3).2.ph.sigd = false → (Lo.WE.hist m).size = 1)
    (hent : ((upd G t g₁ 0).2.c).crit → (upd G t g₁ 3).2.ph = .lk)
    (hhold : (upd G t g₁ 3).2.ph = .hl ∨ (upd G t g₁ 3).2.ph = .v7 → (upd G t g₁ 3).1.ph = .holds)
    (hreg : ∀ j, (C Lo).RegW m j →
      VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[3]!) = true ∨
      ((upd G t g₁ 3).2.ph = .lk ∧ (((upd G t g₁ 0).1.ph = .holds ∧
        VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[0]!) = true) ∨
        (L Lo).Before m ((C Lo).S.hist m)[j]!.clock)))
    (hsnap : ∀ n, (upd G t g₁ 3).2.sz = some n →
      (upd G t g₁ 3).2.ph = .sg ∧ ∀ j, (C Lo).RegW m j → j < n)
    (hlvc : ((upd G t g₁ 0).2.c).waits → (upd G t g₁ 3).2.ph = .fin → (C Lo).Signalled m)
    (hest : (upd G t g₁ 0).2.ph.after = true → (E Lo).IsSet m) :
    U Lo (upd G t g₁) rX m' := by
  have hI := FCond.Inv.out_upd (t := t) (g := g₁) hu.cinv (by rw [upd_self]; exact hc₀) hc₁
  rw [upd_upd] at hI
  have hcu : ∀ u, (upd G t g₁ u).2.c = (upd G t g₀ u).2.c := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, upd_self, hc₀, hc₁]
    · rw [upd_ne _ _ e, upd_ne _ _ e]
  have hsd : (E Lo).ph g₁ ≠ .sd := fun h => by
    rw [show (E Lo).ph g₁ = g₁.2.e from rfl, he₁] at h; cases h
  have hJ := hu.einv.toOut (t := t) (g := g₁) (by rw [upd_self]; exact he₀) (.inl he₁)
    (fun h => absurd h hsd) (fun h => by rw [upd_self] at h; exact hmv.by2 h) (fun h => absurd h hsd)
  rw [upd_upd] at hJ
  have hsh : Shape (fun u => (upd G t g₁ u).2) m' := by
    have := hu.shape
    rw [upd_snd] at this ⊢
    have := this.move (t := t) (x := g₁.2) (by rw [upd_self]; exact hmv)
    rwa [upd_upd] at this
  have hg1 : (upd G t g₁ 1).1.ph = .gone := by
    have := hu.g1; rw [upd_ne _ _ (Ne.symm hmv.ne1)] at this ⊢; exact this
  have hxc : ∀ u, (upd G t g₁ u).2.c ≠ .out →
      (upd G t g₁ u).2.ph = .run ∨ (upd G t g₁ u).2.ph = .sg := fun u hu' => by
    by_cases e : u = t
    · subst e; rw [upd_self] at hu'; exact absurd hc₁ hu'
    · rw [upd_ne _ _ e] at hu' ⊢; have := hu.xc u; rw [upd_ne _ _ e] at this; exact this hu'
  rcases hmv.moved with rfl | ⟨k, rec, -, rfl⟩
  · exact ⟨hsh, hg1, hu.rest, hu.blk, hu.ws, hu.we, hu.wv, hI, hJ, by rw [hcu]; exact hu.places,
      hep1, hu.ep2, hu.epS, fun q n h hq => hu.incE q n h (by rw [← hcu]; exact hq), hent, hhold,
      hreg, fun h => hu.w1 (by rw [← hcu]; exact h), hsnap, hlvc, hest, hu.q, hxc⟩
  · exact ⟨hsh, hg1, hu.rest.claim, hu.blk.claim, hu.ws.claim, hu.we.claim, hu.wv.claim, hI.claim,
      hJ.claim, by rw [hcu]; exact hu.places,
      hep1, hu.ep2, hu.epS, fun q n h hq => hu.incE q n h (by rw [← hcu]; exact hq), hent, hhold,
      hreg, fun h => hu.w1 (by rw [← hcu]; exact h), hsnap, hlvc, hest, hu.q, hxc⟩

/-- `R` after a change of `t`'s ghost value with the same `v` and `ready`. -/
theorem R_upd {G : ThreadId → Gh} {t : ThreadId} {g₀ g₁ : Gh} {r : Res}
    (hv : (upd G t g₁ 3).2.ph.hasV = (upd G t g₀ 3).2.ph.hasV)
    (hr : (upd G t g₁ 3).2.ph.hasR = (upd G t g₀ 3).2.ph.hasR)
    (h : (L Lo).R (upd G t g₀) r) : (L Lo).R (upd G t g₁) r := by
  have h' : R Lo (fun u => (upd G t g₀ u).2) r := h
  show R Lo (fun u => (upd G t g₁ u).2) r
  rw [R_eq (Y := fun u => (upd G t g₀ u).2) hv hr]; exact h'

/-- **A change of `t`'s program place at the same lock place** keeps the protocol's invariant,
given `U` after it (`U_relabel`) and the same `v` and `ready`. -/
theorem inv_relabel {G : ThreadId → Gh} {m m' : Mem} {t : ThreadId} {g₀ g₁ : Gh}
    (hi : (proto Lo kidOf).inv (upd G t g₀) m) (h1 : g₁.1 = g₀.1)
    (hv : (upd G t g₁ 3).2.ph.hasV = (upd G t g₀ 3).2.ph.hasV)
    (hr : (upd G t g₁ 3).2.ph.hasR = (upd G t g₀ 3).2.ph.hasR)
    (hU : ∀ rX, (L Lo).Inv (upd G t g₀) rX m → U Lo (upd G t g₀) rX m → U Lo (upd G t g₁) rX m')
    (hm : Moved m m' := by exact .inl rfl) :
    (proto Lo kidOf).inv (upd G t g₁) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hL' := hL.relabel (t := t) (g := g₁) (by rw [upd_self]; show g₁.1.ph = g₀.1.ph; rw [h1])
    (by rw [upd_self]; show g₁.1.part = g₀.1.part; rw [h1])
    (by rw [upd_self]; show g₁.1.held = g₀.1.held; rw [h1])
    (fun r hR => by rw [upd_upd]; exact R_upd hv hr hR)
  rw [upd_upd] at hL'
  refine ⟨rX, ?_, hU rX hL hu⟩
  rcases hm with rfl | ⟨k, rec, hr, rfl⟩
  · exact hL'
  · exact hL'.claim hr

theorem upd0_3 (G : ThreadId → Gh) (g : Gh) : upd G 0 g 3 = G 3 := upd_ne _ _ (by decide)
theorem upd3_0 (G : ThreadId → Gh) (g : Gh) : upd G 3 g 0 = G 0 := upd_ne _ _ (by decide)
theorem upd2_3 (G : ThreadId → Gh) (g : Gh) : upd G 2 g 3 = G 3 := upd_ne _ _ (by decide)
theorem upd2_0 (G : ThreadId → Gh) (g : Gh) : upd G 2 g 0 = G 0 := upd_ne _ _ (by decide)

/-- **`main`'s program place** moves after its spawns (out of the condition's and the event's code, or
from the event's `sd` after its `set`). -/
theorem inv_main {G : ThreadId → Gh} {m m' : Mem} {a : FLG} {x₀ x₁ : X}
    (hi : (proto Lo kidOf).inv (upd G 0 (a, x₀)) m) (hc₀ : x₀.c = .out) (hc₁ : x₁.c = .out)
    (he₀ : x₀.e = .out ∨ x₀.e = .sd) (he₁ : x₁.e = .out) (hmv : Moves 0 x₀ x₁ m m')
    (hest : x₁.ph.after = true → (E Lo).IsSet m) : (proto Lo kidOf).inv (upd G 0 (a, x₁)) m' :=
  inv_relabel hi rfl (by rw [upd0_3, upd0_3]) (by rw [upd0_3, upd0_3]) (hm := hmv.moved) fun _ _ hu =>
    U_relabel hu hc₀ hc₁ he₀ he₁ hmv
      (fun h => by rw [upd0_3] at h; have := hu.ep1; rw [upd0_3] at this; exact this h)
      (fun h => by rw [upd_self] at h; rw [hc₁] at h; cases h)
      (fun h => by rw [upd0_3] at h ⊢; have := hu.hold; rw [upd0_3] at this; exact this h)
      (fun j hj => by simpa only [upd0_3, upd_self] using hu.reg j hj)
      (fun n h => by simpa only [upd0_3] using hu.snap n (by simpa only [upd0_3] using h))
      (fun h => by rw [upd_self] at h; rw [hc₁] at h; cases h)
      (fun h => by rw [upd_self] at h; exact hest h)

/-- `main` after its `unlock`: to the event's `set`. -/
theorem inv_st {G : ThreadId → Gh} {m : Mem} {a : FLG}
    (hi : (proto Lo kidOf).inv (upd G 0 (a, { ph := .run })) m) :
    (proto Lo kidOf).inv (upd G 0 (a, { ph := .st })) m :=
  inv_main hi rfl rfl (.inl rfl) rfl (.inl ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩) nofun

/-- `main` after the event's `set`: to its joins. -/
theorem inv_jn {G : ThreadId → Gh} {m : Mem} {rM : Res}
    (hi : (proto Lo kidOf).inv (upd G 0 ((E Lo).set (gO rM { ph := .st }) .sd)) m)
    (hset : (E Lo).IsSet m) : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .jn })) m :=
  inv_main hi rfl rfl (.inr rfl) rfl (.inl ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩) fun _ => hset

/-- **`main`'s join call** (`Calls`): it consumes the thread's handle and waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {rM : Res} {k : ThreadId} {rec : ThreadRec} {p p' : Ph}
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := p })) m) (hk : Calls k p p')
    (hc : m.current = 0) (hr : m.threads[k]? = some rec) :
    (proto Lo kidOf).inv (upd G 0 (gO rM { ph := p' })) (m.claimed k rec) := by
  have h : p.isRun = true ∧ p.after = true ∧ p'.isRun = true := by
    rcases hk with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> decide
  obtain ⟨_, -, hu⟩ := id hi
  exact inv_main hi rfl rfl (.inl rfl) rfl (.inl ⟨rfl, h.1, h.2.2, .inr ⟨k, rec, hk, hc, hr, rfl⟩⟩)
    fun _ => hu.est (by rw [upd_self]; exact h.2.1)

/-- **The bystander's program place** moves (out of the condition's and the event's code). -/
theorem U_by {G : ThreadId → Gh} {rX : Res} {m : Mem} {a₀ a₁ : FLG} {p₀ p₁ : Ph}
    (hu : U Lo (upd G 2 (a₀, { ph := p₀ })) rX m) (h₀ : p₀.isBy = true) (h₁ : p₁.isBy = true) :
    U Lo (upd G 2 (a₁, { ph := p₁ })) rX m :=
  U_relabel hu rfl rfl (.inl rfl) rfl (.inr (.inl ⟨rfl, h₀, h₁, rfl⟩))
    (fun h => hu.ep1 (by simpa only [upd2_3] using h))
    (fun h => by simpa only [upd2_3] using hu.ent (by simpa only [upd2_0] using h))
    (fun h => by simpa only [upd2_3] using hu.hold (by simpa only [upd2_3] using h))
    (fun j hj => by simpa only [upd2_3, upd2_0] using hu.reg j hj)
    (fun n h => by simpa only [upd2_3] using hu.snap n (by simpa only [upd2_3] using h))
    (fun h h' => hu.lvc (by simpa only [upd2_0] using h) (by simpa only [upd2_3] using h'))
    (fun h => hu.est (by simpa only [upd2_0] using h))

/-- **A thread's end** with the part `rp`: it is `gone`, given `U` for it. -/
theorem inv_gone {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res} {x x' : X}
    (hi : (proto Lo kidOf).inv (upd G t (gO rp x)) m)
    (hv : t = 3 → x'.ph.hasV = x.ph.hasV ∧ x'.ph.hasR = x.ph.hasR)
    (hU : ∀ rX, U Lo (upd G t (gO rp x)) rX m → U Lo (upd G t (⟨.gone, rp, rnil⟩, x')) rX m) :
    (proto Lo kidOf).inv (upd G t (⟨.gone, rp, rnil⟩, x')) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hv' : ∀ f : Ph → Bool, (t = 3 → f x'.ph = f x.ph) →
      f (upd G t (⟨.gone, rp, rnil⟩, x') 3).2.ph = f (upd G t (gO rp x) 3).2.ph := fun f hf => by
    by_cases e : t = 3
    · subst e; rw [upd_self, upd_self]; exact hf rfl
    · rw [upd_ne _ _ (Ne.symm e), upd_ne _ _ (Ne.symm e)]
  have hL' := hL.ghost (t := t) (g := (⟨.gone, rp, rnil⟩, x'))
    (by rw [upd_self]; rfl) (.inr (.inl rfl)) (by rw [upd_self]; rfl) rfl (fun h => absurd rfl h)
    fun r hR => by
      rw [upd_upd]; exact R_upd (hv' _ fun e => (hv e).1) (hv' _ fun e => (hv e).2) hR
  rw [upd_upd] at hL'
  exact ⟨rX, hL', hU rX hu⟩

/-- **The bystander's end**, after its wait. -/
theorem inv_bf {G : ThreadId → Gh} {m : Mem} {rp : Res}
    (hi : (proto Lo kidOf).inv (upd G 2 (gO rp { ph := .bw })) m) :
    (proto Lo kidOf).inv (upd G 2 (⟨.gone, rp, rnil⟩, { ph := .bf })) m :=
  inv_gone hi (fun e => by cases e) fun _ hu => U_by hu rfl rfl

/-- **The producer's program place** moves (out of the condition's and the event's code), given the
fields of `U` that read it. -/
theorem U_prod {G : ThreadId → Gh} {rX : Res} {m : Mem} {a₀ a₁ : FLG} {x₀ x₁ : X}
    (hu : U Lo (upd G 3 (a₀, x₀)) rX m) (hc₀ : x₀.c = .out) (hc₁ : x₁.c = .out)
    (he₀ : x₀.e = .out) (he₁ : x₁.e = .out) (hp₀ : x₀.ph.isProd = true)
    (hp₁ : x₁.ph.isProd = true) (hep1 : x₁.ph.sigd = false → x₀.ph.sigd = false)
    (hent : ((G 0).2.c).crit → x₁.ph = .lk)
    (hhold : x₁.ph = .hl ∨ x₁.ph = .v7 → a₁.ph = .holds)
    (hreg : ∀ j, (C Lo).RegW m j → VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[3]!) = true)
    (hsnap : ∀ n, x₁.sz = some n → x₁.ph = .sg ∧ ∀ j, (C Lo).RegW m j → j < n)
    (hlvc : ((G 0).2.c).waits → x₁.ph = .fin → (C Lo).Signalled m) :
    U Lo (upd G 3 (a₁, x₁)) rX m :=
  U_relabel hu hc₀ hc₁ (.inl he₀) he₁ (.inr (.inr ⟨rfl, hp₀, hp₁, rfl⟩))
    (fun h => by
      rw [upd_self] at h
      have := hu.ep1; rw [upd_self] at this; exact this (hep1 h))
    (fun h => by rw [upd3_0] at h; rw [upd_self]; exact hent h)
    (fun h => by rw [upd_self] at h ⊢; exact hhold h)
    (fun j hj => .inl (hreg j hj))
    (fun n h => by rw [upd_self] at h ⊢; exact hsnap n h)
    (fun h h' => by rw [upd3_0] at h; rw [upd_self] at h'; exact hlvc h h')
    (fun h => hu.est (by simpa only [upd3_0] using h))

/-- Two threads do not hold the mutex. -/
theorem one_holder {G : ThreadId → Gh} {rX : Res} {m : Mem} (hL : (L Lo).Inv G rX m)
    (h0 : (G 0).1.ph = .holds) (h1 : (G 3).1.ph = .holds) : False := by
  have := hL.w.one 0 3 (LPh.held_of_holds h0) (LPh.held_of_holds h1); cases this

/-- While the producer holds the mutex, `main`'s registration happened before it (`main` does
not hold the mutex, and its release happened before the producer's lock). `hL` is the lock's
invariant with `G'`, at the same lock places as `G` but for the producer, which holds. -/
theorem U.reg_lk {G G' : ThreadId → Gh} {rX rX' : Res} {m : Mem} (hL : (L Lo).Inv G' rX' m)
    (hu : U Lo G rX m) (h0 : (G' 0).1.ph = (G 0).1.ph) (hh : (G' 3).1.ph = .holds) {j : Nat}
    (hj : (C Lo).RegW m j) : VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[3]!) = true := by
  rcases hu.reg j hj with h | ⟨-, ⟨h0', -⟩ | ⟨k, l, hl, hle⟩⟩
  · exact h
  · exact (one_holder hL (h0.trans h0') hh).elim
  · exact VClock.le_trans hle ((hL.w.rel k l hl).2 3 (LPh.held_of_holds hh))

/-- Past its lock, the producer saw every registration (`reg`). -/
theorem U.reg_out {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m)
    (hp : (G 3).2.ph ≠ .lk) {j : Nat} (hj : (C Lo).RegW m j) :
    VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[3]!) = true :=
  (hu.reg j hj).resolve_right fun h => hp h.1

/-- **The producer's signal signals a registered `main`** (`FCond.SigPost.one`): `main`'s
registration `j` (`w1`) is in the call's snapshot (`snap`), so it happened before the call
(`reg`, the producer past its lock), and one waiter is registered from it on. -/
theorem signal_sig {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem}
    (hu : U Lo G rX m) (hg : (G 3).2.ph = .sg) (hu' : U Lo G' rX' m')
    (hz : (G' 3).2.sz = some (Lo.WS.hist m).size)
    (hp : (C Lo).SigPost ((C Lo).S.hist m) (m.clocks[3]!) false m')
    (hr : ((G' 0).2.c).isReg = true) : (C Lo).Signalled m' := by
  obtain ⟨j, hj, hw⟩ := hu'.w1 hr
  have hjn : j < ((C Lo).S.hist m).size := (hu'.snap _ hz).2 j hj
  obtain ⟨h0, -, h1, h2⟩ := hj
  have hjm : (C Lo).RegW m j :=
    ⟨h0, hjn, by rw [← hp.1.get (by omega)]; exact h1, by rw [← hp.1.get hjn]; exact h2⟩
  exact FCond.SigPost.one (L := L Lo) hp hu'.cinv hjn
    (U.reg_out hu (by rw [hg]; intro h; cases h) hjm) hw

/-- **The producer, holding the mutex,** goes from `lk`, `hl` or `v7` to `hl`, `v7` or `rdy`
(its lock's return and its two stores). `hL`: the lock's invariant with any resource and places
of the holder. -/
theorem U_held {G : ThreadId → Gh} {rX rX' : Res} {m : Mem} {rp rL rL' : Res} {p₀ p₁ : Ph} {x' : X}
    (hL : (L Lo).Inv (upd G 3 (gH rp rL' x')) rX' m)
    (hu : U Lo (upd G 3 (gH rp rL { ph := p₀ })) rX m)
    (hp₀ : p₀ = .lk ∨ p₀ = .hl ∨ p₀ = .v7) (hp₁ : p₁ = .hl ∨ p₁ = .v7 ∨ p₁ = .rdy) :
    U Lo (upd G 3 (gH rp rL { ph := p₁ })) rX m := by
  have hh : (upd G 3 (gH rp rL' x') 3).1.ph = .holds := by rw [upd_self]; rfl
  have hnc : ((G 0).2.c).crit → False := fun h => by
    have h' := hu.cinv.crit 0 (by
      show ((upd G 3 (gH rp rL { ph := p₀ }) 0).2.c).crit = true; rw [upd3_0]; exact h)
    have h'' : (upd G 3 (gH rp rL { ph := p₀ }) 0).1.ph = .holds := h'
    rw [upd3_0] at h''
    exact one_holder hL (by rw [upd3_0]; exact h'') hh
  refine U_prod hu rfl rfl rfl rfl ?_ ?_ ?_ (fun h => (hnc h).elim) (fun _ => rfl)
    (fun j hj => U.reg_lk hL hu (by rw [upd3_0, upd3_0]) hh hj) nofun ?_
  · rcases hp₀ with rfl | rfl | rfl <;> rfl
  · rcases hp₁ with rfl | rfl | rfl <;> rfl
  · intro _; rcases hp₀ with rfl | rfl | rfl <;> rfl
  · intro _ h; rcases hp₁ with rfl | rfl | rfl <;> cases h

/-- The producer after its `lock`: it holds the mutex. -/
theorem inv_hl {G : ThreadId → Gh} {m : Mem} {rp rL : Res}
    (hi : (proto Lo kidOf).inv (upd G 3 (gH rp rL { ph := .lk })) m) :
    (proto Lo kidOf).inv (upd G 3 (gH rp rL { ph := .hl })) m :=
  inv_relabel hi rfl (by rw [upd_self, upd_self]; rfl) (by rw [upd_self, upd_self]; rfl)
    fun _ hL hu => U_held hL hu (.inl rfl) (.inl rfl)

/-- The producer past its lock, out of the mutex: to `sg`, with the snapshot `z`. -/
theorem inv_sgZ {G : ThreadId → Gh} {m : Mem} {rp : Res} {p : Ph} {z : Option Nat}
    (hp : p = .rdy ∨ p = .sg) (hz : z = none ∨ z = some (Lo.WS.hist m).size)
    (hi : (proto Lo kidOf).inv (upd G 3 (gO rp { ph := p })) m) :
    (proto Lo kidOf).inv (upd G 3 (gO rp { ph := .sg, sz := z })) m := by
  have hpv : p.hasV = true ∧ p.hasR = true ∧ p.isProd = true ∧ p ≠ .lk := by
    rcases hp with rfl | rfl <;> decide
  refine inv_relabel hi rfl (by rw [upd_self, upd_self]; exact hpv.1.symm)
    (by rw [upd_self, upd_self]; exact hpv.2.1.symm) fun _ _ hu => ?_
  have hent : ((G 0).2.c).crit → False := fun h => by
    have := hu.ent (by rw [upd3_0]; exact h); rw [upd_self] at this; exact hpv.2.2.2 this
  refine U_prod hu rfl rfl rfl rfl hpv.2.2.1 rfl nofun (fun h => (hent h).elim)
    (fun h => by rcases h with h | h <;> cases h)
    (fun j hj => U.reg_out hu (by rw [upd_self]; exact hpv.2.2.2) hj) (fun n h => ⟨rfl, fun j hj => ?_⟩)
    nofun
  rcases hz with rfl | rfl
  · cases h
  · obtain rfl := Option.some.inj h; exact hj.2.1

/-- **The producer's end** after its `signal` (with any snapshot): a registered `main` is signalled
(`signal_sig`). -/
theorem inv_fin {G : ThreadId → Gh} {m : Mem} {rp : Res} {z : Option Nat}
    (hi : (proto Lo kidOf).inv (upd G 3 (gO rp { ph := .sg, sz := z })) m)
    (hs : ((G 0).2.c).isReg = true → (C Lo).Signalled m) :
    (proto Lo kidOf).inv (upd G 3 (⟨.gone, rp, rnil⟩, { ph := .fin })) m :=
  inv_gone hi (fun _ => ⟨rfl, rfl⟩) fun _ hu => by
    have hent : ((G 0).2.c).crit = false := by
      cases h : ((G 0).2.c).crit
      · rfl
      · have := hu.ent (by rw [upd3_0]; exact h); rw [upd_self] at this; cases this
    exact U_prod hu rfl rfl rfl rfl rfl rfl nofun
      (fun h => by rw [hent] at h; cases h) (fun h => by rcases h with h | h <;> cases h)
      (fun j hj => U.reg_out hu (by rw [upd_self]; nofun) hj) nofun
      (fun hw _ => hs (CPh.isReg_of_waits hw hent))

/-! ## `main`'s spawns -/

/-- The two spawns of `main` after its stores: the bystander as thread 2, then the producer as thread 3
(`k` the thread, `p₀` and `p₁` `main`'s places, `q` the child's). -/
def Spawns (k : ThreadId) (p₀ p₁ q : Ph) : Prop :=
  (k = 2 ∧ p₀ = .pre ∧ p₁ = .one ∧ q = .bw) ∨ (k = 3 ∧ p₀ = .one ∧ p₁ = .run ∧ q = .lk)

/-- **The threads after a spawn of `main`**: one more, spawned by `main`, not joined. -/
theorem shape_spawn {G : ThreadId → Gh} {m : Mem} {k : ThreadId} {rM rP : Res} {p₀ p₁ q : Ph}
    (h : Shape (fun u => (G u).2) m) (hk : Spawns k p₀ p₁ q) (h0 : (G 0).2 = { ph := p₀ }) :
    m.threads.size = k ∧ (G k).2 = {} ∧ (G 3).2 = {} ∧
      Shape (fun u => (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) u).2)
        { m with threads := m.threads.push { spawner := 0, joined := false } } := by
  obtain ⟨h00, h01, hj, hc⟩ := h
  have hk0 : k ≠ 0 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hk1 : k ≠ 1 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have e0 : (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) 0).2 = { ph := p₁ } := by
    rw [upd_self]; rfl
  have ek : (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) k).2 = { ph := q } := by
    rw [upd_ne _ _ hk0, upd_self]; rfl
  have eu : ∀ u, u ≠ 0 → u ≠ k →
      upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) u = G u :=
    fun u h0 hk => by rw [upd_ne _ _ h0, upd_ne _ _ hk]
  have hpush : ∀ i, i < m.threads.size →
      (m.threads.push ({ spawner := 0, joined := false } : ThreadRec))[i]? = m.threads[i]? :=
    fun i hi => by simp only [Array.getElem?_push]; rw [ite_eq_right_iff.mpr (by omega)]
  have hnew : (m.threads.push ({ spawner := 0, joined := false } : ThreadRec))[m.threads.size]? =
      some { spawner := 0, joined := false } := by simp
  generalize upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) = G' at e0 ek eu ⊢
  dsimp only at hc hj
  rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rcases hc with ⟨a, -, c⟩ | ⟨-, b, -⟩ | ⟨-, b, -⟩
    · refine ⟨a, c 2 (Nat.le_refl _), c 3 (by decide), (hpush 0 (by omega)).trans h00,
        (hpush 1 (by omega)).trans h01, by dsimp only; rw [eu 1 (by decide) (by decide)]; exact hj,
        .inr (.inl ⟨by simp [a], e0, by rw [← a]; exact hnew, by dsimp only; rw [ek]; rfl,
          fun u hu => ?_⟩)⟩
      dsimp only
      rw [eu u (by unfold ThreadId at *; omega) (by unfold ThreadId at *; omega)]
      exact c u (by unfold ThreadId at *; omega)
    · rw [h0] at b; cases b
    · rw [h0] at b; cases b
  · rcases hc with ⟨-, b, -⟩ | ⟨a, -, c, d, f⟩ | ⟨-, b, -⟩
    · rw [h0] at b; cases b
    · refine ⟨a, f 3 (Nat.le_refl _), f 3 (Nat.le_refl _), (hpush 0 (by omega)).trans h00,
        (hpush 1 (by omega)).trans h01, by dsimp only; rw [eu 1 (by decide) (by decide)]; exact hj,
        .inr (.inr ⟨by simp [a], by dsimp only; rw [e0]; rfl, ?_,
          by dsimp only; rw [eu 2 (by decide) (by decide)]; exact d,
          by dsimp only; rw [e0, ← a]; exact hnew,
          by dsimp only; rw [ek]; rfl, fun u hu => ?_⟩)⟩
      · dsimp only; rw [e0]; exact (hpush 2 (by omega)).trans c
      · dsimp only
        rw [eu u (by unfold ThreadId at *; omega) (by unfold ThreadId at *; omega)]
        exact f u (by unfold ThreadId at *; omega)
    · rw [h0] at b; cases b

/-- **A spawn of `main`** keeps `U`: the child starts at `q`, and no registration is there yet for the
producer to see. -/
theorem U_spawn {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {k : ThreadId} {rM rP : Res}
    {p₀ p₁ q : Ph} (hu : U Lo G rX m) (h0 : (G 0).2 = { ph := p₀ }) (hk : Spawns k p₀ p₁ q)
    (hcs : m.clocks.size = m.threads.size)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (k, m'))) :
    U Lo (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ })) rX m' := by
  obtain ⟨hsz, hGk, hG3, hsh⟩ := shape_spawn (rM := rM) (rP := rP) hu.shape hk h0
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (k, m')) at hfork
  have hk0 : k ≠ 0 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hk1 : k ≠ 1 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have ht0 : 0 < m.threads.size := by unfold ThreadId at *; omega
  obtain ⟨hclk, -⟩ := fork_mem_clocks ht0 hcs hfork
  have hA : Alive m.threads.size → Alive 0 := fun _ => by show (0 : ThreadId) ≠ 1; decide
  obtain ⟨hwS, hhS⟩ := hu.ws.fork_native ht0 hcs hfork hA
  obtain ⟨hwE, hhE⟩ := hu.we.fork_native ht0 hcs hfork hA
  obtain ⟨hwV, hhV⟩ := hu.wv.fork_native ht0 hcs hfork hA
  have hk' : upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) k = gO rP { ph := q } := by
    rw [upd_ne _ _ hk0, upd_self]
  have hX : ∀ u, u ≠ 0 → u ≠ k →
      upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) u = G u :=
    fun u h0 hk => by rw [upd_ne _ _ h0, upd_ne _ _ hk]
  have h0' : (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) 0).2 = { ph := p₁ } := by
    rw [upd_self]; rfl
  -- the producer's places: none, or `lk` when this is its spawn
  have h3 : ∃ p, (p = .none ∨ p = .lk) ∧
      (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) 3).2 = { ph := p } := by
    rcases hk with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
    · exact ⟨.none, .inl rfl, by rw [hX 3 (by decide) (by decide), hG3]⟩
    · exact ⟨.lk, .inr rfl, by rw [hk']; rfl⟩
  obtain ⟨p3, hp3, h3⟩ := h3
  have hI : (C Lo).Inv (L Lo) (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ })) m :=
    FCond.Inv.out_upd (FCond.Inv.out_upd hu.cinv (t := k) (g := gO rP { ph := q })
      (by show (G k).2.c = _; rw [hGk]) rfl) (t := 0) (g := gO rM { ph := p₁ })
      (by rw [upd_ne _ _ (Ne.symm hk0)]; show (G 0).2.c = _; rw [h0]) rfl
  have hJ : (E Lo).Inv (L Lo) (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ })) m :=
    FEvent.Inv.out_upd (FEvent.Inv.out_upd hu.einv (t := k) (g := gO rP { ph := q })
      (by show (G k).2.e = _; rw [hGk]) rfl
      (fun h => by
        have h : (G k).2.ph.isBy = true := h
        rw [hGk] at h; cases h)) (t := 0) (g := gO rM { ph := p₁ })
      (by rw [upd_ne _ _ (Ne.symm hk0)]; show (G 0).2.e = _; rw [h0]) rfl
      (fun h => by
        rw [upd_ne _ _ (Ne.symm hk0)] at h
        have h : (G 0).2.ph.isBy = true := h
        rw [h0] at h; rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> cases h)
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  obtain ⟨-, rfl⟩ := hfork
  refine ⟨Shape.congr hsh rfl (fun _ => rfl) (fun _ _ _ _ => rfl),
    by rw [hX 1 (by decide) (Ne.symm hk1)]; exact hu.g1,
    hu.rest.congr fun _ _ => rfl, hu.blk, hwS, hwE, hwV,
    hI.stay hhS hhE rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (by simp) hclk,
    hJ.frame (t := 0) (fun _ _ => rfl) rfl rfl hhV rfl hclk (by simp) id id
      (hu.einv.fresh.of_eq rfl (Nat.le_refl _)) rfl rfl,
    by rw [h3]; rfl, fun _ => by rw [hhE]; exact hu.ep1 (by rw [hG3]; rfl),
    by rw [hhE]; exact hu.ep2,
    fun h => (FCond.Sated.congr (C := C Lo) hhS).mpr (hu.epS (by rw [← hhE]; exact h)),
    fun _ _ _ h => (by rw [h3] at h; cases h), fun h => (by rw [h0'] at h; cases h), fun h => ?_,
    fun j hj => ?_, fun h => (by rw [h0'] at h; cases h), fun _ h => (by rw [h3] at h; cases h),
    fun h => (by rw [h0'] at h; cases h), fun h => ?_, fun w hw => hu.q w hw, fun u hu' => ?_⟩
  · rw [h3] at h; rcases hp3 with rfl | rfl <;> rcases h with h | h <;> cases h
  · have hS : (C Lo).S.hist _ = (C Lo).S.hist m := hhS
    rw [FCond.RegW.congr hS] at hj; rw [hS]
    rcases hu.reg j hj with h' | ⟨h', -⟩
    · exact .inl (VClock.le_trans h' (hclk 3))
    · rw [hG3] at h'; cases h'
  · rw [h0'] at h; rcases hk with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> cases h
  · by_cases e0 : u = 0
    · subst e0; rw [h0'] at hu'; exact absurd rfl hu'
    · by_cases ek : u = k
      · subst ek; rw [hk'] at hu'; exact absurd rfl hu'
      · rw [hX u e0 ek] at hu' ⊢; exact hu.xc u hu'

/-- **A spawn of `main`**: `main` copies its duplicable plain mode `rM` for the child
(`EUpd.plain_split`), then forks. -/
theorem inv_spawnK {G : ThreadId → Gh} {m m' : Mem} {c k : ThreadId} {rM : Res} {p₀ p₁ q : Ph}
    (hp : rM.Plain) (hi : (proto Lo kidOf).inv G m) (hg : G 0 = gO rM { ph := p₀ })
    (hk : Spawns k p₀ p₁ q)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = k ∧ ∃ rP, plain rP ∧
      (proto Lo kidOf).inv (upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ })) m' := by
  obtain ⟨rX, hL, hU⟩ := hi
  have hL₀ : (L Lo).Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]; exact hL.cur 0
  obtain ⟨r, ⟨r₁, rP, hd, rfl, hr₁, hpP⟩, hL'⟩ := hL₀.eupdPart (proto Lo kidOf) rfl
    (by rw [hg]; exact fun h => nomatch h) (EUpd.plain_split (P := fun r => r = (L Lo).part (G 0))
      fun r hr => by rw [hr, hg]; exact hp)
  have hrM : rM = r₁ := by rw [hr₁, hg]; rfl
  subst hrM
  have hU' := U_part (atStop 0 hU) (by simpa only [upd_same] using hL₀)
    (by simpa only [upd_upd] using hL')
  have hG' : upd G 0 ((L Lo).setPart (G 0) (rsum rM rP)) 0 = gO (rsum rM rP) { ph := p₀ } := by
    rw [upd_self, hg]; rfl
  have hk0 : k ≠ 0 := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have he : upd (upd (upd G 0 ((L Lo).setPart (G 0) (rsum rM rP))) k (gO rP { ph := q }))
      0 (gO rM { ph := p₁ }) = upd (upd G k (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) := by
    rw [upd_comm G _ _ (Ne.symm hk0), upd_upd]
  suffices hs : c = k ∧ (proto Lo kidOf).inv (upd (upd (upd G 0 ((L Lo).setPart (G 0) (rsum rM rP))) k
      (gO rP { ph := q })) 0 (gO rM { ph := p₁ })) m' from ⟨hs.1, rP, hpP, he ▸ hs.2⟩
  clear he
  have hL₁ : (L Lo).Inv (upd G 0 ((L Lo).setPart (G 0) (rsum rM rP))) rX { m with current := 0 } := by
    simpa only [upd_upd] using hL'
  generalize upd G 0 ((L Lo).setPart (G 0) (rsum rM rP)) = G₀ at hL₁ hU' hG' ⊢
  have h0 : (G₀ 0).2 = { ph := p₀ } := by rw [hG']; rfl
  obtain ⟨hsz, hGk, hG3, -⟩ := shape_spawn (rM := rM) (rP := rP) hU'.shape hk h0
  have hsz' : m.threads.size = k := hsz
  have hcs : m.clocks.size = m.threads.size := hL.w.csize
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (c, m')) at hfork
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  obtain rfl : c = k := by rw [← hfork.1]; exact hsz
  refine ⟨rfl, rX, ?_, U_spawn hU' h0 hk hcs hf⟩
  refine hL₁.fork (t := 0) (g₁ := gO rM { ph := p₁ }) (g₀ := gO rP { ph := q })
    (by rw [hG']; rfl) hf (by rw [hG']; rfl)
    (by show FHeap.Disjoint rM.heap rP.heap; rw [(plain_ghost hpP).1]; exact FHeap.disjoint_empty _)
    rfl rfl rfl rfl fun r hR => ?_
  have hR' : R Lo (fun u => (G₀ u).2) r := hR
  show R Lo (fun u => (upd (upd G₀ c (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) u).2) r
  have h3 : ∀ f : Ph → Bool, f .lk = f .none →
      f (upd (upd G₀ c (gO rP { ph := q })) 0 (gO rM { ph := p₁ }) 3).2.ph = f (G₀ 3).2.ph :=
    fun f hq => by
      rw [hG3]
      rcases hk with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
      · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), hG3]
      · rw [upd_ne _ _ (by decide), upd_self]; exact hq
  rw [R_eq (Y := fun u => (G₀ u).2) (h3 _ rfl) (h3 _ rfl)]
  exact hR'

/-- `main`'s spawn of the bystander, thread 2. -/
theorem inv_spawn2 {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} (hp : rM.Plain)
    (hi : (proto Lo kidOf).inv G m) (hg : G 0 = gO rM { ph := .pre })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 2 ∧ ∃ rP, plain rP ∧
      (proto Lo kidOf).inv (upd (upd G 2 (gO rP { ph := .bw })) 0 (gO rM { ph := .one })) m' :=
  inv_spawnK hp hi hg (.inl ⟨rfl, rfl, rfl, rfl⟩) hf

/-- `main`'s spawn of the producer, thread 3, while the bystander runs or sleeps. -/
theorem inv_spawn3 {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} (hp : rM.Plain)
    (hi : (proto Lo kidOf).inv G m) (hg : G 0 = gO rM { ph := .one })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 3 ∧ ∃ rP, plain rP ∧
      (proto Lo kidOf).inv (upd (upd G 3 (gO rP { ph := .lk })) 0 (gO rM { ph := .run })) m' :=
  inv_spawnK hp hi hg (.inr ⟨rfl, rfl, rfl, rfl⟩) hf

/-! ## The holder's accesses to `v` and `ready` -/

/-- **A step of the mutex's holder `t` on its resource** keeps `U` at its places `x₀` (the frame
of the library's `FLock.Fits.wp_hold`). -/
theorem U_holdStep {G G' : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {t : ThreadId}
    {rp rL r : Res}
    {x₀ : X} (hiL : (L Lo).Inv (upd G t (gH rp rL x₀)) rX m)
    (hu : U Lo (upd G t (gH rp rL x₀)) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m' ((rsum ((L Lo).wordR m) rX).shared.inter hO))
    (hL : (L Lo).Inv G' rX m') :
    U Lo (upd G t (gH rp r x₀)) rX m' := by
  have := U_stepIn (g := gH rp r x₀) hu hiL hs.cells hL (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
  rwa [upd_upd] at this

/-- **The producer's stores of `v` and `ready`**, holding the mutex, keep `U` (the obligation of
`FLock.Fits.wp_hold` from `hl` or `v7` to `v7` or `rdy`). -/
theorem U_storeHeld {G : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {rp rL r : Res}
    {p₀ p₁ : Ph}
    (hu : U Lo (upd G 3 (gH rp rL { ph := p₀ })) rX m)
    (hiL : (L Lo).Inv (upd G 3 (gH rp rL { ph := p₀ })) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m' ((rsum ((L Lo).wordR m) rX).shared.inter hO))
    (hL : (L Lo).Inv (upd G 3 (gH rp r { ph := p₁ })) rX m')
    (hp₀ : p₀ = .hl ∨ p₀ = .v7) (hp₁ : p₁ = .hl ∨ p₁ = .v7 ∨ p₁ = .rdy) :
    U Lo (upd G 3 (gH rp r { ph := p₁ })) rX m' :=
  U_held hL (U_holdStep hiL hu hs hL) (.inr hp₀) hp₁

/-- `v` is 7 once the producer stored `ready`. -/
theorem vOf_ready {x : X} (hr : x.ph.hasR = true) : vOf x = 7 := by
  unfold vOf; revert hr; cases x.ph <;> decide

/-! ## The contracts' premises -/

/-- **`main` holds the mutex and read `ready = false`**: the producer is before its lock. -/
theorem prod_lk {G : ThreadId → Gh} {rX : Res} {m : Mem} (hL : (L Lo).Inv G rX m)
    (hu : U Lo G rX m) (h0 : (G 0).1.ph = .holds) (hrun : (G 0).2.ph.isRun = true)
    (hr : (G 3).2.ph.hasR = false) : (G 3).2.ph = .lk := by
  have hp : (G 3).2.ph.isProd = true := (hu.shape.run hrun).2.2.2.2
  cases h : (G 3).2.ph with
  | lk => rfl
  | hl => exact (one_holder hL h0 (hu.hold (.inl h))).elim
  | v7 => exact (one_holder hL h0 (hu.hold (.inr h))).elim
  | _ => rw [h] at hp hr; simp [Ph.isProd, Ph.hasR] at hp hr

/-- **`main`'s condition wait**: the premises `hroom` and `hent` of `CondImpl.wait_wp`. `main`
holds the mutex at `run` and read `ready = false`; only `main` registers, so no waiter is
registered at its entry. -/
theorem cwait_ok {G : ThreadId → Gh} {m : Mem} {rM rL : Res}
    (hi : (proto Lo kidOf).inv (upd G 0 (gH rM rL { ph := .run })) m)
    (hr : (G 3).2.ph.hasR = false) :
    (∀ T, (∀ u, T ≤ u → (C Lo).ph (upd G 0 (gH rM rL { ph := .run }) u) = .out) →
      (C Lo).nreg (upd G 0 (gH rM rL { ph := .run })) T < 65535) ∧
    (∀ rX, U Lo (upd G 0 (gH rM rL { ph := .run })) rX m →
      (C Lo).Inv (L Lo) (upd G 0 ((C Lo).set (gH rM rL { ph := .run }) .en)) m →
      U Lo (upd G 0 ((C Lo).set (gH rM rL { ph := .run }) .en)) rX m) := by
  obtain ⟨rX₀, hL, hu⟩ := hi
  have hlk : (G 3).2.ph = .lk := by
    have := prod_lk hL hu (by rw [upd_self]; rfl) (by rw [upd_self]; rfl) (by rw [upd0_3]; exact hr)
    rwa [upd0_3] at this
  refine ⟨fun T _ => ?_, fun rX hU hI => ?_⟩
  · have : (C Lo).nreg (upd G 0 (gH rM rL { ph := .run })) T = 0 := tsum_eq_zero fun u _ => by
      cases h : ((C Lo).ph (upd G 0 (gH rM rL { ph := .run }) u)).isReg
      · rfl
      · have h0 := hu.wait0 (CPh.isReg_waits h)
        subst h0; rw [upd_self] at h; cases h
    rw [this]; decide
  · have hX : ∀ u, u ≠ 0 → (upd G 0 ((C Lo).set (gH rM rL { ph := .run }) .en) u).2 =
        (upd G 0 (gH rM rL { ph := .run }) u).2 := fun u h => by rw [upd_ne _ _ h, upd_ne _ _ h]
    have h0 : (upd G 0 ((C Lo).set (gH rM rL { ph := .run }) .en) 0).2 =
        { ph := .run, c := .en } := by rw [upd_self]; rfl
    have hU0 := hU.g1
    have hU1 := hU.hold
    have hU2 := hU.ep1
    have hU3 := hU.places
    rw [upd0_3] at hU1 hU2 hU3
    refine ⟨Shape.congr hU.shape rfl (fun u => ?_) (fun u hfr => ?_), ?_, hU.rest,
      hU.blk, hU.ws, hU.we, hU.wv, hI, ?_, ?_, ?_, hU.ep2, hU.epS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hU.q, fun u hu' => ?_⟩
    · by_cases e : u = 0
      · subst e; rw [h0, upd_self]; rfl
      · rw [hX u e]
    · by_cases e : u = 0
      · subst e; rw [upd_self] at hfr; cases hfr
      · exact fun _ _ => hX u e
    · rw [upd_ne _ _ (by decide)] at hU0 ⊢; exact hU0
    · exact hU.einv.relabel (fun u hu => by rw [upd_ne _ _ hu, upd_ne _ _ hu])
        (by rw [upd_self, upd_self]; rfl) (fun h => absurd (by rw [upd_self]; rfl) h)
        (fun h => by rw [upd_self] at h ⊢; exact h) (fun h => by rw [upd_self] at h ⊢; exact h)
    · rw [upd0_3]; exact hU3
    · intro h; rw [upd0_3] at h; exact hU2 h
    · intro q n h hq; rw [upd0_3] at hq; exact hU.incE q n h (by rw [upd0_3]; exact hq)
    · intro _; rw [upd0_3]; exact hlk
    · intro h; rw [upd0_3] at h ⊢; exact hU1 h
    · intro j hj
      have := hU.reg j hj
      rw [upd0_3, upd_self] at this; rw [upd0_3, upd_self]; exact this
    · intro h; rw [h0] at h; cases h
    · intro n h; rw [upd0_3] at h
      have := (hU.snap n (by rw [upd0_3]; exact h)).1
      rw [upd0_3, hlk] at this; cases this
    · intro _ h; rw [upd0_3, hlk] at h; cases h
    · intro h; rw [h0] at h; cases h
    · by_cases e : u = 0
      · subst e; rw [h0]; exact .inl rfl
      · rw [hX u e] at hu' ⊢; exact hU.xc u hu'

/-- **`main`'s sleep at the condition** is no deadlock (`hlive` of `CondImpl.wait_wp`): a
registered `main` makes the producer's end signal it (`lvc`), whatever the bystander does. -/
theorem cwait_live (G₁ : ThreadId → Gh) (m₁ : Mem)
    (hreg : ∃ i jr e, (C Lo).ph (G₁ 0) = .reg i jr false e) (_ : (L Lo).ph (G₁ 0) = .away)
    (hi : (proto Lo kidOf).inv G₁ m₁) (hs : FCond.sOf ((C Lo).lastS m₁) = 0)
    (_ : ∀ v, ((C Lo).ph (G₁ v)).sig = false) :
    (proto Lo kidOf).Live 0 G₁ m₁ := by
  obtain ⟨i, jr, e, hr⟩ := hreg
  have hr' : (G₁ 0).2.c = .reg i jr false e := hr
  obtain ⟨rX, -, hu⟩ := id hi
  have hw : ((G₁ 0).2.c).waits = true := by rw [hr']; rfl
  refine live_of hi (fun h => by have := (hu.lvc hw h).ws.2; omega) ?_
  rcases hu.xc 0 (by rw [hr']; nofun) with h | h
  · rw [h]; rfl
  · have := hu.shape.prod (u := 0) (by show (G₁ 0).2.ph.isProd = true; rw [h]; rfl)
    cases this

/-- **The bystander's event wait** at `bw`: the premises `hone` and `hhb` of `EventImpl.wait_wp`. -/
theorem ewait_ok {G : ThreadId → Gh} {m : Mem} {rM : Res}
    (hi : (proto Lo kidOf).inv (upd G 2 (gO rM { ph := .bw })) m) :
    (∀ u, u ≠ 2 → ¬ ((E Lo).ph (G u)).Waiting) ∧
    (∀ j < ((E Lo).W.hist m).size, FEvent.Cur ((E Lo).W.hist m) j →
      ((E Lo).W.hist m)[j]!.Val (1 : BitVec 32) →
      VClock.le ((E Lo).W.hist m)[j]!.clock (m.clocks[2]!) = true) := by
  obtain ⟨rX, -, hu⟩ := hi
  refine ⟨fun u hu0 hw => ?_, fun j hj hcur hv => ?_⟩
  · exact hu0 (hu.shape.by2 (hu.einv.wx u (by rw [upd_ne _ _ hu0]; exact hw)))
  · obtain ⟨u, hx, hle⟩ := hu.einv.wby j hj hcur hv
    have := hu.shape.by2 (u := u) hx
    subst this; exact hle

/-- **The bystander's sleep at the event** is no deadlock (`hlive` of `EventImpl.wait_wp`,
`live_unset`). -/
theorem ewait_live (G₁ : ThreadId → Gh) (m₁ : Mem) (_ : (E Lo).ph (G₁ 2) = .w1)
    (_ : (L Lo).ph (G₁ 2) = .away) (hi : (proto Lo kidOf).inv G₁ m₁) (hs : ¬ (E Lo).IsSet m₁) :
    (proto Lo kidOf).Live 2 G₁ m₁ :=
  live_unset hi hs

/-! ## The joins -/

/-- **`main`'s join of the bystander** at `jn`: it takes the bystander's part next to its own, which has
`K`, and thread 2 is joined at `j2`. -/
theorem wp_join2 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res} {K : FAssn}
    (hK : (K ⋆ fun _ => True) rM) (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .jn })) m)
    (hcur : m.current = 0) {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' rM', n = k + 1 → m'.current = 0 → (K ⋆ fun _ => True) rM' →
      (proto Lo kidOf).inv (upd G₁ 0 (gO rM' { ph := .j2 })) m' → Q ((), s) G₁ m' k) :
    (proto Lo kidOf).WP 0 ((joinC 2 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[2]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, -, hu⟩ := id hi
    have := (hu.shape.run (by dsimp only; rw [upd_self]; rfl)).2.1
    dsimp only at this; rw [upd_self] at this; exact this
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi (.inl ⟨rfl, rfl, rfl⟩) hcur hr, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .jw } := by rw [hg]; rfl
  obtain ⟨hs4, hr2, hb2, hr3, hp3⟩ := hu.shape.run (by show (G₁ 0).2.ph.isRun = true; rw [hX0]; rfl)
  dsimp only at hr2 hr3; rw [hX0] at hr2 hr3
  have hr2' : m₁.threads[2]? = some { spawner := 0, joined := false, joiner := some 0 } := hr2
  refine ⟨fun _ => ⟨by show (0 : Nat) < 2; decide, by rw [hs4]; decide, ⟨rfl, .inl rfl, rfl, rfl⟩,
    joinValid_main hu.shape.1 rfl hr2'⟩, fun hfin m' hj => ?_⟩
  have h20 : (2 : ThreadId) ≠ 0 := by decide
  have hl := hL.join (t := 0) (u := 2) (g := gO (rsum rM ((L Lo).own G₁ m₁ 2)) { ph := .j2 })
    h20 h20 (by rw [hg]; rfl) hfin.1 hj (by show _ = rsum (G₁ 0).1.part _; rw [hg]; rfl) rfl rfl
    (fun r hR => by
      have hR' : R Lo (fun u => (G₁ u).2) r := hR
      show R Lo (fun u => (upd G₁ 0 (gO _ { ph := .j2 }) u).2) r
      rwa [R_eq (Y := fun u => (G₁ u).2) (by rw [upd0_3]) (by rw [upd0_3])])
    (.none fun l => .inr (hL.own_unshared
      (by rw [show (L Lo).ph (G₁ 2) = .gone from hfin.1]; rfl) hfin.2.2.2.2 l))
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  obtain rfl : rec = _ := Option.some.inj (hrec.symm.trans hr2')
  have hth : m'.threads = m₁.threads.set! 2 { spawner := 0, joined := true, joiner := some 0 } := by
    rw [hm']
  have hts : m'.threads.size = m₁.threads.size := by rw [hth, Array.size_set!]
  have hclk : ∀ u : ThreadId, VClock.le (m₁.clocks[u]!) (m'.clocks[u]!) = true := fun u => by
    rw [hm']; show VClock.le _ ((m₁.clocks.set! 0 _)[u]!) = true
    rw [Proto.getElem!_set!_ite]
    split
    · rename_i hu0; obtain ⟨rfl, -⟩ := hu0
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _
  have hbl : m'.blocks = m₁.blocks := by rw [hm']
  have hat : m'.atomics = m₁.atomics := by rw [hm']
  have hfp : m'.footprint = m₁.footprint := by rw [hm']
  have hwt : m'.waiters = m₁.waiters := by rw [hm']
  have hwk : m'.woken = m₁.woken := by rw [hm']
  have hkey : ∀ W : Word 32 4, W.key m' = W.key m₁ := fun W => by rw [hm']; rfl
  have hkL : (L Lo).key m' = (L Lo).key m₁ := by rw [hm']; rfl
  obtain ⟨hwS, hhS⟩ := hu.ws.fields_size hbl hat hfp hts hclk
  obtain ⟨hwE, hhE⟩ := hu.we.fields_size hbl hat hfp hts hclk
  obtain ⟨hwV, hhV⟩ := hu.wv.fields_size hbl hat hfp hts hclk
  have hcm : m'.current = 0 := by rw [hm']
  refine h k G₁ m' (rsum rM ((L Lo).own G₁ m₁ 2)) hk hcm ?_ ⟨rX, hl, ?_⟩
  · suffices hd : FHeap.Disjoint rM.heap ((L Lo).own G₁ m₁ 2).heap from
      sep_mono_right (fun _ _ => trivial) (sep_assoc
        (⟨_, _, hd, rfl, hK, trivial⟩ : ((K ⋆ fun _ => True) ⋆ fun _ => True) _))
    obtain ⟨rL, ho, -⟩ := hL.rest
    have := ho.disj (u := 0) (v := 2) (by rw [hs4]; decide) (by rw [hs4]; decide) (by decide)
    rw [FLock.own_live (t := 0) (by simp [joinedB]), hg] at this
    exact (FHeap.disjoint_union_left.mp this).1
  generalize hgn : gO (rsum rM ((L Lo).own G₁ m₁ 2)) { ph := .j2 } = gn
  have hn2 : gn.2 = { ph := .j2 } := by rw [← hgn]; rfl
  have h0' : (upd G₁ 0 gn 0).2 = { ph := .j2 } := by rw [upd_self]; exact hn2
  have hX : ∀ u : ThreadId, u ≠ 0 → upd G₁ 0 gn u = G₁ u := fun u hu => upd_ne _ _ hu
  have h3 : upd G₁ 0 gn 3 = G₁ 3 := hX 3 (by decide)
  have hI : (C Lo).Inv (L Lo) (upd G₁ 0 gn) m₁ :=
    FCond.Inv.out_upd hu.cinv (by show (G₁ 0).2.c = _; rw [hX0]) (by show gn.2.c = _; rw [hn2])
  have hJ : (E Lo).Inv (L Lo) (upd G₁ 0 gn) m₁ :=
    FEvent.Inv.out_upd hu.einv (by show (G₁ 0).2.e = _; rw [hX0]) (by show gn.2.e = _; rw [hn2])
      (fun h => by
        have h : (G₁ 0).2.ph.isBy = true := h
        rw [hX0] at h; cases h)
  refine ⟨?_, by rw [hX 1 (by decide)]; exact hu.g1, hu.rest.congr fun l _ => by rw [hm']; rfl,
    hu.blk.of_blocks hbl, hwS, hwE, hwV,
    hI.stay hhS hhE (hkey _) hkL (by rw [hwt])
      (fun _ hw _ => by rwa [hwt] at hw) (fun _ _ h => by rwa [hwk]) (Nat.le_of_eq hts.symm) hclk,
    hJ.frame (t := 0) (fun _ _ => rfl) rfl rfl hhV hwt hclk (Nat.le_of_eq hts.symm) id id
      (hu.einv.fresh.of_eq hat (Nat.le_of_eq (by rw [hm']))) (hkey _) hkL,
    by rw [h3]; exact hu.places, by rw [h3, hhE]; exact hu.ep1, by rw [hhE]; exact hu.ep2,
    fun h => (FCond.Sated.congr (C := C Lo) hhS).mpr (hu.epS (by rw [← hhE]; exact h)),
    fun q n h hq => ?_, fun h => (by rw [h0'] at h; cases h), by rw [h3]; exact hu.hold,
    fun j hj => ?_, fun h => (by rw [h0'] at h; cases h), fun n h => ?_,
    fun h => (by rw [h0'] at h; cases h), fun _ => ?_, fun w hw => ?_, fun u hu' => ?_⟩
  · obtain ⟨h00, h01, hj1, -⟩ := hu.shape
    have hget : ∀ i, i ≠ 2 → m'.threads[i]? = m₁.threads[i]? := fun i hi => by
      rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hi)]
    obtain ⟨-, -, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, -, -, hn⟩⟩ := hu.shape
    · rw [hs4] at h; cases h
    · rw [hs4] at h; cases h
    refine ⟨(hget 0 (by decide)).trans h00, (hget 1 (by decide)).trans h01,
      by dsimp only; rw [hX 1 (by decide)]; exact hj1, .inr (.inr ⟨hts.trans hs4, by
        dsimp only; rw [h0']; rfl, ?_, by dsimp only; rw [hX 2 (by decide)]; exact hb2,
        by dsimp only; rw [h0']; exact (hget 3 (by decide)).trans hr3,
        by dsimp only; rw [h3]; exact hp3, fun u hu4 => ?_⟩)⟩
    · dsimp only
      rw [h0', hth, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt (by rw [hs4]; decide)]; rfl
    · dsimp only; rw [hX u (by unfold ThreadId at *; omega)]; exact hn u hu4
  · rw [h3] at hq; rw [hhE]
    exact ⟨(hu.incE q n h hq).1, (FCond.Sated.congr (C := C Lo) hhS).mpr (hu.incE q n h hq).2⟩
  · have hS : (C Lo).S.hist m' = (C Lo).S.hist m₁ := hhS
    rw [FCond.RegW.congr hS] at hj; rw [hS, h3]
    rcases hu.reg j hj with h' | ⟨hlk, ⟨h', -⟩ | hb⟩
    · exact .inl (VClock.le_trans h' (hclk 3))
    · rw [hg] at h'; cases h'
    · exact .inr ⟨hlk, .inr (LockWord.before_atomics hat hb)⟩
  · rw [h3] at h ⊢
    exact ⟨(hu.snap n h).1, fun j hj => (hu.snap n h).2 j ((FCond.RegW.congr hhS).mp hj)⟩
  · exact (E Lo).IsSet_of_hist_eq hhV (hu.est (by rw [hX0]; rfl))
  · rw [hwt] at hw; rw [hkey, hkey, hkL]; exact hu.q w hw
  · by_cases e : u = 0
    · subst e; rw [h0'] at hu'; exact absurd rfl hu'
    · rw [hX u e] at hu' ⊢; exact hu.xc u hu'

/-- **`main` at its end**: its blocks `bs` are live on the stack, no access races with a block's end, and
every thread is joined. -/
structure Done (bs : List BlockId) (m : Mem) : Prop where
  live : ∀ b ∈ bs, ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .stack
  races : ∀ b k, m.freeRaces b k = false
  joined : allConsumed m

/-- `main` may free a block of its own. -/
theorem Done.freeable {b : BlockId} {bs : List BlockId} {m : Mem} (h : Done (b :: bs) m) :
    m.Freeable b :=
  let ⟨_, h1, h2, h3⟩ := h.live b (List.mem_cons_self ..)
  Mem.Freeable.intro h1 h2 (by rw [h3]; nofun) (h.races _ _)

/-- After a free `main` has the other blocks. -/
theorem Done.free {b : BlockId} {bs : List BlockId} {m m' : Mem} {x : Unit}
    (hr : ((Zig.free ⟨some b, 0⟩).run m).run = some (.ok (x, m'))) (h : Done (b :: bs) m)
    (hb : b ∉ bs) : Done bs m' := by
  obtain ⟨b', blk', hb', -, rfl⟩ := free_ok hr
  cases hb'
  refine ⟨fun c hc => ?_, h.races, h.joined⟩
  obtain ⟨blk, h1, h2, h3⟩ := h.live c (List.mem_cons_of_mem _ hc)
  exact ⟨blk, by
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds_ne (fun e => hb (by rw [e]; exact hc))]; exact h1, h2, h3⟩

/-- **`main`'s join of the producer** at `j2`: `main` is at its end, with the `Box` and a block `b` of
its part. -/
theorem wp_join3 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res}
    {b : BlockId} {Sz : Nat} (hb : (bext b Sz .stack ⋆ fun _ => True) rM)
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .j2 })) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → Done [Lo.b, b] m' → Q ((), s) G₁ m' k) :
    (proto Lo kidOf).WP 0 ((joinC 3 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[3]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, -, hu⟩ := id hi
    have := (hu.shape.run (by dsimp only; rw [upd_self]; rfl)).2.2.2.1
    dsimp only at this; rw [upd_self] at this; exact this
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi (.inr ⟨rfl, rfl, rfl⟩) hcur hr, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .j3 } := by rw [hg]; rfl
  obtain ⟨hs4, hr2, -, hr3, -⟩ := hu.shape.run (by show (G₁ 0).2.ph.isRun = true; rw [hX0]; rfl)
  dsimp only at hr2 hr3; rw [hX0] at hr2 hr3
  replace hr3 : m₁.threads[3]? = some { spawner := 0, joined := false, joiner := some 0 } := hr3
  refine ⟨fun _ => ⟨by show (0 : Nat) < 3; decide, by rw [hs4]; decide, ⟨rfl, .inr rfl, rfl, rfl⟩,
    joinValid_main hu.shape.1 rfl hr3⟩, fun _ m' hj => ?_⟩
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  obtain rfl : rec = _ := Option.some.inj (hrec.symm.trans hr3)
  have hcur : m'.current = 0 := by rw [hm']
  have hbl : m'.blocks = m₁.blocks := by rw [hm']
  have hth : m'.threads = m₁.threads.set! 3 { spawner := 0, joined := true, joiner := some 0 } := by
    rw [hm']
  have hsz : m'.threads.size = 4 := by rw [hth, Array.size_set!, hs4]
  have hall : ∀ i (_ : i < m'.threads.size), ∃ r, m'.threads[i]? = some r ∧ r.joined = true ∧
      r.released = false ∧ (i = 0 ∨ r.joiner = some 0) := fun i hi => by
    rw [hsz] at hi
    rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by decide)]; exact ⟨_, hu.shape.1, rfl, rfl, .inl rfl⟩
    · rw [ite_eq_right (by decide)]; exact ⟨_, hu.shape.2.1, rfl, rfl, .inr rfl⟩
    · rw [ite_eq_right (by decide)]; exact ⟨_, hr2, rfl, rfl, .inr rfl⟩
    · rw [ite_eq_left rfl, ite_eq_left (by rw [hs4]; decide)]; exact ⟨_, rfl, rfl, rfl, .inr rfl⟩
  obtain ⟨rL, ho, -⟩ := hL.rest
  have hown : (bext b Sz .stack ⋆ fun _ => True) ((L Lo).own G₁ m₁ 0) := by
    rw [FLock.own_live (by simp [joinedB]), hg]
    show (bext b Sz .stack ⋆ fun _ => True) (rsum rM rnil)
    rw [rsum_rnil]; exact hb
  obtain ⟨blk, h1, h2, -, h4⟩ := ho.blkOf (by rw [hs4]; decide) hown
  refine h k G₁ m' hk ⟨fun c hc => ?_, fun b k' => freeRaces_of_joined ?_
    fun u hu' => ?_, allConsumed_of_recs fun i hi' =>
      let ⟨r, hr, hj, hl, _⟩ := hall i hi'; ⟨r, hr, by simp [hj, hl]⟩⟩
  · rw [hbl]
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨blk, h1, h2, -, h4⟩ := hu.blk; exact ⟨blk, h1, h2, h4⟩
    · obtain rfl := List.mem_singleton.mp hc; exact ⟨blk, h1, h2, h4⟩
  · rw [hm']; show (m₁.clocks.set! 0 _).size = (m₁.threads.set! 3 _).size
    rw [Array.size_set!, Array.size_set!, hL.w.csize]
  · obtain ⟨r, hr, h1, h2, h3⟩ := hall u hu'
    rw [hcur]; exact h3.imp_right fun h3 => ⟨r, hr, h3, h1, h2⟩

/-! ## The threads' ends -/

/-- **A child's end** (`QKid`): it is `gone` at its last place, with a plain part. -/
theorem qkid {G : ThreadId → Gh} {m : Mem} {d : Nat} {u : ThreadId} {rp : Res} {p : Ph}
    (hp : p = .bf ∨ p = .fin) (hr : plain rp)
    (hi : (proto Lo kidOf).inv (upd G u (⟨.gone, rp, rnil⟩, { ph := p })) m) :
    (proto Lo kidOf).QKid u () G m d :=
  ⟨_, hi, ⟨rfl, .inr hp, rfl, rfl, FAssn.Unshared.plain _ hr⟩⟩

end Late
end Zig
