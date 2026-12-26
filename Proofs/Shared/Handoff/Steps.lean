import Proofs.Shared.Handoff.Protocol

/-!
# The steps of `handoff`'s protocol

The facts of `Proofs/Shared/Handoff/Protocol.lean` that each version's walk of `main` and the producer
uses, once for every layout and every implementation of the sync objects:

- **No deadlock** (`live_of`): while the producer has not ended, a sleeping thread is not the
  last one. It discharges the `hlive` premises of `CondImpl.wait_wp` and `EventImpl.wait_wp`.
- **The program places** (`U_relabel`, `inv_ev`, `inv_joins`, `inv_hl`, `inv_sg`, `inv_snap`,
  `inv_st`, `inv_fin`, `inv_end`): a thread's step in its own code at the same memory moves its `Ph`
  (and the producer's call snapshot); the shared words and the futex queue stay. `inv_setTls`: the
  producer registers its `threadlocal` instances.
- **The contracts' client premises** at `main`'s condition wait (`cwait_ok`: `hroom`, `hent`;
  `cwait_live`: `hlive`) and its event wait (`ewait_ok`, `ewait_live`), and the producer's
  signal's post (`signal_sig`: `FCond.SigPost.one` with `main`'s registration).
-/

namespace Zig
namespace Handoff

open Conc Conc.Proto Zig Zig.FAssn

variable {Lo : Layout} {Tgt : Type} {prodOf : Tgt → Option Ptr}

/-- A thread out of the lock's code with the part `r` at the places `x`. -/
def gO (r : Res) (x : X) : Gh := (⟨.out, r, rnil⟩, x)

theorem part_gO {r : Res} {x : X} : (L Lo).part (gO r x) = r := rfl

/-- A thread with the part `r` at the places `x` that holds the mutex and its resource `rL`. -/
def gH (r rL : Res) (x : X) : Gh := (⟨.holds, r, rL⟩, x)

/-! ## No deadlock -/

/-- After the spawn, the producer is at a producer's place. -/
theorem Shape.two {Y : ThreadId → X} {m : Mem} (h : Shape Lo Y m) (hs : m.threads.size = 2) :
    (Y 1).ph.isProd = true := by
  obtain ⟨-, ⟨h1, -⟩ | ⟨-, -, -, -, hp, -⟩⟩ := h
  · rw [h1] at hs; cases hs
  · exact hp

/-- `main` past its spawn: the producer runs. -/
theorem Shape.size {Y : ThreadId → X} {m : Mem} (h : Shape Lo Y m) (h0 : (Y 0).ph ≠ .pre) :
    m.threads.size = 2 := by
  obtain ⟨-, ⟨-, hy, -⟩ | ⟨hs, -⟩⟩ := h
  · rw [hy] at h0; exact absurd rfl h0
  · exact hs

/-- **No deadlock while the producer has not ended**: the producer has not ended, it does not
wait at a join, and it sleeps at no futex (at the mutex, `Fits.noWaits`; never at the epoch,
`places`, or at the event, `FEvent.wx`). -/
theorem live_of {G : ThreadId → Gh} {m : Mem} {t : ThreadId} (hi : (proto Lo prodOf).inv G m)
    (hf : (G 1).2.ph ≠ .fin) (hs : m.threads.size = 2) : (proto Lo prodOf).Live t G m := by
  intro _ hall
  obtain ⟨rX, hL, hu⟩ := hi
  have hp : (G 1).2.ph.isProd = true := hu.shape.two hs
  rcases hall 1 (by rw [hs]; decide) with h | h | h
  · exact hf h.2.1
  · obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp h
    have e : w.1 = 1 := by simpa using he
    rcases hu.q w hw with hq | hq | hq
    · exact (fitsL (Lo := Lo) (prodOf := prodOf)).noWaits hL hu hall
        (Array.any_eq_true'.mpr ⟨w, hw, by simp [hq]⟩)
    · obtain ⟨i, jr, e', h1, -⟩ := hu.cinv.q w hw hq
      have hw1 : ((G 1).2.c).waits = true := by
        rw [← e]; show ((C Lo).ph (G w.1)).waits = true; rw [h1]; rfl
      rw [hu.places] at hw1; cases hw1
    · have h1 := (hu.einv.q w hw hq).1
      have hx : (G 1).2.ph = .ev ∨ (G 1).2.ph = .joins := by
        rw [← e]; exact hu.einv.wx w.1 (Or.inr h1)
      rcases hx with hx | hx <;> rw [hx] at hp <;> cases hp
  · rw [h.2] at hp; cases hp

/-! ## The program places -/

/-- `R` reads `v` and `ready` only. -/
theorem R_eq {Y Y' : ThreadId → X} (hv : (Y' 1).ph.hasV = (Y 1).ph.hasV)
    (hr : (Y' 1).ph.hasR = (Y 1).ph.hasR) : R Lo Y' = R Lo Y := by
  unfold R vOf; rw [hv, hr]

/-- **A change of thread `t`'s program place** at the same memory, out of the condition's and
the event's code: `U` holds with the new ghost value `g₁` given its fields that read the
program places (the threads' shape, `ep1`, `ent`, `hold`, `reg`, `snap`, `lvc`, `fin`) and the
event's waiter role; `t` may leave the event's `sd` (after its `set`: `FEvent.Inv.toOut`). The
move may be `main`'s join call (`JoinCall`). -/
theorem U_relabel {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {w w' : Option ThreadId}
    {t : ThreadId} {g₀ g₁ : Gh}
    (hu : U Lo (upd G t g₀) rX m) (hc₀ : g₀.2.c = .out) (hc₁ : g₁.2.c = .out)
    (he₀ : g₀.2.e = .out ∨ g₀.2.e = .sd) (he₁ : g₁.2.e = .out)
    (hwx : (E Lo).wx g₀ → (E Lo).wx g₁)
    (hsh : Shape Lo (fun u => (upd G t g₁ u).2) m')
    (hep1 : (upd G t g₁ 1).2.ph.sigd = false → (Lo.WE.hist m).size = 1)
    (hent : ((upd G t g₁ 0).2.c).crit → (upd G t g₁ 1).2.ph = .lk)
    (hhold : (upd G t g₁ 1).2.ph = .hl ∨ (upd G t g₁ 1).2.ph = .v7 → (upd G t g₁ 1).1.ph = .holds)
    (hreg : ∀ j, (C Lo).RegW m j →
      VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[1]!) = true ∨
      ((upd G t g₁ 1).2.ph = .lk ∧ (((upd G t g₁ 0).1.ph = .holds ∧
        VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[0]!) = true) ∨
        (L Lo).Before m ((C Lo).S.hist m)[j]!.clock)))
    (hsnap : ∀ n, (upd G t g₁ 1).2.sz = some n →
      (upd G t g₁ 1).2.ph = .sg ∧ ∀ j, (C Lo).RegW m j → j < n)
    (hlvc : ((upd G t g₁ 0).2.c).waits → (upd G t g₁ 1).2.ph = .st ∨ (upd G t g₁ 1).2.ph = .fin →
      (C Lo).Signalled m)
    (hfin : (upd G t g₁ 1).2.ph = .fin → (E Lo).IsSet m)
    (hm : JoinCall 1 w w' m m' := by exact .same (w := none) rfl) :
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
    (fun h => absurd h hsd) (fun h => by rw [upd_self] at h; exact hwx h) (fun h => absurd h hsd)
  rw [upd_upd] at hJ
  have hxc : ∀ u, (upd G t g₁ u).2.c ≠ .out →
      (upd G t g₁ u).2.ph = .run ∨ (upd G t g₁ u).2.ph = .sg := fun u hu' => by
    by_cases e : u = t
    · subst e; rw [upd_self] at hu'; exact absurd hc₁ hu'
    · rw [upd_ne _ _ e] at hu' ⊢; have := hu.xc u; rw [upd_ne _ _ e] at this; exact this hu'
  rcases hm with ⟨rfl, -⟩ | ⟨-, rec, -, rfl⟩
  · exact ⟨hsh, hu.io, hu.rest, hu.blk, hu.ws, hu.we, hu.wv, hI, hJ, by rw [hcu]; exact hu.places,
      hep1, hu.ep2, hu.epS, fun q n h hq => hu.incE q n h (by rw [← hcu]; exact hq), hent, hhold,
      hreg, fun h => hu.w1 (by rw [← hcu]; exact h), hsnap, hlvc, hfin, hu.q, hxc⟩
  · exact ⟨hsh, hu.io.claim, hu.rest.claim, hu.blk.claim, hu.ws.claim, hu.we.claim, hu.wv.claim,
      hI.claim, hJ.claim, by rw [hcu]; exact hu.places,
      hep1, hu.ep2, hu.epS, fun q n h hq => hu.incE q n h (by rw [← hcu]; exact hq), hent, hhold,
      hreg, fun h => hu.w1 (by rw [← hcu]; exact h), hsnap, hlvc, hfin, hu.q, hxc⟩

/-- `R` after a change of `t`'s ghost value with the same `v` and `ready`. -/
theorem R_upd {G : ThreadId → Gh} {t : ThreadId} {g₀ g₁ : Gh} {r : Res}
    (hv : (upd G t g₁ 1).2.ph.hasV = (upd G t g₀ 1).2.ph.hasV)
    (hr : (upd G t g₁ 1).2.ph.hasR = (upd G t g₀ 1).2.ph.hasR)
    (h : (L Lo).R (upd G t g₀) r) : (L Lo).R (upd G t g₁) r := by
  have h' : R Lo (fun u => (upd G t g₀ u).2) r := h
  show R Lo (fun u => (upd G t g₁ u).2) r
  rw [R_eq (Y := fun u => (upd G t g₀ u).2) hv hr]; exact h'

/-- **A change of `t`'s program place at the same lock place** keeps the protocol's invariant,
given `U` after it (`U_relabel`) and the same `v` and `ready`. -/
theorem inv_relabel {G : ThreadId → Gh} {m m' : Mem} {w w' : Option ThreadId} {t : ThreadId} {g₀ g₁ : Gh}
    (hi : (proto Lo prodOf).inv (upd G t g₀) m) (h1 : g₁.1 = g₀.1)
    (hv : (upd G t g₁ 1).2.ph.hasV = (upd G t g₀ 1).2.ph.hasV)
    (hr : (upd G t g₁ 1).2.ph.hasR = (upd G t g₀ 1).2.ph.hasR)
    (hU : ∀ rX, (L Lo).Inv (upd G t g₀) rX m → U Lo (upd G t g₀) rX m → U Lo (upd G t g₁) rX m')
    (hm : JoinCall 1 w w' m m' := by exact .same (w := none) rfl) :
    (proto Lo prodOf).inv (upd G t g₁) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hL' := hL.relabel (t := t) (g := g₁) (by rw [upd_self]; show g₁.1.ph = g₀.1.ph; rw [h1])
    (by rw [upd_self]; show g₁.1.part = g₀.1.part; rw [h1])
    (by rw [upd_self]; show g₁.1.held = g₀.1.held; rw [h1])
    (fun r hR => by rw [upd_upd]; exact R_upd hv hr hR)
  rw [upd_upd] at hL'
  exact ⟨rX, hm.keep hL' fun _ hr => hL'.claim hr, hU rX hL hu⟩

/-- **`main`'s program place** moves (out of the condition's and the event's code; it may wait
at the event from `ev` on). The move may be its join call. -/
theorem U_main {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {a : FLG} {x₀ x₁ : X}
    (hu : U Lo (upd G 0 (a, x₀)) rX m) (hc₀ : x₀.c = .out) (hc₁ : x₁.c = .out)
    (he₀ : x₀.e = .out) (he₁ : x₁.e = .out) (hp₀ : x₀.ph ≠ .pre) (hm : x₁.ph.isMain = true)
    (hp₁ : x₁.ph ≠ .pre) (hwx : x₀.ph = .ev ∨ x₀.ph = .joins → x₁.ph = .ev ∨ x₁.ph = .joins)
    (hj : JoinCall 1 x₀.ph.joiner x₁.ph.joiner m m') :
    U Lo (upd G 0 (a, x₁)) rX m' := by
  obtain ⟨h00, ⟨-, hy, -⟩ | ⟨hs, h1, -, -, hpr, hrest⟩⟩ := hu.shape
  · have h : (upd G 0 (a, x₀) 0).2 = { ph := .pre } := hy
    rw [upd_self] at h
    exact absurd (by rw [show x₀ = { ph := .pre } from h]) hp₀
  dsimp only at h1; rw [upd_self, upd0_1] at h1
  exact U_relabel hu hc₀ hc₁ (.inl he₀) he₁ hwx ⟨(hj.ne (by decide)).trans h00,
    .inr ⟨hj.size.trans hs, by dsimp only; rw [upd_self, upd0_1]; exact hj.row h1,
      by show (upd G 0 (a, x₁) 0).2.ph.isMain = true; rw [upd_self]; exact hm,
      by show (upd G 0 (a, x₁) 0).2.ph ≠ .pre; rw [upd_self]; exact hp₁,
      by show (upd G 0 (a, x₁) 1).2.ph.isProd = true; rw [upd0_1]
         have : (upd G 0 (a, x₀) 1).2.ph.isProd = true := hpr; rwa [upd0_1] at this,
      fun u hu' => by
        show (upd G 0 (a, x₁) u).2 = {}
        have : (upd G 0 (a, x₀) u).2 = {} := hrest u hu'
        have hu0 : u ≠ 0 := by unfold ThreadId at *; omega
        rwa [upd_ne _ _ hu0] at this ⊢⟩⟩
    (fun h => by rw [upd0_1] at h; have := hu.ep1; rw [upd0_1] at this; exact this h)
    (fun h => by rw [upd_self] at h; rw [hc₁] at h; cases h)
    (fun h => by rw [upd0_1] at h ⊢; have := hu.hold; rw [upd0_1] at this; exact this h)
    (fun j hj => by simpa only [upd0_1, upd_self] using hu.reg j hj)
    (fun n h => by simpa only [upd0_1] using hu.snap n (by simpa only [upd0_1] using h))
    (fun h => by rw [upd_self] at h; rw [hc₁] at h; cases h)
    (fun h => by rw [upd0_1] at h; have := hu.fin; rw [upd0_1] at this; exact this h)
    hj

/-- **`main`'s program place** moves: the protocol's invariant. -/
theorem inv_main {G : ThreadId → Gh} {m m' : Mem} {a : FLG} {x₀ x₁ : X}
    (hi : (proto Lo prodOf).inv (upd G 0 (a, x₀)) m) (hc₀ : x₀.c = .out) (hc₁ : x₁.c = .out)
    (he₀ : x₀.e = .out) (he₁ : x₁.e = .out) (hp₀ : x₀.ph ≠ .pre) (hm : x₁.ph.isMain = true)
    (hp₁ : x₁.ph ≠ .pre) (hwx : x₀.ph = .ev ∨ x₀.ph = .joins → x₁.ph = .ev ∨ x₁.ph = .joins)
    (hj : JoinCall 1 x₀.ph.joiner x₁.ph.joiner m m') :
    (proto Lo prodOf).inv (upd G 0 (a, x₁)) m' :=
  inv_relabel hi rfl (by rw [upd0_1, upd0_1]) (by rw [upd0_1, upd0_1]) (fun _ _ hu =>
    U_main hu hc₀ hc₁ he₀ he₁ hp₀ hm hp₁ hwx hj) hj

/-- `main` after its `unlock`: to the event's wait. -/
theorem inv_ev {G : ThreadId → Gh} {m : Mem} {a : FLG}
    (hi : (proto Lo prodOf).inv (upd G 0 (a, { ph := .run })) m) :
    (proto Lo prodOf).inv (upd G 0 (a, { ph := .ev })) m :=
  inv_main hi rfl rfl rfl rfl (by decide) rfl (by decide) (fun _ => .inl rfl) (.same rfl)

/-- **`main`'s join call** after the event's wait: it consumes the producer's handle and waits. -/
theorem inv_joins {G : ThreadId → Gh} {m : Mem} {a : FLG} {rec : ThreadRec}
    (hi : (proto Lo prodOf).inv (upd G 0 (a, { ph := .ev })) m) (hc : m.current = 0)
    (hr : m.threads[1]? = some rec) :
    (proto Lo prodOf).inv (upd G 0 (a, { ph := .joins })) (m.claimed 1 rec) :=
  inv_main hi rfl rfl rfl rfl (by decide) rfl (by decide) (fun _ => .inr rfl)
    (.call hr (by rw [hc]; rfl))

/-- **The producer's program place** moves (out of the condition's and the event's code, or from
the event's `sd` after its `set`), given the fields of `U` that read it. -/
theorem U_prod {G : ThreadId → Gh} {rX : Res} {m : Mem} {a₀ a₁ : FLG} {x₀ x₁ : X}
    (hu : U Lo (upd G 1 (a₀, x₀)) rX m) (hc₀ : x₀.c = .out) (hc₁ : x₁.c = .out)
    (he₀ : x₀.e = .out ∨ x₀.e = .sd) (he₁ : x₁.e = .out) (hp₀ : x₀.ph.isProd = true)
    (hp₁ : x₁.ph.isProd = true) (htl : x₁.tls = x₀.tls)
    (hep1 : x₁.ph.sigd = false → x₀.ph.sigd = false)
    (hent : ((G 0).2.c).crit → x₁.ph = .lk)
    (hhold : x₁.ph = .hl ∨ x₁.ph = .v7 → a₁.ph = .holds)
    (hreg : ∀ j, (C Lo).RegW m j → VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[1]!) = true)
    (hsnap : ∀ n, x₁.sz = some n → x₁.ph = .sg ∧ ∀ j, (C Lo).RegW m j → j < n)
    (hlvc : ((G 0).2.c).waits → x₁.ph = .st ∨ x₁.ph = .fin → (C Lo).Signalled m)
    (hfin : x₁.ph = .fin → (E Lo).IsSet m) :
    U Lo (upd G 1 (a₁, x₁)) rX m := by
  obtain ⟨h00, ⟨-, -, hy⟩ | ⟨hs, h1, hmn, hnp, -, hrest⟩⟩ := hu.shape
  · have h : (upd G 1 (a₀, x₀) 1).2 = {} := hy 1 (Nat.le_refl _)
    rw [upd_self] at h
    rw [show x₀ = {} from h] at hp₀; cases hp₀
  refine U_relabel hu hc₀ hc₁ he₀ he₁ (fun h => ?_) ⟨h00, .inr ⟨hs,
      by simpa only [upd_self, upd1_0, htl] using h1,
      by show (upd G 1 (a₁, x₁) 0).2.ph.isMain = true; rw [upd1_0]
         have : (upd G 1 (a₀, x₀) 0).2.ph.isMain = true := hmn; rwa [upd1_0] at this,
      by show (upd G 1 (a₁, x₁) 0).2.ph ≠ .pre; rw [upd1_0]
         have : (upd G 1 (a₀, x₀) 0).2.ph ≠ .pre := hnp; rwa [upd1_0] at this,
      by show (upd G 1 (a₁, x₁) 1).2.ph.isProd = true; rw [upd_self]; exact hp₁,
      fun u hu' => by
        show (upd G 1 (a₁, x₁) u).2 = {}
        have : (upd G 1 (a₀, x₀) u).2 = {} := hrest u hu'
        have hu1 : u ≠ 1 := by unfold ThreadId at *; omega
        rwa [upd_ne _ _ hu1] at this ⊢⟩⟩
    (fun h => by
      rw [upd_self] at h
      have := hu.ep1; rw [upd_self] at this; exact this (hep1 h))
    (fun h => by rw [upd1_0] at h; rw [upd_self]; exact hent h)
    (fun h => by rw [upd_self] at h ⊢; exact hhold h)
    (fun j hj => .inl (hreg j hj))
    (fun n h => by rw [upd_self] at h ⊢; exact hsnap n h)
    (fun h h' => by rw [upd1_0] at h; rw [upd_self] at h'; exact hlvc h h')
    (fun h => by rw [upd_self] at h; exact hfin h)
  have h' : x₀.ph = .ev ∨ x₀.ph = .joins := h
  rcases h' with h' | h' <;> rw [h'] at hp₀ <;> cases hp₀

/-- Two threads do not hold the mutex. -/
theorem one_holder {G : ThreadId → Gh} {rX : Res} {m : Mem} (hL : (L Lo).Inv G rX m)
    (h0 : (G 0).1.ph = .holds) (h1 : (G 1).1.ph = .holds) : False := by
  have := hL.w.one 0 1 (LPh.held_of_holds h0) (LPh.held_of_holds h1); cases this

/-- While the producer holds the mutex, `main`'s registration happened before it (`main` does
not hold the mutex, and its release happened before the producer's lock). `hL` is the lock's
invariant with `G'`, at the same lock places as `G` but for the producer, which holds. -/
theorem U.reg_lk {G G' : ThreadId → Gh} {rX rX' : Res} {m : Mem} (hL : (L Lo).Inv G' rX' m)
    (hu : U Lo G rX m) (h0 : (G' 0).1.ph = (G 0).1.ph) (hh : (G' 1).1.ph = .holds) {j : Nat}
    (hj : (C Lo).RegW m j) : VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[1]!) = true := by
  rcases hu.reg j hj with h | ⟨-, ⟨h0', -⟩ | ⟨k, l, hl, hle, -⟩⟩
  · exact h
  · exact (one_holder hL (h0.trans h0') hh).elim
  · exact VClock.le_trans hle ((hL.w.rel k l hl).2 1 (LPh.held_of_holds hh))

/-- Past its lock, the producer saw every registration (`reg`). -/
theorem U.reg_out {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m)
    (hp : (G 1).2.ph ≠ .lk) {j : Nat} (hj : (C Lo).RegW m j) :
    VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[1]!) = true :=
  (hu.reg j hj).resolve_right fun h => hp h.1

/-- **The producer's signal signals a registered `main`** (`FCond.SigPost.one`): `main`'s
registration `j` (`w1`) is in the call's snapshot (`snap`), so it happened before the call
(`reg`, the producer past its lock), and one waiter is registered from it on. -/
theorem signal_sig {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem}
    (hu : U Lo G rX m) (hg : (G 1).2.ph = .sg) (hu' : U Lo G' rX' m')
    (hz : (G' 1).2.sz = some (Lo.WS.hist m).size)
    (hp : (C Lo).SigPost ((C Lo).S.hist m) (m.clocks[1]!) false m')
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
theorem U_held {G : ThreadId → Gh} {rX rX' : Res} {m : Mem} {rp rL rL' : Res} {x₀ x₁ x' : X}
    (hL : (L Lo).Inv (upd G 1 (gH rp rL' x')) rX' m) (hu : U Lo (upd G 1 (gH rp rL x₀)) rX m)
    (hc₀ : x₀.c = .out) (hc₁ : x₁.c = .out) (he₀ : x₀.e = .out) (he₁ : x₁.e = .out)
    (hp₀ : x₀.ph = .lk ∨ x₀.ph = .hl ∨ x₀.ph = .v7)
    (hp₁ : x₁.ph = .hl ∨ x₁.ph = .v7 ∨ x₁.ph = .rdy) (hz₁ : x₁.sz = none) (htl : x₁.tls = x₀.tls) :
    U Lo (upd G 1 (gH rp rL x₁)) rX m := by
  have hh : (upd G 1 (gH rp rL' x') 1).1.ph = .holds := by rw [upd_self]; rfl
  have hnc : ((G 0).2.c).crit → False := fun h => by
    have h' := hu.cinv.crit 0 (by show ((upd G 1 (gH rp rL x₀) 0).2.c).crit = true; rw [upd1_0]; exact h)
    have h'' : (upd G 1 (gH rp rL x₀) 0).1.ph = .holds := h'
    rw [upd1_0] at h''
    exact one_holder hL (by rw [upd1_0]; exact h'') hh
  refine U_prod hu hc₀ hc₁ (.inl he₀) he₁ ?_ ?_ htl ?_ (fun h => (hnc h).elim) (fun _ => rfl)
    (fun j hj => U.reg_lk hL hu (by rw [upd1_0, upd1_0]) hh hj)
    (fun n h => by rw [hz₁] at h; cases h) ?_ ?_
  · rcases hp₀ with h | h | h <;> rw [h] <;> rfl
  · rcases hp₁ with h | h | h <;> rw [h] <;> rfl
  · intro _; rcases hp₀ with h | h | h <;> rw [h] <;> rfl
  · intro _ h; rcases hp₁ with h' | h' | h' <;> rcases h with h | h <;> rw [h'] at h <;> cases h
  · intro h; rcases hp₁ with h' | h' | h' <;> rw [h'] at h <;> cases h

variable {i : Array (BlockId × BlockId)}

/-- The producer after its `lock`: it holds the mutex. -/
theorem inv_hl {G : ThreadId → Gh} {m : Mem} {rp rL : Res}
    (hi : (proto Lo prodOf).inv (upd G 1 (gH rp rL { ph := .lk, tls := i })) m) :
    (proto Lo prodOf).inv (upd G 1 (gH rp rL { ph := .hl, tls := i })) m :=
  inv_relabel hi rfl (by rw [upd_self, upd_self]; rfl) (by rw [upd_self, upd_self]; rfl)
    fun _ hL hu => U_held hL hu rfl rfl rfl rfl (.inl rfl) (.inl rfl) rfl rfl

/-- The producer out of the mutex: to its `signal`. -/
theorem inv_sg {G : ThreadId → Gh} {m : Mem} {rp : Res}
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .rdy, tls := i })) m) :
    (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .sg, tls := i })) m :=
  inv_relabel hi rfl (by rw [upd_self, upd_self]; rfl) (by rw [upd_self, upd_self]; rfl)
    fun _ _ hu => by
      have hent : ((G 0).2.c).crit → False := fun h => by
        have := hu.ent (by rw [upd1_0]; exact h); rw [upd_self] at this; cases this
      exact U_prod hu rfl rfl (.inl rfl) rfl rfl rfl rfl
        (fun h => by cases h) (fun h => (hent h).elim) (fun h => by rcases h with h | h <;> cases h)
        (fun j hj => U.reg_out hu (by rw [upd_self]; intro h; cases h) hj) (fun _ h => by cases h)
        (fun _ h => by rcases h with h | h <;> cases h) (fun h => by cases h)

/-- The producer at its `signal`'s call takes the snapshot of the state's writes: every
registration is in it (`snap`). -/
theorem inv_snap {G : ThreadId → Gh} {m : Mem} {rp : Res}
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .sg, tls := i })) m) :
    (proto Lo prodOf).inv
      (upd G 1 (gO rp { ph := .sg, sz := some (Lo.WS.hist m).size, tls := i })) m :=
  inv_relabel hi rfl (by rw [upd_self, upd_self]; rfl) (by rw [upd_self, upd_self]; rfl)
    fun _ _ hu => by
      have hent : ((G 0).2.c).crit → False := fun h => by
        have := hu.ent (by rw [upd1_0]; exact h); rw [upd_self] at this; cases this
      exact U_prod hu rfl rfl (.inl rfl) rfl rfl rfl rfl
        (fun h => by cases h) (fun h => (hent h).elim) (fun h => by rcases h with h | h <;> cases h)
        (fun j hj => U.reg_out hu (by rw [upd_self]; intro h; cases h) hj)
        (fun n h => ⟨rfl, fun j hj => by obtain rfl := Option.some.inj h; exact hj.2.1⟩)
        (fun _ h => by rcases h with h | h <;> cases h) (fun h => by cases h)

/-- The producer after its `signal` (with any snapshot): a registered `main` is signalled
(`signal_sig`); to the event's `set`. -/
theorem inv_st {G : ThreadId → Gh} {m : Mem} {rp : Res} {z : Option Nat}
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .sg, sz := z, tls := i })) m)
    (hs : ((G 0).2.c).isReg = true → (C Lo).Signalled m) :
    (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .st, tls := i })) m :=
  inv_relabel hi rfl (by rw [upd_self, upd_self]; rfl) (by rw [upd_self, upd_self]; rfl)
    fun _ _ hu => by
      have hent : ((G 0).2.c).crit = false := by
        cases h : ((G 0).2.c).crit
        · rfl
        · have := hu.ent (by rw [upd1_0]; exact h); rw [upd_self] at this; cases this
      exact U_prod hu rfl rfl (.inl rfl) rfl rfl rfl rfl (fun h => by cases h)
        (fun h => by rw [hent] at h; cases h) (fun h => by rcases h with h | h <;> cases h)
        (fun j hj => U.reg_out hu (by rw [upd_self]; intro h; cases h) hj) (fun _ h => by cases h)
        (fun hw _ => hs (CPh.isReg_of_waits hw hent))
        (fun h => by cases h)

/-- **The producer after the event's `set`** (done, `sd`): it is at `fin`, out of the event's code
(`FEvent.Inv.toOut`). It still has its part, from which it frees its `threadlocal` instances. -/
theorem inv_fin {G : ThreadId → Gh} {m : Mem} {rp : Res}
    (hi : (proto Lo prodOf).inv (upd G 1 ((E Lo).set (gO rp { ph := .st, tls := i }) .sd)) m)
    (hset : (E Lo).IsSet m) :
    (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .fin, tls := i })) m :=
  inv_relabel hi rfl (by rw [upd_self, upd_self]; rfl) (by rw [upd_self, upd_self]; rfl)
    fun _ _ hu => U_prod hu rfl rfl (.inr rfl) rfl rfl rfl rfl (fun h => by cases h)
      (fun h => by have := hu.ent (by rw [upd1_0]; exact h); rw [upd_self] at this; cases this)
      (fun h => by rcases h with h | h <;> cases h)
      (fun j hj => U.reg_out hu (by rw [upd_self]; intro h; cases h) hj) (fun _ h => by cases h)
      (fun hw _ => hu.lvc (by rw [upd1_0]; exact hw) (by rw [upd_self]; exact .inl rfl))
      fun _ => hset

/-- **The producer's end**: it is `gone`. -/
theorem inv_end {G : ThreadId → Gh} {m : Mem} {rp : Res}
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .fin, tls := i })) m) :
    (proto Lo prodOf).inv (upd G 1 (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i })) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hL' := hL.ghost (t := 1) (g := (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i }))
    (by rw [upd_self]; rfl) (.inr (.inl rfl)) (by rw [upd_self]; rfl) rfl (fun h => absurd rfl h)
    fun r hR => by
      rw [upd_upd]
      exact R_upd (by rw [upd_self, upd_self]; rfl) (by rw [upd_self, upd_self]; rfl) hR
  rw [upd_upd] at hL'
  refine ⟨rX, hL', U_prod hu rfl rfl (.inl rfl) rfl rfl rfl rfl (fun h => by cases h)
    (fun h => ?_) (fun h => by rcases h with h | h <;> cases h)
    (fun j hj => U.reg_out hu (by rw [upd_self]; intro h; cases h) hj) (fun _ h => by cases h)
    (fun hw _ => ?_) (fun _ => hu.fin (by rw [upd_self]; rfl))⟩
  · have := hu.ent (by rw [upd1_0]; exact h); rw [upd_self] at this; cases this
  · exact hu.lvc (by rw [upd1_0]; exact hw) (by rw [upd_self]; exact .inr rfl)

/-- **The producer's start of its `threadlocal` instances** `ids` (`tlsEnter`), out of the condition's
and the event's code: its record lists them. -/
theorem inv_setTls {G : ThreadId → Gh} {m : Mem} {rp : Res} {p : Ph} (hp : p.isProd = true)
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := p })) m) (ids : Array (BlockId × BlockId)) :
    (proto Lo prodOf).inv (upd G 1 (gO rp { ph := p, tls := ids })) (m.setTls 1 ids) := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hts := Mem.setTls_threads_size m 1 ids
  have hclk : ∀ u : Nat, VClock.le (m.clocks[u]!) ((m.setTls 1 ids).clocks[u]!) = true :=
    fun _ => VClock.le_refl _
  obtain ⟨hwS, hhS⟩ := hu.ws.fields_size (m' := m.setTls 1 ids) rfl rfl rfl hts hclk
  obtain ⟨hwE, hhE⟩ := hu.we.fields_size (m' := m.setTls 1 ids) rfl rfl rfl hts hclk
  obtain ⟨hwV, hhV⟩ := hu.wv.fields_size (m' := m.setTls 1 ids) rfl rfl rfl hts hclk
  have hI := FCond.Inv.out_upd (t := 1) (g := gO rp { ph := p, tls := ids })
    (hu.cinv.stay hhS hhE rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (Nat.le_of_eq hts.symm) hclk)
    (by rw [upd_self]; rfl) rfl
  have hJ := FEvent.Inv.out_upd (t := 1) (g := gO rp { ph := p, tls := ids })
    (hu.einv.frame (t := 1) (fun _ _ => rfl) rfl rfl hhV rfl hclk (Nat.le_of_eq hts.symm) id id
      (hu.einv.fresh.of_eq rfl (Nat.le_refl _)) rfl rfl)
    (by rw [upd_self]; rfl) rfl (fun h => by rw [upd_self] at h; exact h)
  rw [upd_upd] at hI hJ
  refine ⟨rX, ?_, hu.congrHist (fun u => ?_) hhS hhE ?_ (hu.io.setTls 1 ids)
    (hu.rest.congr fun _ _ => rfl) (hu.blk.of_blocks rfl) hwS hwE hwV hI hJ (fun h => ?_)
    (fun j hj => ?_) (fun h => hu.fin h) hu.q⟩
  · have := hL.relabel (t := 1) (g := gO rp { ph := p, tls := ids }) (by rw [upd_self]; rfl)
      (by rw [upd_self]; rfl) (by rw [upd_self]; rfl) fun r hR => by
        rw [upd_upd]
        exact R_upd (by rw [upd_self, upd_self]; rfl) (by rw [upd_self, upd_self]; rfl) hR
    rw [upd_upd] at this
    refine this.setTls 1 ids ((hu.shape.tls_prod (by rw [upd_self]; exact hp)).trans ?_)
    rw [upd_self]; rfl
  · by_cases e : u = 1
    · subst e; rw [upd_self, upd_self]; exact ⟨rfl, rfl, rfl⟩
    · rw [upd_ne _ _ e, upd_ne _ _ e]; exact ⟨rfl, rfl, rfl⟩
  · have := hu.shape
    rw [upd_snd] at this ⊢
    have := this.setTls (by rw [upd_self]; exact hp) ids
    rwa [upd_self, upd_upd] at this
  · have := hu.hold h; rw [upd_self] at this ⊢; exact this
  · rcases hu.reg j hj with h | ⟨h, ⟨h0, hle⟩ | hb⟩
    · exact .inl h
    · exact .inr ⟨h, .inl ⟨by rw [upd1_0] at h0 ⊢; exact h0, hle⟩⟩
    · exact .inr ⟨h, .inr (LockWord.before_atomics rfl hb)⟩

/-! ## `main`'s spawn -/

/-- Spawn after the parent's caller part has been split. The child gets the copied plain
resource; `main` keeps its entire original caller part. -/
theorem inv_spawnParts {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM rP : Res}
    (hP : plain rP) (hi : (proto Lo prodOf).inv G m) (hg : G 0 = gO (rsum rM rP) { ph := .pre })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ (proto Lo prodOf).inv (upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .run })) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  obtain ⟨h00, ⟨hs1, -, hnone⟩ | ⟨-, -, -, h0, -⟩⟩ := hu.shape
  rotate_left
  · exfalso; apply h0; show (G 0).2.ph = _; rw [hg]; rfl
  have hcs : m.clocks.size = m.threads.size := hL.w.csize
  have hG1 : (G 1).2 = {} := hnone 1 (Nat.le_refl _)
  obtain ⟨hwS, hhS⟩ := hu.ws.fork_native (t := 0) (gt := false)
    (by rw [hs1]; decide) hcs hf
  obtain ⟨hwE, hhE⟩ := hu.we.fork_native (t := 0) (gt := false)
    (by rw [hs1]; decide) hcs hf
  obtain ⟨hwV, hhV⟩ := hu.wv.fork_native (t := 0) (gt := false)
    (by rw [hs1]; decide) hcs hf
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (c, m')) at hfork
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  have hL' := hL.fork (t := 0) (g₁ := gO rM { ph := .run }) (g₀ := gO rP { ph := .lk })
    (by rw [hg]; rfl) hf (by rw [hg]; rfl)
    (by rw [part_gO, part_gO, (plain_ghost hP).1]; exact FHeap.disjoint_empty _) rfl rfl
    rfl rfl fun r hR => by
      rw [← hfork.1]
      have hR' : R Lo (fun u => (G u).2) r := hR
      show R Lo (fun u => (upd (upd G m.threads.size (gO rP { ph := .lk })) 0
        (gO rM { ph := .run }) u).2) r
      rw [R_eq (Y := fun u => (G u).2) (by rw [hs1, upd0_1, upd_self, hG1]; rfl)
        (by rw [hs1, upd0_1, upd_self, hG1]; rfl)]
      exact hR'
  obtain ⟨rfl, rfl⟩ := hfork
  rw [hs1] at hL' hwS hhS hwE hhE hwV hhV ⊢
  have hclk := StructLo.clk_fork (cs := m.clocks) (t := 0) (by rw [hcs, hs1]; decide)
  -- the new ghost values
  have hX0 : (upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .run }) 0).2 = { ph := .run } := by
    rw [upd_self]; rfl
  have hX1 : (upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .run }) 1).2 = { ph := .lk } := by
    rw [upd0_1, upd_self]; rfl
  have hXu : ∀ u, 2 ≤ u → (upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .run }) u).2 = {} :=
    fun u hu => by
      rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega)]
      exact hnone u (by unfold ThreadId at *; omega)
  have hG0c : (G 0).2.c = .out := by rw [hg]; rfl
  have hG0e : (G 0).2.e = .out := by rw [hg]; rfl
  -- the condition's and the event's invariants
  have hI := hu.cinv.stay hhS hhE rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (by simp) hclk
  have hI' := FCond.Inv.out_upd
    (FCond.Inv.out_upd hI (t := 1) (g := gO rP { ph := .lk }) (by show (G 1).2.c = _; rw [hG1]) rfl)
    (t := 0) (g := gO rM { ph := .run })
    (by rw [upd1_0]; exact hG0c) rfl
  have hJ := hu.einv.frame (G' := G) (t := 0) (fun _ _ => rfl) rfl rfl hhV rfl hclk (by simp <;> omega) id id
    hu.einv.fresh rfl rfl
  have hJ' := FEvent.Inv.out_upd
    (FEvent.Inv.out_upd hJ (t := 1) (g := gO rP { ph := .lk })
      (by show (G 1).2.e = _; rw [hG1]) rfl
      (fun h => by
        have h' : (G 1).2.ph = .ev ∨ (G 1).2.ph = .joins := h
        rw [hG1] at h'; rcases h' with h' | h' <;> cases h'))
    (t := 0) (g := gO rM { ph := .run }) (by rw [upd1_0]; exact hG0e) rfl
    (fun h => by rw [upd1_0, hg] at h; rcases h with h | h <;> cases h)
  refine ⟨rfl, rX, hL', ⟨⟨?_, .inr ⟨by simp [hs1], ?_, by dsimp only; rw [hX0]; rfl,
      by dsimp only; rw [hX0]; decide, by dsimp only; rw [hX1]; rfl, hXu⟩⟩, ?_,
      hu.rest.congr fun _ _ => rfl, hu.blk,
    hwS, hwE, hwV, hI', hJ', by rw [hX1]; rfl,
    fun _ => by rw [hhE]; exact hu.ep1 (by rw [hG1]; rfl),
    by rw [hhE]; exact hu.ep2,
    fun h => (FCond.Sated.congr (C := C Lo) hhS).mpr (hu.epS (by rw [← hhE]; exact h)),
    fun _ _ _ h => (by rw [hX1] at h; cases h),
    ?_, ?_, ?_, fun h => (by rw [hX0] at h; cases h), fun _ h => (by rw [hX1] at h; cases h),
    ?_, ?_, fun w hw => hu.q w hw, fun u hu' => ?_⟩⟩
  · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact h00
  · dsimp only; rw [hX0, hX1]; simp only [Array.getElem?_push, hs1, ↓reduceIte]; rfl
  · obtain ⟨hcl, hcn, -⟩ := Conc.fork_clocks (cs := m.clocks) (t := 0) (by rw [hcs, hs1]; decide)
    exact hu.io.fork (t := 0) (by rw [hs1]; decide) (by simp)
      (fun u hu => hcl u (by rw [hcs]; exact hu)) (by rw [← hcs]; exact hcn) fun _ he _ => he
  · intro h; rw [hX0] at h; cases h
  · intro h; rw [hX1] at h; rcases h with h | h <;> cases h
  · -- a registration before the spawn happened before the producer's clock, an empty one
    intro j hj
    have hS : (C Lo).S.hist _ = (C Lo).S.hist m := hhS
    rw [FCond.RegW.congr hS] at hj; rw [hS]
    have h1 : m.clocks[1]! = #[] := getElem!_neg m.clocks 1 (by rw [hcs, hs1]; decide)
    rcases hu.reg j hj with h' | ⟨h', -⟩
    · rw [h1] at h'; exact .inl (VClock.le_trans h' (VClock.le_default _))
    · rw [hG1] at h'; cases h'
  · intro h; rw [hX0] at h; cases h
  · intro h; rw [hX1] at h; cases h
  · exfalso
    by_cases e0 : u = 0
    · subst e0; rw [hX0] at hu'; exact hu' rfl
    · by_cases e1 : u = 1
      · subst e1; rw [hX1] at hu'; exact hu' rfl
      · rw [hXu u (by unfold ThreadId at *; omega)] at hu'; exact hu' rfl

/-- `main` copies its duplicable plain mode before spawning. Both threads own the fragments
needed by their instrumented loops; no credit or held resource is borrowed. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res}
    (hp : rM.Plain) (hi : (proto Lo prodOf).inv G m) (hg : G 0 = gO rM { ph := .pre })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ ∃ rP, plain rP ∧
      (proto Lo prodOf).inv (upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .run })) m' := by
  obtain ⟨rX, hL, hU⟩ := hi
  have hL₀ : (L Lo).Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]
    exact hL.cur 0
  obtain ⟨r, ⟨r₁, rP, hd, rfl, hr₁, hpP⟩, hL'⟩ := hL₀.eupdPart (proto Lo prodOf) rfl
    (by rw [hg]; exact fun h => nomatch h) (EUpd.plain_split (P := fun r => r = (L Lo).part (G 0))
      fun r hr => by rw [hr, hg]; exact hp)
  have hrM : rM = r₁ := by rw [hr₁, hg]; rfl
  subst hrM
  have hU₀ := atStop 0 hU
  have hU' := U_part hU₀ (by simpa only [upd_same] using hL₀) (by
    simpa only [upd_upd] using hL')
  have hG' : upd G 0 ((L Lo).setPart (G 0) (rsum rM rP)) 0 =
      gO (rsum rM rP) { ph := .pre } := by rw [upd_self, hg]; rfl
  obtain ⟨hc, hi'⟩ := inv_spawnParts hpP ⟨rX, by simpa only [upd_upd] using hL', hU'⟩ hG' hf
  refine ⟨hc, rP, hpP, ?_⟩
  have he : upd (upd (upd G 0 ((L Lo).setPart (G 0) (rsum rM rP))) 1 (gO rP { ph := .lk }))
      0 (gO rM { ph := .run }) = upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .run }) := by
    rw [upd_comm G _ _ (by decide : (0 : ThreadId) ≠ 1), upd_upd]
  rwa [he] at hi'

/-! ## The holder's accesses to `v` and `ready` -/

/-- **A step of the mutex's holder `t` on its resource** keeps `U` at its places `x₀` (the frame
of the library's `FLock.Fits.wp_hold`; the producer's stores then move it with `U_store`,
`main`'s loads keep it). -/
theorem U_holdStep {G G' : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {t : ThreadId}
    {rp rL r : Res}
    {x₀ : X} (hiL : (L Lo).Inv (upd G t (gH rp rL x₀)) rX m)
    (hu : U Lo (upd G t (gH rp rL x₀)) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m' ((rsum ((L Lo).wordR m) rX).shared.inter hO))
    (hL : (L Lo).Inv G' rX m') :
    U Lo (upd G t (gH rp r x₀)) rX m' := by
  have := U_stepIn (g := gH rp r x₀) hu hiL hs.cells hL (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
  rwa [upd_upd] at this

/-- The producer's stores of `v` and `ready` (the holder's step's `U`). -/
theorem U_store {G : ThreadId → Gh} {rX : Res} {m : Mem} {rp r : Res} {p₀ p₁ : Ph}
    (hp₀ : p₀ = .hl ∨ p₀ = .v7) (hp₁ : p₁ = .v7 ∨ p₁ = .rdy)
    (hL : (L Lo).Inv (upd G 1 (gH rp r { ph := p₁, tls := i })) rX m)
    (hu : U Lo (upd G 1 (gH rp r { ph := p₀, tls := i })) rX m) :
    U Lo (upd G 1 (gH rp r { ph := p₁, tls := i })) rX m :=
  U_held hL hu rfl rfl rfl rfl (.inr hp₀) (.inr hp₁) rfl rfl

/-! ## The contracts' premises -/

/-- **`main` holds the mutex and read `ready = false`**: the producer is before its lock. -/
theorem prod_lk {G : ThreadId → Gh} {rX : Res} {m : Mem} (hL : (L Lo).Inv G rX m)
    (hu : U Lo G rX m) (h0 : (G 0).1.ph = .holds) (hs : m.threads.size = 2)
    (hr : (G 1).2.ph.hasR = false) : (G 1).2.ph = .lk := by
  have hp : (G 1).2.ph.isProd = true := hu.shape.two hs
  cases h : (G 1).2.ph with
  | lk => rfl
  | hl => exact (one_holder hL h0 (hu.hold (.inl h))).elim
  | v7 => exact (one_holder hL h0 (hu.hold (.inr h))).elim
  | _ => rw [h] at hp hr; simp [Ph.isProd, Ph.hasR] at hp hr

/-- **`main`'s condition wait**: the premises `hroom` and `hent` of `CondImpl.wait_wp`. `main`
holds the mutex at `run` and read `ready = false`; only `main` registers, so no waiter is
registered at its entry. -/
theorem cwait_ok {G : ThreadId → Gh} {m : Mem} {rM rL : Res}
    (hi : (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m)
    (hr : (G 1).2.ph.hasR = false) :
    (∀ T, (∀ u, T ≤ u → (C Lo).ph (upd G 0 (gH rM rL { ph := .run }) u) = .out) →
      (C Lo).nreg (upd G 0 (gH rM rL { ph := .run })) T < 65535) ∧
    (∀ rX, U Lo (upd G 0 (gH rM rL { ph := .run })) rX m →
      (C Lo).Inv (L Lo) (upd G 0 ((C Lo).set (gH rM rL { ph := .run }) .en)) m →
      U Lo (upd G 0 ((C Lo).set (gH rM rL { ph := .run }) .en)) rX m) := by
  obtain ⟨rX₀, hL, hu⟩ := hi
  have hp0 : (upd G 0 (gH rM rL { ph := .run }) 0).2.ph ≠ .pre := by
    rw [upd_self]; intro h; cases h
  have hs : m.threads.size = 2 := hu.shape.size hp0
  have hlk : (G 1).2.ph = .lk := by
    have := prod_lk hL hu (by rw [upd_self]; rfl) hs (by rw [upd0_1]; exact hr)
    rwa [upd0_1] at this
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
    have hU1 := hU.hold
    have hU2 := hU.ep1
    have hU3 := hU.places
    rw [upd0_1] at hU1 hU2 hU3
    refine ⟨Shape.congr hU.shape rfl (fun u => ?_) (fun u => ?_) (fun u hfr => ?_), hU.io, hU.rest,
      hU.blk, hU.ws, hU.we, hU.wv, hI, ?_, ?_, ?_, hU.ep2, hU.epS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hU.q, fun u hu' => ?_⟩
    iterate 2
      by_cases e : u = 0
      · subst e; rw [h0, upd_self]; rfl
      · rw [hX u e]
    · by_cases e : u = 0
      · subst e; rw [upd_self] at hfr
        rcases hfr with h | h <;> cases h
      · exact hX u e
    · exact hU.einv.relabel (fun u hu => by rw [upd_ne _ _ hu, upd_ne _ _ hu])
        (by rw [upd_self, upd_self]; rfl) (fun h => absurd (by rw [upd_self]; rfl) h)
        (fun h => by rw [upd_self] at h ⊢; exact h) (fun h => by rw [upd_self] at h ⊢; exact h)
    · rw [upd0_1]; exact hU3
    · intro h; rw [upd0_1] at h; exact hU2 h
    · intro q n h hq; rw [upd0_1] at hq; exact hU.incE q n h (by rw [upd0_1]; exact hq)
    · intro _; rw [upd0_1]; exact hlk
    · intro h; rw [upd0_1] at h ⊢; exact hU1 h
    · intro j hj
      have := hU.reg j hj
      rw [upd0_1, upd_self] at this; rw [upd0_1, upd_self]; exact this
    · intro h; rw [h0] at h; cases h
    · intro n h; rw [upd0_1] at h
      have := (hU.snap n (by rw [upd0_1]; exact h)).1
      rw [upd0_1, hlk] at this; cases this
    · intro _ h; rw [upd0_1, hlk] at h; rcases h with h | h <;> cases h
    · intro h; rw [upd0_1, hlk] at h; cases h
    · by_cases e : u = 0
      · subst e; rw [h0]; exact .inl rfl
      · rw [hX u e] at hu' ⊢; exact hU.xc u hu'

/-- **`main`'s sleep at the condition** is no deadlock (`hlive` of `CondImpl.wait_wp`): a
registered `main` makes the producer's end signal it (`lvc`). -/
theorem cwait_live (G₁ : ThreadId → Gh) (m₁ : Mem)
    (hreg : ∃ i jr e, (C Lo).ph (G₁ 0) = .reg i jr false e) (_ : (L Lo).ph (G₁ 0) = .away)
    (hi : (proto Lo prodOf).inv G₁ m₁) (hs : FCond.sOf ((C Lo).lastS m₁) = 0)
    (_ : ∀ v, ((C Lo).ph (G₁ v)).sig = false) :
    (proto Lo prodOf).Live 0 G₁ m₁ := by
  obtain ⟨i, jr, e, hr⟩ := hreg
  have hr' : (G₁ 0).2.c = .reg i jr false e := hr
  obtain ⟨rX, -, hu⟩ := id hi
  have hw : ((G₁ 0).2.c).waits = true := by rw [hr']; rfl
  have hrun : (G₁ 0).2.ph ≠ .pre := by
    rcases hu.xc 0 (by rw [hr']; nofun) with h | h <;> rw [h] <;> decide
  exact live_of hi (fun h => by have := (hu.lvc hw (.inr h)).ws.2; omega)
    (hu.shape.size hrun)

/-- **`main`'s event wait** at `ev`: the premises `hone` and `hhb` of `EventImpl.wait_wp`. -/
theorem ewait_ok {G : ThreadId → Gh} {m : Mem} {rM : Res}
    (hi : (proto Lo prodOf).inv (upd G 0 (gO rM { ph := .ev })) m) :
    (∀ u, u ≠ 0 → ¬ ((E Lo).ph (G u)).Waiting) ∧
    (∀ j < ((E Lo).W.hist m).size, FEvent.Cur ((E Lo).W.hist m) j →
      ((E Lo).W.hist m)[j]!.Val (1 : BitVec 32) →
      VClock.le ((E Lo).W.hist m)[j]!.clock (m.clocks[0]!) = true) := by
  obtain ⟨rX, -, hu⟩ := hi
  refine ⟨fun u hu0 hw => ?_, fun j hj hcur hv => ?_⟩
  · have hx := hu.einv.wx u (by rw [upd_ne _ _ hu0]; exact hw)
    have hx' : (G u).2.ph = .ev ∨ (G u).2.ph = .joins := by
      have : (upd G 0 (gO rM { ph := .ev }) u).2.ph = .ev ∨
        (upd G 0 (gO rM { ph := .ev }) u).2.ph = .joins := hx
      rwa [upd_ne _ _ hu0] at this
    have hm : (G u).2.ph.isMain = true := by rcases hx' with h | h <;> rw [h] <;> rfl
    exact hu0 (hu.shape.zero (u := u) (by rw [upd_ne _ _ hu0]; exact hm))
  · obtain ⟨u, hx, hle⟩ := hu.einv.wby j hj hcur hv
    have hm : (upd G 0 (gO rM { ph := .ev }) u).2.ph.isMain = true := by
      have hx' : (upd G 0 (gO rM { ph := .ev }) u).2.ph = .ev ∨
        (upd G 0 (gO rM { ph := .ev }) u).2.ph = .joins := hx
      rcases hx' with h | h <;> rw [h] <;> rfl
    have := hu.shape.zero hm
    subst this; exact hle

/-- **`main`'s sleep at the event** is no deadlock (`hlive` of `EventImpl.wait_wp`): the
producer's end set the event (`fin`). -/
theorem ewait_live (G₁ : ThreadId → Gh) (m₁ : Mem) (hw : (E Lo).ph (G₁ 0) = .w1)
    (_ : (L Lo).ph (G₁ 0) = .away) (hi : (proto Lo prodOf).inv G₁ m₁) (hs : ¬ (E Lo).IsSet m₁) :
    (proto Lo prodOf).Live 0 G₁ m₁ := by
  obtain ⟨rX, -, hu⟩ := id hi
  have hx : (G₁ 0).2.ph = .ev ∨ (G₁ 0).2.ph = .joins := hu.einv.wx 0 (Or.inr hw)
  exact live_of hi (fun h => hs (hu.fin h))
    (hu.shape.size (by rcases hx with h | h <;> rw [h] <;> decide))

end Handoff
end Zig
