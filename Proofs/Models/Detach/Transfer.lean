import ZigLean.Conc.Detach
import ZigLean.Sep.Thread.ThreadFacts

/-!
# A moved join handle over all schedules (C07)

`main` spawns `A`, then spawns `B` with `A`'s handle as its argument; `B` joins `A`, and `main` joins
`B`. No step hands the handle over: `B` may consume it because the spawn of `A` happened before `B`'s
start (`Mem.born`, `Detach.fork_covers`). For every schedule and every fuel:

- no run gives an error (`transfer_safe`): no invalid join, no deadlock;
- a run that ends returns `1`, every handle is consumed, and `A`'s by `B`: its record names `B` as
  its joiner (`transfer_result`).

The join order is not the thread order (`B` is later than `A` but joins it), so the protocol
picks the rank `0 < B < A` (`Proto.rank`). The negative side, `main` and `B` both joining `A`, is
rejected with `.illegal` (`claim_consumes` in `ZigLean/Conc/Detach.lean`; the run-level
witnesses are in `tests/roadmap/detached-threads/Runtime.lean`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Conc.Detach

namespace Detach.Transfer

/-- The spawn targets: `A`, and `B` with the handle it joins. -/
inductive Tgt where
  | a
  | b (h : ThreadId)

/-- The workers: `A` does nothing; `B` joins the handle it received. -/
def body : Tgt → CM Tgt Unit Unit
  | .a => pure ()
  | .b h => joinC h

def dispatch (tgt : Tgt) : ConcM Tgt Unit := Prod.fst <$> (body tgt).run ()

/-- `main`: spawn `A`; spawn `B` with `A`'s handle; join `B`. -/
def main : CM Tgt Unit (BitVec 8) := do
  match ← spawnC Tgt.a with
  | .error _ => pure 0
  | .ok a =>
    match ← spawnC (Tgt.b a) with
    | .error _ => pure 0
    | .ok b =>
      joinC b
      pure 1

def mainRun : ConcM Tgt (BitVec 8) := Prod.fst <$> main.run ()

/-! ## Protocol -/

/-- `B`'s progress: it holds `A`'s handle, it called the join, it joined `A`. -/
inductive BP where
  | holds | waits | done
  deriving DecidableEq

/-- `A`'s record at `B`'s progress. -/
def BP.recA : BP → ThreadRec
  | .holds => { spawner := 0, joined := false }
  | .waits => { spawner := 0, joined := false, joiner := some 2 }
  | .done => { spawner := 0, joined := true, joiner := some 2 }

/-- Ghost values: `main` at its three stops, `A` (done) and `B` (its progress). -/
inductive Gh where
  | none | m0 | m1 | m2
  | a (done : Bool)
  | b (p : BP)
  deriving DecidableEq

/-- Thread `t`'s clock covers the spawn of `A`: `t` may consume `A`'s handle. -/
def Cov (m : Mem) (t : ThreadId) : Prop :=
  ∃ b, m.born[1]? = some b ∧ VClock.le b (m.clocks[t]!) = true

/-- The threads at each stop of `main`. While `main` waits for `B` (`m2`), `B` has `A`'s handle; it is
joined exactly when `B` has joined `A`, which is after `A` ended. -/
def Inv (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true } ∧ m.born.size = m.threads.size ∧
    m.clocks.size = m.threads.size ∧
  ((G 0 = .m0 ∧ m.threads.size = 1 ∧ ∀ u, 1 ≤ u → G u = .none) ∨
   (G 0 = .m1 ∧ m.threads.size = 2 ∧ m.threads[1]? = some BP.holds.recA ∧ (∃ d, G 1 = .a d) ∧
     Cov m 0 ∧ ∀ u, 2 ≤ u → G u = .none) ∨
   (G 0 = .m2 ∧ m.threads.size = 3 ∧
     m.threads[2]? = some { spawner := 0, joined := false, joiner := some 0 } ∧
     (∃ p d, G 2 = .b p ∧ G 1 = .a d ∧ m.threads[1]? = some p.recA ∧ (p = .holds → Cov m 2) ∧
       (p = .done → d = true)) ∧
     ∀ u, 3 ≤ u → G u = .none))

/-- The joins go `main` → `B` → `A`: the rank follows the handles, not the thread ids. -/
def rank (u : ThreadId) : Nat := if u = 1 then 2 else if u = 2 then 1 else u

def proto : Proto Tgt Gh where
  inv := Inv
  init tgt g := match tgt with
    | .a => g = .a false
    | .b h => g = .b .holds ∧ h = 1
  fin g := g = .a true ∨ g = .b .done
  strict := true
  rank _ _ u := rank u

instance : proto.ErrnoStable where
  keeps t G m _ hi := by
    obtain ⟨_, _, e⟩ := ({ m with current := t } : Mem).changeErrno_eq
    rw [e]
    exact hi

/-- `main`'s post: the result, every handle consumed, and `A`'s by `B`. -/
def QM (v : BitVec 8) (_ : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  v = 1 ∧ allConsumed m ∧ m.threads[1]? = some BP.done.recA

/-! ## Facts of the invariant -/

/-- Only thread 1 is `A`, and only thread 2 is `B`. -/
theorem only {G : ThreadId → Gh} {m : Mem} {u : ThreadId} (hi : Inv G m) :
    (∀ d, G u = .a d → u = 1) ∧ (∀ p, G u = .b p → u = 2) := by
  obtain ⟨-, -, -, h⟩ := hi
  by_cases h0 : u = 0
  · subst h0
    rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact ⟨nofun, nofun⟩
  by_cases h1 : u = 1
  · subst h1
    refine ⟨fun _ _ => rfl, fun p hp => ?_⟩
    rcases h with ⟨-, -, hn⟩ | ⟨-, -, -, ⟨d, hd⟩, -⟩ | ⟨-, -, -, ⟨p, d, -, hd, -⟩, -⟩
    · rw [hn 1 (by decide)] at hp; cases hp
    · rw [hd] at hp; cases hp
    · rw [hd] at hp; cases hp
  by_cases h2 : u = 2
  · subst h2
    refine ⟨fun d hd => ?_, fun _ _ => rfl⟩
    rcases h with ⟨-, -, hn⟩ | ⟨-, -, -, -, -, hn⟩ | ⟨-, -, -, ⟨p, d, hp, -⟩, -⟩
    · rw [hn 2 (by decide)] at hd; cases hd
    · rw [hn 2 (by decide)] at hd; cases hd
    · rw [hp] at hd; cases hd
  · have hn : G u = .none := by
      rcases h with ⟨-, -, hn⟩ | ⟨-, -, -, -, -, hn⟩ | ⟨-, -, -, -, hn⟩ <;>
        exact hn u (by unfold ThreadId at *; omega)
    rw [hn]; exact ⟨nofun, nofun⟩

/-- `B` waits for `A` in no circle: the joins go up in `rank`. -/
theorem no_cycle {m : Mem} {p : BP} (hsz : m.threads.size = 3)
    (h0 : m.threads[0]? = some { spawner := 0, joined := true })
    (h1 : m.threads[1]? = some p.recA)
    (h2 : m.threads[2]? = some { spawner := 0, joined := false, joiner := some 0 })
    (t : ThreadId) : Thread.joinCycle m t = false := by
  refine joinCycle_of_rank rank (fun x j rec hr hj hx => ?_) t
  have hx3 : x < 3 := hsz ▸ (Array.getElem?_eq_some_iff.mp hr).1
  rcases (by unfold ThreadId at *; omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · cases rec_eq h0 hr; cases hj
  · obtain rfl := rec_eq h1 hr
    cases p <;> cases hj <;> cases hx
    decide
  · cases rec_eq h2 hr; cases hx; decide

/-! ## The workers -/

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : proto.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (n : Nat) (_ : 0 < u) (hgu : G u = g) (hi : proto.inv G m) :
    proto.WP u (dispatch tgt) (proto.QKid u) G { m with current := u } n := by
  have hiT : Inv G m := hi
  cases tgt with
  | a =>
    subst hg
    obtain rfl := (only hiT).1 _ hgu
    refine WP.map (WP.pure' ⟨.a true, ?_, .inl rfl⟩)
    -- `A` ends: its ghost value is `done`.
    show Inv _ m
    obtain ⟨h0, hb, hc, ⟨-, -, hn⟩ | ⟨g0, hs, h1, -, hA, hn⟩ |
      ⟨g0, hs, h2, ⟨p, d, gb, ga, h1, hA, hd⟩, hn⟩⟩ := hiT
    · rw [hn 1 (by decide)] at hgu; cases hgu
    · exact ⟨h0, hb, hc, .inr (.inl ⟨by rw [upd_ne _ _ (by decide)]; exact g0, hs, h1,
        ⟨true, upd_self _ _ _⟩, hA, fun u hu => by
          rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu⟩)⟩
    · exact ⟨h0, hb, hc, .inr (.inr ⟨by rw [upd_ne _ _ (by decide)]; exact g0, hs, h2,
        ⟨p, true, by rw [upd_ne _ _ (by decide)]; exact gb, upd_self _ _ _, h1, hA, fun _ => rfl⟩,
        fun u hu => by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu⟩)⟩
  | b h =>
    obtain ⟨rfl, rfl⟩ := hg
    obtain rfl := (only hiT).2 _ hgu
    obtain ⟨h0, hb, hc, ⟨-, -, hn⟩ | ⟨-, -, -, -, -, hn⟩ |
      ⟨g0, hs, h2, ⟨p, d, gb, ga, h1, hA, -⟩, hn⟩⟩ := hiT
    · rw [hn 2 (by decide)] at hgu; cases hgu
    · rw [hn 2 (by decide)] at hgu; cases hgu
    rw [hgu] at gb; cases gb
    -- `B` did not spawn `A`: its clock covers the spawn, so it may consume the handle.
    obtain ⟨b, hb1, hbl⟩ := hA rfl
    have hopen : Thread.handleOpen { m with current := 2 } 1 = true := by
      simp [Thread.handleOpen, h1, BP.recA, hb1, hbl, Mem.isGated]
    refine WP.map (WP.joinC h1 hopen (show (1 : Nat) ≠ 2 by decide) fun k _ =>
      ⟨.b .waits, ?_, fun G₁ m₁ hg₁ hi₁ => ?_⟩)
    · exact ⟨(claimed_ne (m := { m with current := 2 }) (by decide)).trans h0,
        by simpa using hb, by simpa using hc,
        .inr (.inr ⟨by rw [upd_ne _ _ (by decide)]; exact g0, claimed_size.trans hs,
          (claimed_ne (m := { m with current := 2 }) (by decide)).trans h2,
          ⟨.waits, d, upd_self _ _ _, by rw [upd_ne _ _ (by decide)]; exact ga,
            claimed_rec (m := { m with current := 2 }) h1, nofun, nofun⟩,
          fun u hu => by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu⟩)⟩
    obtain ⟨h0, hb, hc, ⟨-, -, hn⟩ | ⟨-, -, -, -, -, hn⟩ |
      ⟨g0, hs, h2, ⟨p, d, gb, ga, h1, -, -⟩, hn⟩⟩ := (hi₁ : Inv G₁ m₁)
    · rw [hn 2 (by decide)] at hg₁; cases hg₁
    · rw [hn 2 (by decide)] at hg₁; cases hg₁
    rw [hg₁] at gb; cases gb
    refine ⟨fun _ => ⟨show rank 2 < rank 1 by decide, by rw [hs]; decide, trivial,
      joinValid_of h1 rfl rfl rfl (no_cycle (p := .waits) hs h0 h1 h2 _)⟩, fun hfin m' hj => ?_⟩
    -- `B` joined `A`, which ended.
    have hda : d = true := by
      rcases hfin with hf | hf <;> rw [ga] at hf <;> cases hf; rfl
    subst hda
    obtain ⟨rec, hr, -, rfl⟩ := join_eq hj
    obtain rfl : rec = BP.waits.recA := rec_eq h1 hr
    have hlt : 1 < m₁.threads.size := by rw [hs]; decide
    refine ⟨.b .done, ⟨?_, by simpa using hb, by simpa using hc, .inr (.inr
      ⟨by rw [upd_ne _ _ (by decide)]; exact g0, by simp [hs], ?_,
      ⟨.done, true, upd_self _ _ _, by rw [upd_ne _ _ (by decide)]; exact ga, ?_, nofun,
        fun _ => rfl⟩,
      fun u hu => by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu⟩)⟩, .inr rfl⟩
    · simpa [Array.getElem?_setIfInBounds] using h0
    · simpa [Array.getElem?_setIfInBounds] using h2
    · simp [Array.getElem?_setIfInBounds, hlt, BP.recA]

/-! ## `main` -/

/-- The start: `main` alone, at its first stop. -/
def G0 : ThreadId → Gh := fun u => if u = 0 then .m0 else .none

theorem main_spec (n : Nat) : proto.WP 0 mainRun QM G0 ({} : Mem) n := by
  unfold mainRun main
  refine WP.map ?_
  simp only [StateT.run_bind]
  -- Spawn `A`.
  refine WP.bind (WP.spawnC fun k _ => ⟨.m0, ?_, fun G₁ m₁ hg₁ hi₁ =>
    ⟨.a false, rfl, fun child m₂ hf => ?_⟩⟩)
  · refine ⟨rfl, rfl, rfl, .inl ⟨by simp [upd], rfl, fun u hu => ?_⟩⟩
    simp [upd, G0, show u ≠ 0 by unfold ThreadId at *; omega]
  obtain ⟨h0₁, hb₁, hc₁, ⟨-, hs₁, hn₁⟩ | ⟨g0, -⟩ | ⟨g0, -⟩⟩ := (hi₁ : Inv G₁ m₁)
  rotate_left
  · rw [hg₁] at g0; cases g0
  · rw [hg₁] at g0; cases g0
  have hA := fork_born hb₁ hc₁ (by rw [hs₁]; decide) hf
  obtain ⟨hc, hm₂⟩ := fork_eq hf
  rw [hs₁] at hc
  subst hc
  have hth₂ : m₂.threads = m₁.threads.push { spawner := 0, joined := false } := by rw [hm₂]
  have hb₂ : m₂.born.size = m₂.threads.size := by rw [hm₂]; simp [hb₁]
  have hc₂ : m₂.clocks.size = m₂.threads.size := by rw [hm₂]; simp [hc₁]
  clear hm₂
  dsimp only
  simp only [StateT.run_bind]
  -- Spawn `B` with `A`'s handle.
  refine WP.bind (WP.spawnC fun k _ => ⟨.m1, ?_, fun G₂ m₃ hg₂ hi₃ =>
    ⟨.b .holds, ⟨rfl, rfl⟩, fun child m₄ hf => ?_⟩⟩)
  · refine ⟨by rw [hth₂, Array.getElem?_push, ite_eq_right (by omega)]; exact h0₁, hb₂, hc₂,
      .inr (.inl ⟨upd_self _ _ _, by simp [hth₂, hs₁],
        by rw [hth₂, Array.getElem?_push, ite_eq_left hs₁.symm]; rfl, ⟨false, ?_⟩, hA,
        fun u hu => ?_⟩)⟩
    · rw [upd_ne _ _ (by decide), upd_self]
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega)]
      exact hn₁ u (by unfold ThreadId at *; omega)
  clear hA
  obtain ⟨h0₃, hb₃, hc₃, ⟨g0, -⟩ | ⟨-, hs₃, h1₃, ⟨d, ga₃⟩, ⟨b, hA, hAl⟩, hn₃⟩ | ⟨g0, -⟩⟩ :=
    (hi₃ : Inv G₂ m₃)
  · rw [hg₂] at g0; cases g0
  rotate_left
  · rw [hg₂] at g0; cases g0
  -- `B` starts after `A`'s spawn: the handle it captured is open for it.
  have hcov := fork_covers hc₃ hAl hf
  obtain ⟨hc, hm₄⟩ := fork_eq hf
  rw [hs₃] at hc
  subst hc
  have hth₄ : m₄.threads = m₃.threads.push { spawner := 0, joined := false } := by rw [hm₄]
  have hb₄ : m₄.born.size = m₄.threads.size := by rw [hm₄]; simp [hb₃]
  have hc₄ : m₄.clocks.size = m₄.threads.size := by rw [hm₄]; simp [hc₃]
  have hcur₄ : m₄.current = 0 := by rw [hm₄]
  have hA₄ : m₄.born[1]? = some b := by
    rw [hm₄]; dsimp only
    rw [Array.getElem?_push, ite_eq_right (by rw [hb₃, hs₃]; decide)]; exact hA
  clear hm₄
  have h0₄ : m₄.threads[0]? = some { spawner := 0, joined := true } := by
    rw [hth₄, Array.getElem?_push, ite_eq_right (by omega)]; exact h0₃
  have h1₄ : m₄.threads[1]? = some BP.holds.recA := by
    rw [hth₄, Array.getElem?_push, ite_eq_right (by omega)]; exact h1₃
  have h2₄ : m₄.threads[2]? = some { spawner := 0, joined := false } := by
    rw [hth₄, Array.getElem?_push, ite_eq_left hs₃.symm]
  dsimp only
  simp only [StateT.run_bind]
  -- Join `B`.
  refine WP.bind (WP.joinC h2₄ (handleOpen_own h2₄ hcur₄.symm rfl) (by rw [hcur₄]; decide)
    fun k _ => ⟨.m2, ?_, fun G₃ m₅ hg₃ hi₅ => ?_⟩)
  · refine ⟨(claimed_ne (by decide)).trans h0₄, by simpa using hb₄, by simpa using hc₄,
      .inr (.inr ⟨upd_self _ _ _, claimed_size.trans (by simp [hth₄, hs₃]),
      by rw [claimed_rec h2₄, hcur₄],
      ⟨.holds, d, by rw [upd_ne _ _ (by decide), upd_self], ?_,
        (claimed_ne (by decide)).trans h1₄, fun _ => ⟨b, hA₄, hcov⟩, nofun⟩, fun u hu => ?_⟩)⟩
    · rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide)]; exact ga₃
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega)]
      exact hn₃ u (by unfold ThreadId at *; omega)
  obtain ⟨h0₅, -, -, ⟨g0, -⟩ | ⟨g0, -⟩ | ⟨-, hs₅, h2₅, ⟨p, d', gb, -, h1₅, -, -⟩, -⟩⟩ :=
    (hi₅ : Inv G₃ m₅)
  · rw [hg₃] at g0; cases g0
  · rw [hg₃] at g0; cases g0
  refine ⟨fun _ => ⟨show rank 0 < rank 2 by decide, by rw [hs₅]; decide, trivial,
    joinValid_main h0₅ rfl h2₅⟩, fun hfin m₆ hj => ?_⟩
  -- `B` ended, so it joined `A`.
  obtain rfl : p = .done := by rcases hfin with hf | hf <;> rw [gb] at hf <;> cases hf; rfl
  refine WP.pure' ⟨rfl, allConsumed_join hj fun i hi hne => ?_, ?_⟩
  · rw [hs₅] at hi
    rcases (by unfold ThreadId at *; omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨_, h0₅, rfl⟩
    · exact ⟨_, h1₅, rfl⟩
  · obtain ⟨-, hth⟩ := join_threads h2₅ hj
    rw [hth, Array.getElem?_setIfInBounds_ne (by decide)]; exact h1₅

/-! ## Over all schedules -/

/-- **No error.** Under every schedule and fuel, no run gives an error. -/
theorem transfer_safe (env : Env) (henv : env.spawn = .available) (fuel : Nat) (o : Nat → Nat) (e : Error) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mainRun {}).run ≠ some (.error e) :=
  run_safe (P := proto) env (Proto.of_available henv) dispatch G0 rfl
    (fun tgt g hg u G m n hu hgu hi => dispatch_spec tgt g hg u G m n hu hgu hi)
    (fun _ _ _ _ h => h.2.1) rfl (fun n => main_spec n)

/-- **The result**: `1`, every handle is consumed, and `A`'s by `B`, the only thread that joined
it. -/
theorem transfer_result (env : Env) (henv : env.spawn = .available) {fuel : Nat} {o : Nat → Nat} {v : BitVec 8} {m : Mem}
    (h : (Sched.run env dispatch fuel o mainRun {}).run = some (.ok (v, m))) :
    v = 1 ∧ allConsumed m ∧
      m.threads[1]? = some { spawner := 0, joined := true, joiner := some 2 } := by
  obtain ⟨G, d, hq⟩ := run_sound (P := proto) env (Proto.of_available henv) dispatch G0
    (fun tgt g hg u G m n hu hgu hi => dispatch_spec tgt g hg u G m n hu hgu hi)
    (fun _ _ _ _ _ h => h.2.1) rfl (fun n => main_spec n) h
  exact hq

end Detach.Transfer
