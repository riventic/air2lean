import Proofs.Threadsync.WaitGroup.Read

/-!
# `main`'s joins in `waitGroup`'s protocol

After its read of the `Tally` (`rdd`), `main` joins task 1 and then task 2. Both tasks are
`fin` and lock-`gone` then (`proto.fin`, which `WP.joinC` gives).

- **The threads' shape** (`shape_recs`): a join call and a join change only the tasks' records, to
  those of `main`'s next place (`Ph.recs`).
- **A join call** (`inv_call`): `main` consumes a task's handle and waits (`jw1`, `jw2`). The rest of
  `U` stays by `U_main` (the call moves no clock).
- **The first join** (`wp_join1`): `main` takes task 1's part (`FLock.Inv.join`). The rest of `U`
  stays by `U_main` (a join keeps the blocks, atomics, footprint and heap, keeps as many threads, and
  its clocks grow), and then `main`'s new part by `U_part`.
- **The second join** (`wp_join2`): `main` joined every other thread, so every handle is consumed
  (`allConsumed`), and the end of a block races with no access (`freeRaces_of_joined`). These are the
  premises of the free (`WP.liftMem_free`) and of `main`'s post `QM`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Threadsync.WG

variable {Lo : Layout} {Tgt : Type} {taskOf : Tgt → Option Ptr} [StructSite]

omit [StructSite] in
/-- **The shape after `main`'s join call or join**: the tasks' records become those of `main`'s next
place `g`. -/
theorem shape_recs {G : ThreadId → Gh} {m m' : Mem} {g : Gh} (h : Shape (fun u => (G u).2) m)
    (h3 : 3 ≤ (G 0).2.ph.rank) (hm : g.2.ph.isMain = true) (hg3 : 3 ≤ g.2.ph.rank)
    (hsz : m'.threads.size = m.threads.size) (h0 : m'.threads[0]? = m.threads[0]?)
    (h1 : m'.threads[1]? = some g.2.ph.recs.1) (h2 : m'.threads[2]? = some g.2.ph.recs.2)
    (hf : g.2.ph.recs.1.joined = true → (G 1).2.ph = .fin) :
    Shape (fun u => (upd G 0 g u).2) m' := by
  obtain ⟨h00, hs3, -, -, ht1, ht2⟩ := shape3 h h3
  have hX : ∀ u, u ≠ 0 → upd G 0 g u = G u := fun u h => upd_ne _ _ h
  refine ⟨h0.trans h00, by dsimp only; rw [upd_self]; exact hm, fun u hu3 => ?_, ?_⟩
  · dsimp only; rw [hX u (by unfold ThreadId at *; omega)]; exact h.2.2.1 u hu3
  dsimp only
  simp only [upd_self, hX 1 (by decide), hX 2 (by decide)]
  exact .inr (.inr ⟨hsz.trans hs3, hg3, ht1, ht2, h1, h2, hf⟩)

/-- **`main`'s call of a join**: it consumes the handle of the task `k` and waits at `p₁`, whose
records of the tasks are the ones with the handle consumed. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {rM : Res} {w : Bool} {p₀ p₁ : Ph} {k : ThreadId}
    {rec : ThreadRec} (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := p₀, wk := w })) m)
    (hr : m.threads[k]? = some rec) (hk : k ≠ 0) (h6 : 6 ≤ p₀.rank)
    (hm : p₁.isMain = true) (h3 : 3 ≤ p₁.rank) (hwa : p₁.wa = p₀.wa)
    (hpre : p₁ ≠ .pre) (hfd : p₁.fd = false)
    (h1 : (m.claimed k rec).threads[1]? = some p₁.recs.1)
    (h2 : (m.claimed k rec).threads[2]? = some p₁.recs.2)
    (hj : p₁.recs.1.joined = true → p₀.recs.1.joined = true) :
    (proto Lo taskOf).inv (upd G 0 (gO rM { ph := p₁, wk := w })) (m.claimed k rec) := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hg : upd G 0 (gO rM { ph := p₀, wk := w }) 0 = gO rM { ph := p₀, wk := w } := upd_self _ _ _
  have h30 : 3 ≤ (upd G 0 (gO rM { ph := p₀, wk := w }) 0).2.ph.rank := by
    rw [hg]; exact Nat.le_trans (by decide) h6
  have hpre₀ : p₀ ≠ .pre := by rintro rfl; exact absurd h6 (by decide)
  have hsh := shape_recs (g := gO rM { ph := p₁, wk := w }) hu.shape h30 hm h3 claimed_size
    (claimed_ne (Ne.symm hk)) h1 h2 fun h => by
      obtain ⟨-, -, -, ⟨-, h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, -, -, -, -, kj⟩⟩ := hu.shape
      · dsimp only at h1; omega
      · dsimp only at h2; rw [h2] at h30; exact absurd h30 (by decide)
      · exact kj (by dsimp only; rw [hg]; exact hj h)
  have hU := U_main (x₁ := { ph := p₁, wk := w }) (m' := m.claimed k rec) hu rfl rfl rfl
    (fun _ => rfl) claimed_size rfl (Nat.le_refl _) (fun _ => VClock.le_refl _) (by rw [hg]; rfl)
    rfl hfd (by rw [hg]; exact hwa) (by rw [hg]; rfl)
    (by rw [hg, wgv_main hpre rfl rfl, wgv_main (x0 := (gO rM { ph := p₀, wk := w }).2) hpre₀ rfl rfl]
        dsimp only [gO]; rw [hwa]; rfl)
    (by rw [hg]; exact hsh) (fun _ => hu.done (by rw [hg]; exact h6))
  rw [hg, upd_upd] at hU
  have hl := hL.relabel (t := 0) (g := gO rM { ph := p₁, wk := w }) (by rw [hg]; rfl)
    (by rw [hg]; rfl) (by rw [hg]; rfl) fun _ hR => R_upd0 hR
  rw [upd_upd] at hl
  exact ⟨rX, hl.claim hr, hU⟩

/-- **`main`'s join of task 1** at `rdd`: it takes the task's part, and task 1 is joined at
`j1`. -/
theorem wp_join1 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res} {w : Bool}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .rdd, wk := w })) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' rM', n = k + 1 → m'.current = 0 →
      (proto Lo taskOf).inv (upd G₁ 0 (gO rM' { ph := .j1, wk := w })) m' → Q ((), s) G₁ m' k) :
    (proto Lo taskOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have h10 : (1 : ThreadId) ≠ 0 := by decide
  obtain ⟨hr, hr2⟩ : m.threads[1]? = some { spawner := 0, joined := false } ∧
      m.threads[2]? = some { spawner := 0, joined := false } := by
    obtain ⟨rX, -, hu⟩ := id hi
    obtain ⟨-, -, a, b, -⟩ := shape3 hu.shape (by rw [upd_self]; exact (by decide : 3 ≤ Ph.rdd.rank))
    rw [upd_self] at a b; exact ⟨a, b⟩
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call (p₁ := .jw1) hi hr h10 (by decide) rfl (by decide) rfl (by decide) rfl
      (by rw [claimed_rec hr, hcur]; rfl) (by rw [claimed_ne (by decide)]; exact hr2)
      (fun h => by cases h), fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .jw1, wk := w } := by rw [hg]; rfl
  have h3 : 3 ≤ (G₁ 0).2.ph.rank := by rw [hX0]; exact (by decide : 3 ≤ Ph.jw1.rank)
  obtain ⟨h00, hs3, hr1, hr2, -, -⟩ := shape3 hu.shape h3
  rw [hX0] at hr1 hr2
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs3]; decide, ⟨rfl, .inl rfl, rfl⟩,
    joinValid_main h00 rfl hr1⟩, fun hfin m' hj => ?_⟩
  have hl := hL.join (t := 0) (u := 1) (g := gO (rsum rM ((L Lo).own G₁ m₁ 1)) { ph := .j1, wk := w })
    h10 h10 (by rw [hg]; rfl) hfin.1 hj (by show _ = rsum (G₁ 0).1.part _; rw [hg]; rfl) rfl rfl
    (fun r hR => R_upd0 hR)
    (.none fun l => .inr (hL.own_unshared
      (by rw [show (L Lo).ph (G₁ 1) = .gone from hfin.1]; rfl) hfin.2.2.2 l))
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  obtain rfl : rec = _ := Option.some.inj (hrec.symm.trans hr1)
  have hcur : m'.current = 0 := by rw [hm']
  have hth : m'.threads = m₁.threads.set! 1 Ph.j1.recs.1 := by rw [hm']; rfl
  have hclk : ∀ u : ThreadId, VClock.le (m₁.clocks[u]!) (m'.clocks[u]!) = true := fun u => by
    rw [hm']; show VClock.le _ ((m₁.clocks.set! 0 _)[u]!) = true
    rw [Proto.getElem!_set!_ite]
    split
    · rename_i hu0; obtain ⟨rfl, -⟩ := hu0
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _
  have hsh : Shape (fun u => (upd G₁ 0 ((G₁ 0).1, { ph := .j1, wk := w }) u).2) m' :=
    shape_recs hu.shape h3 rfl (show 3 ≤ Ph.j1.rank by decide) (by rw [hth, Array.size_set!])
      (by rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (by decide)])
      (by rw [hth, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt (by rw [hs3]; decide)])
      (by rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (by decide)]
          exact hr2)
      fun _ => hfin.2.1
  have hU := U_main (x₁ := { ph := .j1, wk := w }) hu (by rw [hm']) (by rw [hm']) (by rw [hm'])
    (fun l => by rw [hm']; rfl) (by rw [hth, Array.size_set!]) (by rw [hm'])
    (Nat.le_of_eq (by rw [hm'])) hclk (congrArg X.e hX0).symm rfl rfl
    (congrArg (fun x : X => x.ph.wa) hX0).symm (congrArg X.wk hX0).symm
    (by rw [hX0]; rfl) hsh (fun _ => by
      obtain ⟨a, b, c, d, f, k⟩ := hu.done (by rw [hX0]; exact (by decide : 6 ≤ Ph.jw1.rank))
      exact ⟨a, b, VClock.le_trans c (hclk 0), VClock.le_trans d (hclk 0),
        fun j hj hs => VClock.le_trans (f j hj hs) (hclk 0), k⟩)
  have hp := U_part (t := 0) (r := rsum rM ((L Lo).own G₁ m₁ 1)) hU hcur
    (by rw [upd_self, hg]; exact (by decide : LPh.out ≠ .gone)) (by rw [upd_self, upd_upd, hg]; exact hl)
  rw [upd_self, upd_upd, hg] at hp
  exact h k G₁ m' (rsum rM ((L Lo).own G₁ m₁ 1)) hk hcur ⟨rX, hl, hp⟩

/-- **`main`'s join of task 2** at `j1`: then `main` joined both tasks. -/
theorem wp_join2 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res} {w : Bool}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .j1, wk := w })) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → st.BlkOk m' → (∀ b k, m'.freeRaces b k = false) → allConsumed m' →
      Q ((), s) G₁ m' k) :
    (proto Lo taskOf).WP 0 ((joinC 2 : CM Tgt σ Unit).run s) Q G m n := by
  obtain ⟨hr1, hr⟩ : m.threads[1]? = some Ph.j1.recs.1 ∧
      m.threads[2]? = some { spawner := 0, joined := false } := by
    obtain ⟨rX, -, hu⟩ := id hi
    obtain ⟨-, -, a, b, -⟩ := shape3 hu.shape (by rw [upd_self]; exact (by decide : 3 ≤ Ph.j1.rank))
    rw [upd_self] at a b; exact ⟨a, b⟩
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call (p₁ := .jw2) hi hr (by decide) (by decide) rfl (by decide) rfl (by decide) rfl
      (by rw [claimed_ne (by decide)]; exact hr1) (by rw [claimed_rec hr, hcur]; rfl)
      (fun _ => rfl), fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .jw2, wk := w } := by rw [hg]; rfl
  obtain ⟨h00, hs3, hr1, hr2, -, -⟩ :=
    shape3 hu.shape (by rw [hX0]; exact (by decide : 3 ≤ Ph.jw2.rank))
  rw [hX0] at hr1 hr2
  refine ⟨fun _ => ⟨by show (0 : Nat) < 2; decide, by rw [hs3]; decide, ⟨rfl, .inr rfl, rfl⟩,
    joinValid_main h00 rfl hr2⟩, fun _ m' hj => ?_⟩
  have hall := allConsumed_join hj fun i hi hne => by
    rw [hs3] at hi
    rcases lt3 hi with rfl | rfl | rfl
    · exact ⟨_, h00, rfl⟩
    · exact ⟨_, hr1, rfl⟩
    · exact absurd rfl hne
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  obtain rfl : rec = _ := Option.some.inj (hrec.symm.trans hr2)
  have hcur : m'.current = 0 := by rw [hm']
  have hth : m'.threads = m₁.threads.set! 2 Ph.j1.recs.1 := by rw [hm']; rfl
  refine h k G₁ m' hk (by rw [hm']; exact hu.blk) (fun b k' => freeRaces_of_joined ?_
    fun u hu' => ?_) hall
  · rw [hm']; show (m₁.clocks.set! 0 _).size = (m₁.threads.set! 2 _).size
    rw [Array.size_set!, Array.size_set!, hL.w.csize]
  · rw [hth, Array.size_set!, hs3] at hu'
    rw [hth, hcur, Array.set!_eq_setIfInBounds]
    rcases lt3 hu' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨_, by rw [Array.getElem?_setIfInBounds_ne (by decide)]; exact hr1, rfl, rfl, rfl⟩
    · exact .inr ⟨_, Array.getElem?_setIfInBounds_self_of_lt (by rw [hs3]; decide), rfl, rfl, rfl⟩

end Threadsync.WG
